import argparse
import concurrent.futures
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import disk_guard

# Configuration
PROJECT_ROOT = Path(__file__).resolve().parent.parent.parent
LANGUAGE_TESTS_DIR = PROJECT_ROOT / "language_tests"
SOURCE_FILES_DIR = LANGUAGE_TESTS_DIR / "source_files"
OUTPUTS_DIR = LANGUAGE_TESTS_DIR / "outputs"
# Per-test wall-clock limit; override with TARO_LANGUAGE_TEST_TIMEOUT.
TEST_TIMEOUT_SECONDS = int(os.environ.get("TARO_LANGUAGE_TEST_TIMEOUT", "300"))
# Rewrite stdout/diagnostic snapshots that differ instead of failing; review
# the resulting diff before committing it.
BLESS_SNAPSHOTS = os.environ.get("TARO_LANGUAGE_TEST_BLESS") == "1"
PACKAGE_FIXTURES_DIR = LANGUAGE_TESTS_DIR / "package_fixtures"
BUILD_DIST_SCRIPT = PROJECT_ROOT / "development" / "scripts" / "build_dist.py"


@dataclass(frozen=True)
class TestEnvironment:
    temp_dir: Path
    compiler_path: Path
    taro_home: Path
    std_path: Path


TestDetails = dict[str, Any]
TestRunResult = tuple[bool, str, TestDetails | None]


@contextmanager
def setup_test_environment(use_release: bool, existing_dist: Path | None = None):
    """Own the distribution and case artifacts through bootstrap and execution."""
    profile = "release" if use_release else "debug"
    with tempfile.TemporaryDirectory(prefix="taro_tests_") as temporary:
        temp_dir = Path(temporary)
        dist_dir = existing_dist.resolve() if existing_dist else temp_dir / "dist"
        if existing_dist:
            print(f"Using existing distribution {dist_dir}")
        else:
            print(f"Bootstrapping distribution via build_dist.py ({profile})...")
        bootstrap_cmd = [
            sys.executable,
            str(BUILD_DIST_SCRIPT),
            "--profile",
            profile,
            "--dist-dir",
            str(dist_dir),
            "--std-path",
            str(PROJECT_ROOT / "std"),
        ]
        try:
            if not existing_dist:
                subprocess.run(
                    bootstrap_cmd,
                    cwd=PROJECT_ROOT,
                    env=dict(os.environ, TARO_HOME=str(dist_dir)),
                    check=True,
                )
        except subprocess.CalledProcessError as error:
            print("Failed to bootstrap distribution for language tests:")
            sys.exit(error.returncode or 1)

        compiler_path = dist_dir / "bin" / "taro"
        taro_home = dist_dir
        std_path = dist_dir / "std"
        if not compiler_path.exists():
            print(f"Compiler binary missing at {compiler_path}")
            sys.exit(1)

        print(f"Compiler path: {compiler_path}")
        print(f"TARO_HOME: {taro_home}")
        print(f"STD_PATH: {std_path}")
        print()

        yield TestEnvironment(
            temp_dir=temp_dir,
            compiler_path=compiler_path,
            taro_home=taro_home,
            std_path=std_path,
        )


def parse_test_directives(file_path: Path) -> dict[str, Any]:
    """Read the documented directives; malformed test expectations are errors."""
    result = {
        "command": "run",
        "target": None,
        "bench_release": False,
        "overflow_checks": False,
        "args": [],
        "stdin": None,
        "env": {},
        "expect_exit": None,
        "expect_stdout_contains": [],
        "expect_stderr_contains": [],
        "expect_stderr_not_contains": [],
        "expect_stderr_counts": [],
        "package_fixture": None,
        "run_twice": False,
    }
    commands = {"VET": "vet", "CHECK_ONLY": "check", "TEST": "test", "BENCH": "bench", "BENCH_RELEASE": "bench"}
    fragments = {"EXPECT_STDOUT_CONTAINS", "EXPECT_STDERR_CONTAINS", "EXPECT_STDERR_NOT_CONTAINS"}
    values = fragments | {"STDIN", "ARGS", "ENV", "EXPECT_EXIT", "EXPECT_STDERR_COUNT", "TARGET", "PACKAGE"}
    mode = None
    with file_path.open(encoding="utf-8") as source:
        for line_number, raw_line in enumerate(source, start=1):
            if line_number > 30:
                break
            line = raw_line.strip()
            if not line.startswith("//"):
                continue
            directive = line[2:].strip()
            name, separator, value = directive.partition(":")
            value = value.strip()
            try:
                if name in values and not separator:
                    raise ValueError(f"{name} requires ':' before its value")
                if separator and name in {*commands, "OVERFLOW_CHECKS", "RUN_TWICE"}:
                    raise ValueError(f"{name} does not take a value")
                if directive in commands:
                    command = commands[directive]
                    if mode is not None and mode != command:
                        raise ValueError("conflicting execution directives")
                    mode = result["command"] = command
                    result["bench_release"] |= directive == "BENCH_RELEASE"
                elif directive == "OVERFLOW_CHECKS":
                    result["overflow_checks"] = True
                elif directive == "RUN_TWICE":
                    result["run_twice"] = True
                elif name in fragments:
                    if not separator or not value:
                        raise ValueError("expected a nonempty output fragment")
                    result[name.lower()].append(value)
                elif name == "STDIN":
                    decoded = json.loads(value)
                    if not isinstance(decoded, str):
                        raise ValueError("STDIN must contain a JSON string")
                    result["stdin"] = decoded
                elif name == "ARGS":
                    result["args"] = shlex.split(value)
                elif name == "ENV":
                    for assignment in shlex.split(value):
                        key, equals, env_value = assignment.partition("=")
                        if not equals or not key:
                            raise ValueError("ENV requires KEY=value assignments")
                        result["env"][key] = env_value
                elif name == "EXPECT_EXIT":
                    # Fatal runtime statuses vary across OSes and may be
                    # signals. Preserve the existing fixtures' nonzero oracle.
                    result["expect_exit"] = "nonzero" if value == "nonzero" else int(value)
                elif name == "EXPECT_STDERR_COUNT":
                    count_text, needle = value.split(maxsplit=1)
                    count = int(count_text)
                    if count < 0:
                        raise ValueError("expected a nonnegative occurrence count")
                    result["expect_stderr_counts"].append((count, needle))
                elif name == "TARGET":
                    if not value:
                        raise ValueError("expected a target triple")
                    result["target"] = value
                elif name == "PACKAGE":
                    fixture = Path(value)
                    if not value or fixture.is_absolute() or ".." in fixture.parts:
                        raise ValueError("PACKAGE must stay under package_fixtures")
                    result["package_fixture"] = value
            except ValueError as error:
                raise ValueError(f"{file_path}:{line_number}: {error}") from error
    return result


def run_test(
    file_path: Path,
    env: TestEnvironment,
    codegen_profile: str,
    opt_level: str | None,
) -> TestRunResult:
    """Runs a single test file and compares output."""
    output_bin: Path | None = None
    try:
        # Construct output file path
        relative_path = file_path.relative_to(SOURCE_FILES_DIR)
        output_file_path = OUTPUTS_DIR / relative_path.with_suffix(".out")

        # Determine if this is an "invalid" test (expected to fail compilation)
        is_invalid_test = relative_path.parts[0] == "invalid"

        # Output binary path within temp directory
        codegen_variant = codegen_profile
        if opt_level is not None:
            codegen_variant = f"{codegen_profile}-O{opt_level}"
        output_bin = env.temp_dir / "bin" / codegen_variant / relative_path.with_suffix("")
        output_bin.parent.mkdir(parents=True, exist_ok=True)

        directives = parse_test_directives(file_path)
        command = directives["command"]
        package_fixture = directives["package_fixture"]

        compile_input = file_path
        if package_fixture:
            fixture_source = PACKAGE_FIXTURES_DIR / package_fixture
            fixture_copy = (
                env.temp_dir
                / "package_fixtures"
                / codegen_variant
                / relative_path.stem
            )
            if not fixture_source.is_dir():
                return False, "Unknown package fixture", {"fixture": str(fixture_source)}
            shutil.copytree(fixture_source, fixture_copy)
            compile_input = fixture_copy / "app"

        cmd = [
            str(env.compiler_path),
            command,
            str(compile_input),
            "--std-path",
            str(env.std_path),
        ]

        # All executable modes use per-case temporary paths, including test/bench.
        if command not in ("check", "vet"):
            cmd.extend(["-o", str(output_bin)])

        # Add --target flag if specified in test file
        if directives["target"]:
            cmd.extend(["--target", directives["target"]])

        if codegen_profile == "release":
            cmd.append("--release")
        elif command == "bench" and not directives["bench_release"]:
            # `taro bench` defaults to release/O2; preserve the language-test
            # matrix's requested debug profile when it asks for one.
            cmd.append("--debug")
        if opt_level is not None:
            cmd.append(f"-O{opt_level}")
        if directives["overflow_checks"]:
            cmd.append("--overflow-checks")

        if command == "bench":
            # Keep the regression in the normal language suite without adding
            # the production benchmark defaults to every test run.
            cmd.extend(
                [
                    "--warmup",
                    "0ms",
                    "--time",
                    "1ms",
                    "--samples",
                    "2",
                    "--timeout",
                    "10s",
                    "--format",
                    "json",
                ]
            )

        if directives["args"]:
            if command != "run":
                return (
                    False,
                    "ARGS directive only supports `taro run` tests",
                    {"args": directives["args"], "command": command},
                )
            cmd.append("--")
            cmd.extend(directives["args"])

        process_env = os.environ.copy()
        process_env["TARO_HOME"] = str(env.taro_home)
        # `CI` makes `taro` require a lockfile; most package fixtures have none.
        process_env.pop("CI", None)
        # `taro run` caches each script's build under the system temp
        # directory and never removes it; keep those caches in the run's own
        # temporary directory so they are deleted with it.
        child_temp = env.temp_dir / "tmp"
        child_temp.mkdir(parents=True, exist_ok=True)
        process_env["TMPDIR"] = str(child_temp)
        process_env.update(directives["env"])

        # Run process. A hung test (for example a runtime deadlock) must fail
        # instead of stalling the suite; its own process group lets the
        # timeout reach the compiled program as well as the `taro` driver.
        # RUN_TWICE repeats the command with the same cache directory and
        # checks only the second run, which must reuse the first's metadata.
        for _ in range(2 if directives["run_twice"] else 1):
            process = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                cwd=PROJECT_ROOT,
                env=process_env,
                start_new_session=True,
            )
            try:
                stdout, stderr = process.communicate(
                    input=directives["stdin"], timeout=TEST_TIMEOUT_SECONDS
                )
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                stdout, stderr = process.communicate()
                return (
                    False,
                    f"Timed out after {TEST_TIMEOUT_SECONDS}s",
                    {"stderr": stderr, "stdout": stdout},
                )
        result = subprocess.CompletedProcess(cmd, process.returncode, stdout, stderr)
        if directives["run_twice"] and "Reusing" not in result.stderr:
            return (
                False,
                "RUN_TWICE: the second run did not reuse the cache",
                {"stderr": result.stderr},
            )

        expected_code = directives["expect_exit"]
        if expected_code is None and not is_invalid_test:
            expected_code = 0
        exit_matches = (
            result.returncode != 0 if expected_code == "nonzero"
            else expected_code is None or result.returncode == expected_code
        )
        if not exit_matches:
            return (
                False,
                "Unexpected exit code",
                {
                    "stderr": result.stderr,
                    "stdout": result.stdout,
                    "expected_exit": expected_code,
                    "actual_exit": result.returncode,
                },
            )

        if is_invalid_test:
            # For invalid tests, we expect compilation to fail
            if result.returncode == 0:
                return (
                    False,
                    "Expected compilation to fail",
                    {"stdout": result.stdout, "stderr": result.stderr},
                )

            # For invalid tests, compare stderr (error output) against expected
            actual_output = result.stderr

            # Normalize the error output: extract just the error lines
            # (skip compilation progress messages like "Compiling – std")
            error_lines = []
            # Resolve both sides: the std path may be a symlink, and on macOS
            # temporary directories live behind the /var -> /private/var link.
            std_path = env.std_path.resolve()
            project_root = PROJECT_ROOT.resolve()
            if std_path.is_relative_to(project_root):
                std_path = std_path.relative_to(project_root)
            std_location = f" -> {std_path}/"
            for line in actual_output.split("\n"):
                stripped = line.strip()
                if not stripped or line.startswith("Compiling"):
                    continue
                # Compare the same source location in the checkout and an SDK.
                if line.startswith(std_location):
                    line = " -> std/" + line[len(std_location):]
                # Rust panic output may include per-run thread IDs; normalize to keep snapshots stable.
                line = re.sub(r"thread 'main' \(\d+\)", "thread 'main' (<pid>)", line)
                error_lines.append(line)
            actual_output = "\n".join(error_lines).strip() + "\n" if error_lines else ""
        else:
            actual_output = result.stdout

        for needle in directives["expect_stdout_contains"]:
            if needle not in result.stdout:
                return (
                    False,
                    "Missing expected stdout fragment",
                    {
                        "stdout": result.stdout,
                        "missing": needle,
                    },
                )

        for needle in directives["expect_stderr_contains"]:
            if needle not in result.stderr:
                return (
                    False,
                    "Missing expected stderr fragment",
                    {
                        "stderr": result.stderr,
                        "missing": needle,
                    },
                )
        for needle in directives["expect_stderr_not_contains"]:
            if needle in result.stderr:
                return (
                    False,
                    "Unexpected stderr fragment",
                    {
                        "stderr": result.stderr,
                        "unexpected": needle,
                    },
                )
        for expected_count, needle in directives["expect_stderr_counts"]:
            actual_count = result.stderr.count(needle)
            if actual_count != expected_count:
                return (
                    False,
                    "Unexpected stderr fragment count",
                    {
                        "stderr": result.stderr,
                        "fragment": needle,
                        "expected_count": expected_count,
                        "actual_count": actual_count,
                    },
                )
        if not is_invalid_test and command != "run":
            return True, "Passed", None

        if output_file_path.is_file():
            expected_output = output_file_path.read_text(encoding="utf-8")
        elif is_invalid_test and not BLESS_SNAPSHOTS:
            return False, "Missing diagnostic snapshot", {"error": str(output_file_path)}
        else:
            expected_output = ""

        if actual_output != expected_output and BLESS_SNAPSHOTS:
            output_file_path.parent.mkdir(parents=True, exist_ok=True)
            output_file_path.write_text(actual_output, encoding="utf-8")
            return True, "Blessed", None
        if actual_output != expected_output:
            return (
                False,
                "Output mismatch",
                {
                    "expected": expected_output,
                    "actual": actual_output,
                },
            )

        return True, "Passed", None

    except Exception as e:
        return False, "Exception", {"error": str(e)}
    finally:
        # Keeping every linked binary and dSYM until the whole matrix finishes
        # can consume many gigabytes. Diagnostics are already captured above.
        if output_bin is not None:
            output_bin.unlink(missing_ok=True)
            shutil.rmtree(str(output_bin) + ".dSYM", ignore_errors=True)


def load_test_manifest(manifest_path: Path) -> set[Path]:
    """Load checked source-file paths relative to language_tests/source_files."""
    if not manifest_path.is_file():
        raise ValueError(f"test manifest does not exist: {manifest_path}")

    selected: set[Path] = set()
    for line_number, raw_line in enumerate(
        manifest_path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        entry = raw_line.partition("#")[0].strip()
        if not entry:
            continue
        relative_path = Path(entry)
        if relative_path.is_absolute() or ".." in relative_path.parts:
            raise ValueError(
                f"{manifest_path}:{line_number}: path must stay under "
                f"{SOURCE_FILES_DIR}: {entry}"
            )
        source_path = SOURCE_FILES_DIR / relative_path
        if source_path.suffix != ".tr" or not source_path.is_file():
            raise ValueError(
                f"{manifest_path}:{line_number}: unknown Taro test source: {entry}"
            )
        selected.add(source_path)

    if not selected:
        raise ValueError(f"test manifest has no source entries: {manifest_path}")
    return selected


def discover_test_files(
    test_filter: str | None, manifest_path: Path | None = None
) -> tuple[list[Path], int]:
    """Discover tests, then apply an optional manifest and substring filter."""
    all_tests = sorted(
        [path for path in SOURCE_FILES_DIR.rglob("*.tr") if path.is_file()],
        key=lambda path: str(path.relative_to(SOURCE_FILES_DIR)),
    )
    selected_set = set(all_tests)
    if manifest_path is not None:
        selected_set &= load_test_manifest(manifest_path)

    if test_filter:
        selected_set = {
            path
            for path in selected_set
            if test_filter in str(path.relative_to(SOURCE_FILES_DIR))
        }

    selected = [path for path in all_tests if path in selected_set]
    skipped = len(all_tests) - len(selected)
    return selected, skipped


def positive_int(value: str) -> int:
    try:
        parsed = int(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError(f"invalid int value: {value}") from error
    if parsed < 1:
        raise argparse.ArgumentTypeError("--jobs must be >= 1")
    return parsed


def resolve_jobs(requested_jobs: int | None, selected_tests: int) -> int:
    if requested_jobs is not None:
        return requested_jobs
    if selected_tests == 0:
        return 1
    cpu_count = max(1, os.cpu_count() or 1)
    return min(selected_tests, cpu_count)


def format_elapsed(seconds: float) -> str:
    total_seconds = max(0.0, seconds)
    minutes, secs = divmod(total_seconds, 60)
    hours, mins = divmod(int(minutes), 60)
    if hours > 0:
        return f"{hours:02d}:{mins:02d}:{secs:05.2f}"
    return f"{mins:02d}:{secs:05.2f}"


def run_tests(
    test_files: list[Path],
    env: TestEnvironment,
    jobs: int,
    codegen_profile: str,
    opt_level: str | None,
) -> tuple[int, list[tuple[Path, str, TestDetails | None]]]:
    passed = 0
    failures: list[tuple[Path, str, TestDetails | None]] = []

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as executor:
        future_to_path = {
            executor.submit(
                run_test, file_path, env, codegen_profile, opt_level
            ): file_path
            for file_path in test_files
        }
        for future in concurrent.futures.as_completed(future_to_path):
            file_path = future_to_path[future]
            relative_path = file_path.relative_to(SOURCE_FILES_DIR)
            codegen_variant = (
                codegen_profile
                if opt_level is None
                else f"{codegen_profile}-O{opt_level}"
            )
            display_path = Path(codegen_variant) / relative_path
            success, msg, details = future.result()
            if success:
                print(f"Running {display_path}... OK")
                passed += 1
            else:
                print(f"Running {display_path}...")
                failures.append((display_path, msg, details))

    return passed, failures


def main():
    # Run as a child of test_all.py, or in CI, stdout is a pipe, which Python
    # block-buffers: results would arrive about 140 lines at a time.
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(line_buffering=True)
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(line_buffering=True)

    start_time = time.perf_counter()
    parser = argparse.ArgumentParser(description="Run Taro language tests")
    parser.add_argument(
        "--filter",
        "-f",
        type=str,
        help="Filter tests by name (substring match). E.g., --filter optional_chaining",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        help=(
            "Run only test paths listed in this manifest. Entries are relative to "
            "language_tests/source_files; blank lines and # comments are ignored."
        ),
    )
    parser.add_argument(
        "--codegen-profile",
        choices=["debug", "release", "both"],
        default="debug",
        help="Generated-program profile(s) to test (default: debug).",
    )
    parser.add_argument(
        "--opt-level",
        choices=["0", "1", "2", "3", "s", "z"],
        help="Pass an explicit LLVM optimization level to every generated program.",
    )
    parser.add_argument(
        "--gc-stress",
        action="store_true",
        help=(
            "Run every program with TARO_GC_STRESS=1: collect at each allocation "
            "and poll, poison freed cells and verify the heap after marking."
        ),
    )
    parser.add_argument(
        "--jobs",
        "-j",
        type=positive_int,
        help="Number of concurrent workers. Defaults to min(selected_tests, CPU count). Use --jobs 1 for serial mode.",
    )
    parser.add_argument(
        "--dist",
        type=Path,
        help="Reuse an already built distribution instead of bootstrapping one.",
    )
    profile_group = parser.add_mutually_exclusive_group()
    profile_group.add_argument(
        "--release",
        dest="release",
        action="store_true",
        default=True,
        help="Build and run tests with release compiler/runtime binaries (default).",
    )
    profile_group.add_argument(
        "--debug",
        dest="release",
        action="store_false",
        help="Build and run tests with debug compiler/runtime binaries.",
    )
    args = parser.parse_args()
    if args.dist:
        # Protect the explicitly selected SDK before startup cache pruning.
        os.environ["TARO_HOME"] = str(args.dist.resolve())
    disk_guard.enforce()

    try:
        test_files, skipped = discover_test_files(args.filter, args.manifest)
    except ValueError as error:
        parser.error(str(error))

    if args.gc_stress:
        os.environ["TARO_GC_STRESS"] = "1"

    codegen_profiles = (
        ["debug", "release"]
        if args.codegen_profile == "both"
        else [args.codegen_profile]
    )

    with setup_test_environment(args.release, args.dist) as env:
        print(f"Running tests in {SOURCE_FILES_DIR}...")
        if args.filter:
            print(f"Filter: {args.filter}")
        if args.manifest:
            print(f"Manifest: {args.manifest.resolve()}")
        print(f"Codegen profiles: {', '.join(codegen_profiles)}")
        if args.opt_level is not None:
            print(f"Optimization level: O{args.opt_level}")
        if args.gc_stress:
            print("GC stress: on")
        total = len(test_files) * len(codegen_profiles)
        jobs = resolve_jobs(args.jobs, total)
        if total > 0:
            print(f"Jobs: {jobs}")

        passed = 0
        failures: list[tuple[Path, str, TestDetails | None]] = []
        for codegen_profile in codegen_profiles:
            profile_passed, profile_failures = run_tests(
                test_files,
                env,
                jobs,
                codegen_profile,
                args.opt_level,
            )
            passed += profile_passed
            failures.extend(profile_failures)

        print("-" * 40)
        elapsed = format_elapsed(time.perf_counter() - start_time)
        summary = f"Total: {total}, Passed: {passed}, Failed: {len(failures)}"
        if skipped > 0:
            summary += f", Skipped: {skipped}"
        summary += f", Elapsed: {elapsed}"
        print(summary)
        if failures:
            print("Failures:")
            for failed_path, failed_msg, failed_details in sorted(
                failures,
                key=lambda item: str(item[0]),
            ):
                print(f" - {failed_path}: {failed_msg}")
                if not failed_details:
                    continue
                stderr = failed_details.get("stderr")
                stdout = failed_details.get("stdout")
                expected = failed_details.get("expected")
                actual = failed_details.get("actual")
                error = failed_details.get("error")
                missing = failed_details.get("missing")
                if missing:
                    print("--- Missing ---")
                    print(missing)
                if stderr:
                    print("--- Stderr ---")
                    print(stderr)
                if stdout:
                    print("--- Stdout ---")
                    print(stdout)
                if expected is not None:
                    print("--- Expected ---")
                    print(expected)
                if actual is not None:
                    print("--- Actual ---")
                    print(actual)
                if error:
                    print("--- Error ---")
                    print(error)

        if failures:
            sys.exit(1)


if __name__ == "__main__":
    main()
