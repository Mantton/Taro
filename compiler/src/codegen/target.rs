//! Target-specific layout information.
//!
//! This module wraps LLVM's target data and exposes it for use in MIR
//! layout computation and codegen.

use crate::{
    compile::config::{BuildProfile, OptLevel, OptimizationMode},
    compile::target_facts::TargetFacts,
    diagnostics::DiagCtx,
    error::CompileResult,
};
use inkwell::targets::{
    CodeModel, InitializationConfig, RelocMode, Target, TargetData, TargetMachine, TargetTriple,
};
use inkwell::{AddressSpace, OptimizationLevel as LlvmOptimizationLevel, context::Context};

unsafe extern "C" {
    #[cfg(test)]
    fn taro_target_machine_uses_global_isel(target_machine: *mut std::ffi::c_void) -> bool;
}

fn backend_optimization_level(
    profile: BuildProfile,
    optimization: OptimizationMode,
) -> LlvmOptimizationLevel {
    match optimization {
        OptimizationMode::Baseline => match profile {
            BuildProfile::Debug => LlvmOptimizationLevel::None,
            BuildProfile::Release => LlvmOptimizationLevel::Default,
        },
        OptimizationMode::Level(OptLevel::O0) => LlvmOptimizationLevel::None,
        OptimizationMode::Level(OptLevel::O1) => LlvmOptimizationLevel::Less,
        OptimizationMode::Level(OptLevel::O2 | OptLevel::Os | OptLevel::Oz) => {
            LlvmOptimizationLevel::Default
        }
        OptimizationMode::Level(OptLevel::O3) => LlvmOptimizationLevel::Aggressive,
    }
}

#[cfg(test)]
fn uses_global_isel(target_machine: &TargetMachine) -> bool {
    unsafe { taro_target_machine_uses_global_isel(target_machine.as_mut_ptr().cast()) }
}

/// Oldest macOS release that native artifacts, including the SDK's attached
/// std, are built to run on. It is part of the native target triple, so every
/// Mac sees the same triple and the same std artifact directory regardless of
/// the macOS release it runs. The SDK builder gives Rust and C objects the same
/// floor through `MACOSX_DEPLOYMENT_TARGET`.
pub const MACOS_DEPLOYMENT_TARGET: &str = "14.0";

fn native_target_triple() -> TargetTriple {
    let triple = TargetMachine::get_default_triple();
    #[cfg(target_os = "macos")]
    {
        // LLVM's default spells the host Darwin kernel version, and Apple
        // Clang can map it to a different macOS version. Name the deployment
        // floor directly so the backend and linker agree on it.
        let host = triple.as_str().to_string_lossy();
        let arch = host.split('-').next().expect("host triple architecture");
        return TargetTriple::create(&format!("{arch}-apple-macosx{MACOS_DEPLOYMENT_TARGET}"));
    }
    #[cfg(not(target_os = "macos"))]
    triple
}

/// The CPU every machine of the target's architecture provides.
///
/// Native builds do not tune for the build machine: executables and the SDK's
/// attached std must run on other machines of the same kind, and compiled
/// metadata records the CPU so artifacts only link with matching ones.
pub fn baseline_cpu(triple: &str) -> &'static str {
    let target = crate::cfg::TargetInfo::from_triple(triple);
    let macos = target.matches_os("macos");
    if target.matches_arch("aarch64") {
        if macos { "apple-m1" } else { "generic" }
    } else if target.matches_arch("x86_64") {
        // Every Intel Mac that runs the deployment floor, and Rosetta 2,
        // supports x86-64-v2. Linux keeps the original x86-64 baseline.
        if macos { "x86-64-v2" } else { "x86-64" }
    } else {
        "generic"
    }
}

/// Wrapper around LLVM target information for layout computation.
///
/// Created early in the compilation pipeline and shared between MIR and Codegen.
pub struct TargetLayout {
    pub pointer_align: u64,
    facts: TargetFacts,
    requested_triple: Option<String>,
    cpu: String,
    features: String,
    target_machine: TargetMachine,
}

impl TargetLayout {
    /// Initialize for a specific target, or host if None.
    pub fn new(
        dcx: &DiagCtx,
        target_override: Option<&str>,
        profile: BuildProfile,
    ) -> CompileResult<Self> {
        // Initialize all targets if cross-compiling, otherwise just native
        if target_override.is_some() {
            Target::initialize_all(&InitializationConfig::default());
        } else {
            Target::initialize_native(&InitializationConfig::default()).map_err(|e| {
                dcx.emit_error(
                    format!("failed to initialize LLVM native target: {}", e),
                    None,
                );
                crate::error::ReportedError
            })?;
        }

        let triple = match target_override {
            Some(t) => TargetTriple::create(t),
            None => native_target_triple(),
        };

        let target = Target::from_triple(&triple).map_err(|e| {
            dcx.emit_error(
                format!("failed to get target from triple '{}': {}", triple, e),
                None,
            );
            crate::error::ReportedError
        })?;

        let cpu = baseline_cpu(&triple.as_str().to_string_lossy()).to_string();
        let features = String::new();

        // Debug builds prioritize compile speed; release builds keep the default LLVM level.
        let optimization = backend_optimization_level(profile, OptimizationMode::Baseline);

        let target_machine = target
            .create_target_machine(
                &triple,
                &cpu,
                &features,
                optimization,
                RelocMode::Default,
                CodeModel::Default,
            )
            .ok_or_else(|| {
                dcx.emit_error(
                    format!("failed to create target machine for triple '{}'", triple),
                    None,
                );
                crate::error::ReportedError
            })?;

        let target_data = target_machine.get_target_data();
        let facts = TargetFacts::new(
            target_machine
                .get_triple()
                .as_str()
                .to_string_lossy()
                .into_owned(),
            target_data.get_pointer_byte_size(None) * 8,
        )
        .map_err(|message| {
            dcx.emit_error(message, None);
            crate::error::ReportedError
        })?;
        let pointer_align = pointer_abi_alignment(&target_data);

        Ok(TargetLayout {
            pointer_align,
            facts,
            requested_triple: target_override.map(ToOwned::to_owned),
            cpu,
            features,
            target_machine,
        })
    }

    pub fn facts(&self) -> &TargetFacts {
        &self.facts
    }

    /// Get the underlying LLVM TargetData for precise layout queries.
    #[inline]
    pub fn target_data(&self) -> TargetData {
        self.target_machine.get_target_data()
    }

    /// Get the target triple.
    #[inline]
    pub fn triple(&self) -> TargetTriple {
        self.target_machine.get_triple()
    }

    /// Return the target triple explicitly requested by the driver, if any.
    ///
    /// This is kept separately from LLVM's effective triple because LLVM may
    /// canonicalize host triples into a spelling that Cargo does not accept.
    #[inline]
    pub fn requested_triple(&self) -> Option<&str> {
        self.requested_triple.as_deref()
    }

    /// CPU name used to produce native artifacts for this compilation.
    #[inline]
    pub fn cpu(&self) -> &str {
        &self.cpu
    }

    /// Target feature string used to produce native artifacts.
    #[inline]
    pub fn features(&self) -> &str {
        &self.features
    }

    pub fn triple_string(&self) -> String {
        self.triple().as_str().to_string_lossy().into_owned()
    }

    /// Get the data layout string for LLVM modules.
    #[inline]
    pub fn data_layout(&self) -> inkwell::data_layout::DataLayout {
        self.target_data().get_data_layout()
    }

    /// Get the underlying target machine (needed for codegen).
    #[inline]
    pub fn target_machine(&self) -> &TargetMachine {
        &self.target_machine
    }

    /// Whether LLVM selected GlobalISel for the shared target machine.
    ///
    /// LLVM 22 currently enables it for supported AArch64 O0 configurations.
    #[inline]
    #[cfg(test)]
    pub(crate) fn uses_global_isel(&self) -> bool {
        uses_global_isel(&self.target_machine)
    }

    /// Create a target machine for one package's optimization policy.
    ///
    /// Layout remains shared across the compilation, but backend optimization
    /// must follow the package policy: attached std and user packages can use
    /// different profiles, and an explicit `-O` overrides either profile.
    pub fn create_target_machine(
        &self,
        dcx: &DiagCtx,
        profile: BuildProfile,
        optimization: OptimizationMode,
    ) -> CompileResult<TargetMachine> {
        self.target_machine_with_reloc(dcx, profile, optimization, RelocMode::Default)
    }

    /// A target machine that emits position-independent code, for tests that
    /// load emitted objects into the test process as a shared library. Taro
    /// executables stay position-dependent on Linux.
    #[cfg(test)]
    pub(crate) fn create_pic_target_machine(
        &self,
        dcx: &DiagCtx,
        profile: BuildProfile,
        optimization: OptimizationMode,
    ) -> CompileResult<TargetMachine> {
        self.target_machine_with_reloc(dcx, profile, optimization, RelocMode::PIC)
    }

    fn target_machine_with_reloc(
        &self,
        dcx: &DiagCtx,
        profile: BuildProfile,
        optimization: OptimizationMode,
        reloc: RelocMode,
    ) -> CompileResult<TargetMachine> {
        let triple = self.triple();
        let target = Target::from_triple(&triple).map_err(|error| {
            dcx.emit_error(
                format!("failed to get target from triple '{}': {error}", triple),
                None,
            );
            crate::error::ReportedError
        })?;
        target
            .create_target_machine(
                &triple,
                &self.cpu,
                &self.features,
                backend_optimization_level(profile, optimization),
                reloc,
                CodeModel::Default,
            )
            .ok_or_else(|| {
                dcx.emit_error(
                    format!("failed to create target machine for triple '{}'", triple),
                    None,
                );
                crate::error::ReportedError
            })
    }
}

fn pointer_abi_alignment(target_data: &TargetData) -> u64 {
    let context = Context::create();
    let pointer_ty = context.ptr_type(AddressSpace::default());
    target_data.get_abi_alignment(&pointer_ty) as u64
}

#[cfg(test)]
mod tests {
    use super::{
        TargetLayout, backend_optimization_level, pointer_abi_alignment, uses_global_isel,
    };
    use crate::{
        compile::config::{BuildProfile, OptLevel, OptimizationMode},
        diagnostics::DiagCtx,
    };
    use inkwell::{
        OptimizationLevel as LlvmOptimizationLevel,
        context::Context,
        targets::{FileType, TargetData},
    };
    use std::path::PathBuf;

    fn pointer_layout(data_layout: &str) -> (u64, u64) {
        let target_data = TargetData::create(data_layout);
        (
            target_data.get_pointer_byte_size(None) as u64,
            pointer_abi_alignment(&target_data),
        )
    }

    fn diagnostics() -> DiagCtx {
        DiagCtx::new(PathBuf::from("."))
    }

    fn emit_smoke_object(layout: &TargetLayout, module_name: &str) -> Vec<u8> {
        let context = Context::create();
        let module = context.create_module(module_name);
        module.set_data_layout(&layout.data_layout());
        module.set_triple(&layout.triple());
        let builder = context.create_builder();
        let function = module.add_function("smoke", context.i32_type().fn_type(&[], false), None);
        let block = context.append_basic_block(function, "entry");
        builder.position_at_end(block);
        builder
            .build_return(Some(&context.i32_type().const_zero()))
            .unwrap();
        module.verify().expect("smoke module should verify");

        layout
            .target_machine()
            .write_to_memory_buffer(&module, FileType::Object)
            .expect("target machine should emit an object")
            .as_slice()
            .to_vec()
    }

    #[test]
    fn pointer_alignment_can_differ_from_pointer_size() {
        let (pointer_size, pointer_align) =
            pointer_layout("E-m:e-p:32:16:32-i8:8:8-i16:16:16-i32:16:32-n8:16:32-a:0:16-S16");

        assert_eq!(pointer_size, 4);
        assert_eq!(pointer_align, 2);
    }

    #[test]
    fn pointer_alignment_matches_size_on_common_x86_64_layout() {
        let (pointer_size, pointer_align) = pointer_layout(
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128",
        );

        assert_eq!(pointer_size, 8);
        assert_eq!(pointer_align, 8);
    }

    #[test]
    fn explicit_optimization_overrides_profile_backend_policy() {
        assert_eq!(
            backend_optimization_level(BuildProfile::Debug, OptimizationMode::Level(OptLevel::O2),),
            LlvmOptimizationLevel::Default
        );
        assert_eq!(
            backend_optimization_level(
                BuildProfile::Release,
                OptimizationMode::Level(OptLevel::O0),
            ),
            LlvmOptimizationLevel::None
        );
        assert_eq!(
            backend_optimization_level(BuildProfile::Debug, OptimizationMode::Level(OptLevel::O3),),
            LlvmOptimizationLevel::Aggressive
        );
    }

    #[test]
    fn llvm_22_uses_global_isel_for_supported_aarch64_o0() {
        let dcx = diagnostics();
        let layout =
            TargetLayout::new(&dcx, Some("aarch64-unknown-linux-gnu"), BuildProfile::Debug)
                .unwrap_or_else(|_| panic!("AArch64 target layout should initialize"));
        assert!(layout.uses_global_isel());

        let o0 = layout
            .create_target_machine(
                &dcx,
                BuildProfile::Release,
                OptimizationMode::Level(OptLevel::O0),
            )
            .unwrap_or_else(|_| panic!("AArch64 O0 target machine should initialize"));
        assert!(uses_global_isel(&o0));

        let o2 = layout
            .create_target_machine(
                &dcx,
                BuildProfile::Debug,
                OptimizationMode::Level(OptLevel::O2),
            )
            .unwrap_or_else(|_| panic!("AArch64 O2 target machine should initialize"));
        assert!(!uses_global_isel(&o2));
    }

    #[test]
    fn llvm_22_keeps_x86_64_on_non_global_instruction_selection() {
        let dcx = diagnostics();
        let layout = TargetLayout::new(&dcx, Some("x86_64-unknown-linux-gnu"), BuildProfile::Debug)
            .unwrap_or_else(|_| panic!("x86-64 target layout should initialize"));
        assert!(!layout.uses_global_isel());
    }

    #[test]
    fn host_target_emits_objects_for_both_profiles() {
        let dcx = diagnostics();
        for profile in [BuildProfile::Debug, BuildProfile::Release] {
            let layout = TargetLayout::new(&dcx, None, profile)
                .unwrap_or_else(|_| panic!("host target layout should initialize"));
            let object = emit_smoke_object(&layout, "host-object-smoke");
            assert!(!object.is_empty());
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn native_macos_target_uses_the_deployment_floor() {
        let dcx = diagnostics();
        let layout = TargetLayout::new(&dcx, None, BuildProfile::Debug)
            .unwrap_or_else(|_| panic!("native macOS target layout should initialize"));
        let expected = format!("-apple-macosx{}", super::MACOS_DEPLOYMENT_TARGET);
        assert!(layout.triple_string().ends_with(&expected));
        assert_eq!(layout.requested_triple(), None);
    }

    #[test]
    fn native_target_does_not_tune_for_the_build_machine() {
        let dcx = diagnostics();
        let layout = TargetLayout::new(&dcx, None, BuildProfile::Release)
            .unwrap_or_else(|_| panic!("host target layout should initialize"));
        assert_eq!(layout.cpu(), super::baseline_cpu(&layout.triple_string()));
        assert_eq!(layout.features(), "");
    }

    #[test]
    fn baseline_cpus_cover_supported_targets() {
        for (triple, cpu) in [
            ("arm64-apple-macosx14.0", "apple-m1"),
            ("aarch64-apple-darwin", "apple-m1"),
            ("x86_64-apple-darwin", "x86-64-v2"),
            ("x86_64-unknown-linux-gnu", "x86-64"),
            ("aarch64-unknown-linux-gnu", "generic"),
        ] {
            assert_eq!(super::baseline_cpu(triple), cpu, "{triple}");
        }
    }

    #[test]
    fn cross_targets_emit_linux_and_macos_objects() {
        let dcx = diagnostics();
        let cases: [(&str, &[u8]); 2] = [
            ("x86_64-unknown-linux-gnu", b"\x7fELF"),
            ("aarch64-apple-darwin", b"\xcf\xfa\xed\xfe"),
        ];

        for (triple, magic) in cases {
            let layout = TargetLayout::new(&dcx, Some(triple), BuildProfile::Debug)
                .unwrap_or_else(|_| panic!("cross target layout should initialize"));
            assert_eq!(layout.requested_triple(), Some(triple));
            let object = emit_smoke_object(&layout, "cross-object-smoke");
            assert!(
                object.starts_with(magic),
                "object for {triple} did not use the expected file format"
            );
        }
    }
}
