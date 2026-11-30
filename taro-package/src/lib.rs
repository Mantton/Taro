//! Taro package sources: the canonical tree hash, Git access, and the package
//! index (`docs/design/package-index.md`). It depends on the compiler without
//! LLVM, so the index's sync bot can build it on its own.

pub mod git;
pub mod index;
pub mod sync;
pub mod tree;

#[cfg(test)]
#[path = "../../test_support.rs"]
mod test_support;
