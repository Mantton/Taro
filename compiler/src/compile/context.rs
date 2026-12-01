use crate::span::Symbol;
use crate::{
    PackageIndex,
    codegen::artifact::ModuleArtifact,
    compile::config::{Config, StdMode},
    diagnostics::DiagCtx,
    error::CompileResult,
    hir::{self, DefinitionID, StdItem},
    mir::{self, Body},
    sema::std_items::{StdItemEntry, StdItemRegistry},
    sema::{
        models::{
            CanonicalGoalKey, ClosureCaptures, ConformanceRecord, ConformanceRecordId,
            ConformanceWitness, Const, Constraint, EnumDefinition, EnumVariant, FloatTy,
            GenericArgument, GenericArguments, GenericParameter, Generics, GoalResult, IntTy,
            InterfaceDefinition, InterfaceGoal, InterfaceReference, InterfaceRequirements,
            LabeledFunctionSignature, SelectionMode, SelectionResult, StructDefinition,
            StructField, Ty, TyKind, TyList, TypeData, UIntTy,
        },
        resolve::models::{
            DefinitionKind, PrimaryType, ResolutionOutput, ScopeData, ScopeEntryData, TypeHead,
            UsageEntryData, Visibility,
        },
    },
    specialize::Instance,
    thir::VariantIndex,
    utils::intern::{InternedInSet, InternedSet, List},
};
#[cfg(feature = "llvm")]
use crate::{codegen::target::TargetLayout, compile::config::BuildProfile};
use bumpalo::Bump;
use ecow::EcoString;
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;
use std::{cell::RefCell, ops::Deref, path::PathBuf};

pub type Gcx<'gcx> = GlobalContext<'gcx>;

#[derive(Debug, Clone, Copy)]
pub(crate) enum ConstEvaluationState {
    Evaluating,
    Evaluated(crate::sema::models::ConstValue),
    Failed,
}

pub(crate) struct ConstantMemberUse<'ctx> {
    pub owner: DefinitionID,
    pub expression: &'ctx hir::Expression,
    pub expected: Option<Ty<'ctx>>,
    pub header_witness: Option<DefinitionID>,
}

#[derive(Clone, Copy)]
pub struct GlobalContext<'arena> {
    context: &'arena CompilerContext<'arena>,
    pub config: &'arena Config,
}

impl<'arena> Deref for GlobalContext<'arena> {
    type Target = &'arena CompilerContext<'arena>;
    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        &self.context
    }
}

impl<'arena> GlobalContext<'arena> {
    pub fn new(
        context: &'arena CompilerContext<'arena>,
        config: &'arena Config,
    ) -> GlobalContext<'arena> {
        GlobalContext { context, config }
    }

    pub fn caller_parameters(self) -> [crate::sema::models::LabeledFunctionParameter<'arena>; 3] {
        use crate::{ast::SourceLocation, sema::models::LabeledFunctionParameter};
        SourceLocation::ALL.map(|location| LabeledFunctionParameter {
            is_lazy: false,
            label: None,
            name: self.intern_symbol(location.parameter_name()),
            ty: match location {
                SourceLocation::Line => self.types.int32,
                _ => self.types.string,
            },
            default_provider: None,
        })
    }

    pub fn byte_array_type(self, size: usize) -> Ty<'arena> {
        Ty::new(
            TyKind::Array {
                element: self.types.uint8,
                len: Const {
                    ty: self.types.uint,
                    kind: crate::sema::models::ConstKind::Value(
                        crate::sema::models::ConstValue::Integer(size as i128),
                    ),
                },
            },
            self,
        )
    }

    pub fn source_location(
        self,
        location: crate::ast::SourceLocation,
        span: crate::span::Span,
    ) -> crate::hir::Literal {
        use crate::{ast::SourceLocation, hir::Literal};
        match location {
            SourceLocation::File => {
                let path = self.dcx.file_path(span.file);
                let relative = path.as_deref().and_then(|path| {
                    if !self.config.is_script {
                        if let Some(relative) =
                            path.strip_prefix(&self.config.src).ok().or_else(|| {
                                self.dcx
                                    .sources()
                                    .resolve(&self.config.src)
                                    .ok()
                                    .and_then(|root| path.strip_prefix(root).ok())
                            })
                        {
                            return Some(relative);
                        }
                    }
                    path.file_name().map(std::path::Path::new)
                });
                Literal::String(
                    self.intern_symbol(
                        &relative
                            .unwrap_or(std::path::Path::new("<unknown>"))
                            .to_string_lossy(),
                    ),
                )
            }
            SourceLocation::Line => Literal::Integer {
                value: span.start.line as i128 + 1,
                suffix: Some(crate::parse::IntegerTypeSuffix::I32),
            },
            SourceLocation::Function => Literal::String(
                self.dcx
                    .enclosing_function(span)
                    .unwrap_or_else(|| self.intern_symbol("<module>")),
            ),
        }
    }

    pub fn package_index(self) -> PackageIndex {
        self.config.index
    }

    pub fn cache_package_ident(self, ident: EcoString) {
        self.context
            .store
            .package_idents
            .borrow_mut()
            .insert(self.package_index(), ident);
    }

    /// The name of `pkg`, and its name and version, when the build holds
    /// several copies of it.
    pub fn package_label(self, pkg: PackageIndex) -> Option<(EcoString, EcoString)> {
        let ident = self.package_ident(pkg)?;
        self.context
            .store
            .package_labels
            .borrow()
            .get(&ident)
            .cloned()
    }

    pub fn package_ident(self, pkg: PackageIndex) -> Option<EcoString> {
        self.context
            .store
            .package_idents
            .borrow()
            .get(&pkg)
            .cloned()
    }

    pub fn intern_symbol(self, text: &str) -> Symbol {
        self.interner().intern(text)
    }

    pub fn symbol_eq(self, symbol: impl std::borrow::Borrow<Symbol>, text: &str) -> bool {
        self.interner().matches(*symbol.borrow(), text)
    }

    pub fn symbol_text(self, symbol: impl std::borrow::Borrow<Symbol>) -> EcoString {
        self.interner().text(*symbol.borrow())
    }

    pub(crate) fn interner(self) -> &'arena crate::interner::SessionInterner {
        &self.context.dcx.symbols
    }
}

impl<'arena> GlobalContext<'arena> {
    pub fn cache_type(self, id: DefinitionID, ty: Ty<'arena>) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        database.def_to_ty.insert(id, ty);
    }

    pub fn cache_const(self, id: DefinitionID, value: Const<'arena>) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        database.def_to_const.insert(id, value);
    }

    pub(crate) fn register_const_definition(self, id: DefinitionID, node: &hir::Constant) {
        if self.definition_kind(id) == DefinitionKind::AssociatedConstant
            && let Some(owner) = self.definition_parent(id)
        {
            self.store
                .constant_header_names
                .borrow_mut()
                .entry(node.identifier.symbol)
                .or_default()
                .push((owner, id));
        }
        self.store
            .const_definitions
            .borrow_mut()
            .insert(id, self.store.arenas.hir_constants.alloc(node.clone()));
        self.store.const_eval_states.borrow_mut().remove(&id);
    }

    pub(crate) fn register_const_fn_definition(
        self,
        id: DefinitionID,
        node: &hir::Function,
        fn_ctx: hir::FunctionContext,
    ) {
        self.store
            .const_fn_definitions
            .borrow_mut()
            .insert(id, (self.store.arenas.const_functions.alloc(node.clone()), fn_ctx));
    }

    pub(crate) fn const_fn_definition(
        self,
        id: DefinitionID,
    ) -> Option<(&'arena hir::Function, hir::FunctionContext)> {
        self.store.const_fn_definitions.borrow().get(&id).copied()
    }

    pub(crate) fn register_for_loop_iter_call(self, call_id: hir::NodeID, is_await: bool) {
        self.store
            .for_loop_iter_calls
            .borrow_mut()
            .insert(call_id, is_await);
    }

    pub(crate) fn for_loop_iter_call_is_await(self, call_id: hir::NodeID) -> Option<bool> {
        self.store
            .for_loop_iter_calls
            .borrow()
            .get(&call_id)
            .copied()
    }

    pub(crate) fn clear_const_evaluation_cache(self) {
        let package = self.package_index();
        self.store.constant_header_names.borrow_mut().clear();
        self.store.pending_conformances.borrow_mut().clear();
        self.store.pending_class_bases.borrow_mut().clear();
        self.store.collecting_constant_headers.set(true);
        self.store.header_fields.take();
        self.store.decoder_headers.take();
        self.store.constant_member_uses.borrow_mut().clear();
        self.store
            .constant_extension_targets
            .borrow_mut()
            .retain(|id, _| id.package() != package);
        self.store
            .const_definitions
            .borrow_mut()
            .retain(|id, _| id.package() != package);
        self.store
            .const_fn_definitions
            .borrow_mut()
            .retain(|id, _| id.package() != package);
        self.store
            .const_eval_states
            .borrow_mut()
            .retain(|id, _| id.package() != package);
        self.store
            .const_eval_stack
            .borrow_mut()
            .retain(|id| id.package() != package);
        self.with_type_database(package, |database| {
            database.def_to_const.clear();
        });
    }

    /// Locally declared constant identities are available before method
    /// signatures, including signatures that use these constants as lengths.
    pub(crate) fn named_constant_headers(self, name: Symbol) -> Vec<(DefinitionID, DefinitionID)> {
        self.store
            .constant_header_names
            .borrow()
            .get(&name)
            .cloned()
            .unwrap_or_default()
    }

    pub(crate) fn const_definition(self, id: DefinitionID) -> Option<&'arena hir::Constant> {
        self.store.const_definitions.borrow().get(&id).copied()
    }

    pub(crate) fn const_evaluation_state(self, id: DefinitionID) -> Option<ConstEvaluationState> {
        self.store.const_eval_states.borrow().get(&id).copied()
    }

    pub(crate) fn set_const_evaluation_state(self, id: DefinitionID, state: ConstEvaluationState) {
        self.store.const_eval_states.borrow_mut().insert(id, state);
    }

    pub(crate) fn push_const_evaluation(self, id: DefinitionID) {
        self.store.const_eval_stack.borrow_mut().push(id);
    }

    pub(crate) fn pop_const_evaluation(self, id: DefinitionID) {
        let popped = self.store.const_eval_stack.borrow_mut().pop();
        debug_assert_eq!(popped, Some(id));
    }

    pub(crate) fn constant_evaluation_cycle(self, id: DefinitionID) -> Vec<DefinitionID> {
        let stack = self.store.const_eval_stack.borrow();
        let start = stack
            .iter()
            .position(|candidate| *candidate == id)
            .unwrap_or(0);
        stack[start..].to_vec()
    }

    pub fn cache_static_mutability(self, id: DefinitionID, mutability: hir::Mutability) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        database.def_to_static_mutability.insert(id, mutability);
    }

    /// Updates the constraints for a definition, overwriting any existing entry.
    ///
    /// This is used during multi-pass constraint collection where bounds are collected first
    /// and committed to the database so that subsequent constraint generation (e.g., for
    /// associated type projections) can resolve against them.
    ///
    /// Also invalidates the canonical constraints cache to ensure re-computation.
    pub fn update_constraints(
        self,
        id: DefinitionID,
        constraints: Vec<crate::span::Spanned<Constraint<'arena>>>,
    ) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        database.def_to_constraints.insert(id, constraints);
        // Invalidate canonical constraints cache to ensure re-computation
        database.def_to_canon_constraints.remove(&id);
    }

    pub fn constraints_of(self, id: DefinitionID) -> Vec<crate::span::Spanned<Constraint<'arena>>> {
        self.with_type_database(id.package(), |db| {
            db.def_to_constraints.get(&id).cloned().unwrap_or_default()
        })
    }

    pub fn cache_canonical_constraints(
        self,
        id: DefinitionID,
        constraints: Vec<crate::span::Spanned<Constraint<'arena>>>,
    ) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        database.def_to_canon_constraints.insert(id, constraints);
    }

    pub fn canonical_constraints_of(
        self,
        id: DefinitionID,
    ) -> Vec<crate::span::Spanned<Constraint<'arena>>> {
        self.with_type_database(id.package(), |db| {
            db.def_to_canon_constraints
                .get(&id)
                .cloned()
                .unwrap_or_default()
        })
    }

    pub fn cache_alias_type(self, id: DefinitionID, ty: Ty<'arena>) {
        self.with_type_database(id.package(), |db| {
            db.resolved_aliases.insert(id, ty);
        });
    }

    pub fn cache_interface_alias(
        self,
        id: DefinitionID,
        interfaces: Vec<InterfaceReference<'arena>>,
    ) {
        let interfaces = self
            .context
            .store
            .arenas
            .global
            .alloc_slice_copy(&interfaces);
        self.with_type_database(id.package(), |db| {
            db.resolved_interface_aliases.insert(id, interfaces);
        });
    }

    pub fn cache_signature(self, id: DefinitionID, sig: LabeledFunctionSignature<'arena>) {
        let has_lazy = sig.inputs.iter().any(|p| p.is_lazy);
        {
            let mut cache = self.context.store.type_databases.borrow_mut();
            let package_index = id.package();
            let database = cache.entry(package_index).or_insert_with(Default::default);
            let alloc = self.context.store.arenas.function_signatures.alloc(sig);
            database.def_to_fn_sig.insert(id, alloc);
        }
        if has_lazy {
            self.invalidate_lazy_callable_names();
        }
    }

    pub fn invalidate_lazy_callable_names(self) {
        self.context.store.lazy_callable_names.borrow_mut().take();
    }

    pub fn cache_async_body_output(self, id: DefinitionID, ty: Ty<'arena>) {
        self.with_type_database(id.package(), |db| {
            db.def_to_async_body_output.insert(id, ty);
        });
    }

    pub fn cache_struct_definition(self, id: DefinitionID, def: StructDefinition<'arena>) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        let alloc = self.context.store.arenas.struct_definitions.alloc(def);
        database.def_to_struct_def.insert(id, alloc);
    }

    pub fn cache_enum_definition(self, id: DefinitionID, def: EnumDefinition<'arena>) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        let alloc = self.context.store.arenas.enum_definitions.alloc(def);
        database.def_to_enum_def.insert(id, alloc);
    }

    pub fn cache_impl_type_head(self, impl_id: DefinitionID, head: TypeHead) {
        self.with_type_database(impl_id.package(), |db| {
            db.impl_to_type_head.insert(impl_id, head);
            db.type_head_to_impls.entry(head).or_default().push(impl_id);
        });
    }

    pub fn cache_impl_target_ty(self, impl_id: DefinitionID, ty: Ty<'arena>) {
        self.with_type_database(impl_id.package(), |db| {
            db.impl_to_target_ty.insert(impl_id, ty);
        });
    }

    pub fn insert_conformance_record(
        self,
        record: ConformanceRecord<'arena>,
    ) -> ConformanceRecordId {
        let package = self.package_index();
        self.with_session_type_database(|db| {
            let id = ConformanceRecordId::new(package, db.next_conformance_record_index);
            db.next_conformance_record_index += 1;
            db.conformance_records.insert(id, record);
            db.conformance_by_interface_head
                .entry((record.interface.id, record.target))
                .or_default()
                .push(id);
            db.conformance_by_interface
                .entry(record.interface.id)
                .or_default()
                .push(id);
            db.conformance_by_head
                .entry(record.target)
                .or_default()
                .push(id);
            db.conformance_by_extension
                .entry(record.extension)
                .or_default()
                .push(id);
            // New impls can change selection/witness answers for already-cached goals.
            db.selection_cache.clear();
            db.witness_cache.clear();
            id
        })
    }

    pub fn conformance_record(self, id: ConformanceRecordId) -> Option<ConformanceRecord<'arena>> {
        self.with_type_database(id.package, |db| db.conformance_records.get(&id).cloned())
    }

    pub fn conformance_records_for_interface(
        self,
        package: PackageIndex,
        interface_id: DefinitionID,
    ) -> Vec<ConformanceRecord<'arena>> {
        self.with_type_database(package, |db| {
            db.conformance_by_interface
                .get(&interface_id)
                .into_iter()
                .flat_map(|ids| ids.iter())
                .filter_map(|id| db.conformance_records.get(id).cloned())
                .collect()
        })
    }

    pub fn conformance_records_for_extension(
        self,
        package: PackageIndex,
        extension: DefinitionID,
    ) -> Vec<ConformanceRecord<'arena>> {
        self.with_type_database(package, |db| {
            db.conformance_by_extension
                .get(&extension)
                .into_iter()
                .flat_map(|ids| ids.iter())
                .filter_map(|id| db.conformance_records.get(id).cloned())
                .collect()
        })
    }

    pub fn all_conformance_records(self, package: PackageIndex) -> Vec<ConformanceRecord<'arena>> {
        self.with_type_database(package, |db| {
            db.conformance_records.values().copied().collect()
        })
    }

    pub fn get_selection_cache(
        self,
        package: PackageIndex,
        key: CanonicalGoalKey<'arena>,
    ) -> Option<SelectionResult<'arena>> {
        self.with_type_database(package, |db| db.selection_cache.get(&key).cloned())
    }

    pub fn put_selection_cache(
        self,
        package: PackageIndex,
        key: CanonicalGoalKey<'arena>,
        value: SelectionResult<'arena>,
    ) {
        self.with_type_database(package, |db| {
            db.selection_cache.insert(key, value);
        });
    }

    pub fn get_witness_cache(
        self,
        package: PackageIndex,
        key: CanonicalGoalKey<'arena>,
    ) -> Option<ConformanceWitness<'arena>> {
        self.with_type_database(package, |db| db.witness_cache.get(&key).cloned())
    }

    pub fn put_witness_cache(
        self,
        package: PackageIndex,
        key: CanonicalGoalKey<'arena>,
        value: ConformanceWitness<'arena>,
    ) {
        self.with_type_database(package, |db| {
            db.witness_cache.insert(key, value);
        });
    }

    pub fn select_interface_impl(
        self,
        goal: InterfaceGoal<'arena>,
        mode: SelectionMode,
    ) -> SelectionResult<'arena> {
        crate::sema::impl_engine::select_interface_impl(self, goal, mode)
    }

    pub fn prove_interface_goal(
        self,
        goal: InterfaceGoal<'arena>,
        mode: SelectionMode,
    ) -> GoalResult {
        crate::sema::impl_engine::prove_interface_goal(self, goal, mode)
    }

    pub fn build_conformance_witness(
        self,
        goal: InterfaceGoal<'arena>,
        mode: SelectionMode,
    ) -> Result<ConformanceWitness<'arena>, crate::sema::models::SelectionError<'arena>> {
        crate::sema::impl_engine::build_conformance_witness(self, goal, mode)
    }

    pub fn cache_generics(self, id: DefinitionID, generics: Generics) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        let generics = self.context.store.arenas.generics.alloc(generics);
        let ok = database.def_to_generics.insert(id, generics).is_none();
        debug_assert!(ok, "duplicated generic information")
    }

    pub fn cache_generic_type_default(self, param_id: DefinitionID, ty: Ty<'arena>) {
        self.with_type_database(param_id.package(), |db| {
            db.generic_type_defaults.insert(param_id, ty);
        });
    }

    pub fn try_generic_type_default(self, param_id: DefinitionID) -> Option<Ty<'arena>> {
        self.with_type_database(param_id.package(), |db| {
            db.generic_type_defaults.get(&param_id).copied()
        })
    }

    pub fn cache_generic_const_param_ty(self, param_id: DefinitionID, ty: Ty<'arena>) {
        self.with_type_database(param_id.package(), |db| {
            db.generic_const_param_tys.insert(param_id, ty);
        });
    }

    pub fn try_generic_const_param_ty(self, param_id: DefinitionID) -> Option<Ty<'arena>> {
        self.with_type_database(param_id.package(), |db| {
            db.generic_const_param_tys.get(&param_id).copied()
        })
    }

    pub fn cache_generic_const_default(self, param_id: DefinitionID, value: Const<'arena>) {
        self.with_type_database(param_id.package(), |db| {
            db.generic_const_defaults.insert(param_id, value);
        });
    }

    pub fn try_generic_const_default(self, param_id: DefinitionID) -> Option<Const<'arena>> {
        self.with_type_database(param_id.package(), |db| {
            db.generic_const_defaults.get(&param_id).copied()
        })
    }

    pub fn cache_attributes(self, id: DefinitionID, attributes: hir::AttributeList) {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let package_index = id.package();
        let database = cache.entry(package_index).or_insert_with(Default::default);
        let attributes = self.context.store.arenas.attributes.alloc(attributes);
        let ok = database.def_to_attributes.insert(id, attributes).is_none();
        debug_assert!(ok, "duplicated attribute information")
    }

    pub fn cache_definition_unsafe(self, id: DefinitionID, is_unsafe: bool) {
        self.with_type_database(id.package(), |db| {
            if is_unsafe {
                db.def_to_unsafe.insert(id);
            } else {
                db.def_to_unsafe.remove(&id);
            }
        });
    }

    pub fn cache_definition_const(self, id: DefinitionID, is_const: bool) {
        self.with_type_database(id.package(), |db| {
            if is_const {
                db.def_to_const_fn.insert(id);
            } else {
                db.def_to_const_fn.remove(&id);
            }
        });
    }

    pub fn definition_is_const(self, id: DefinitionID) -> bool {
        self.with_type_database(id.package(), |db| db.def_to_const_fn.contains(&id))
    }

    /// Record that `node` is a `${...}` value of an interpolated string.
    pub fn mark_interpolation_argument(self, node: hir::NodeID) {
        self.context
            .store
            .interpolation_arguments
            .borrow_mut()
            .entry(self.package_index())
            .or_default()
            .insert(node);
    }

    /// Whether `node`, in the package being compiled, is a `${...}` value.
    pub fn is_interpolation_argument(self, node: hir::NodeID) -> bool {
        self.context
            .store
            .interpolation_arguments
            .borrow()
            .get(&self.package_index())
            .is_some_and(|nodes| nodes.contains(&node))
    }

    /// Record that `node` was supplied as a trailing closure argument.
    pub fn mark_trailing_closure_argument(self, node: hir::NodeID) {
        self.context
            .store
            .trailing_closure_arguments
            .borrow_mut()
            .entry(self.package_index())
            .or_default()
            .insert(node);
    }

    /// Whether `node`, in the package being compiled, was supplied as a trailing closure.
    pub fn is_trailing_closure_argument(self, node: hir::NodeID) -> bool {
        self.context
            .store
            .trailing_closure_arguments
            .borrow()
            .get(&self.package_index())
            .is_some_and(|nodes| nodes.contains(&node))
    }

    pub fn allocate_synthetic_id(self, package: PackageIndex) -> DefinitionID {
        let store = &self.context.store;
        let id = store.next_synthetic_id.get();
        store.next_synthetic_id.set(id + 1);
        // Offset to avoid collision with low IDs
        let index = 0xF000_0000u32
            .checked_add(id)
            .expect("exhausted compiler-generated definition IDs");
        DefinitionID::new(
            package,
            crate::sema::resolve::models::DefinitionIndex::from_raw(index),
        )
    }

    pub fn register_synthetic_definition(
        self,
        id: DefinitionID,
        def: crate::sema::models::SyntheticDefinition<'arena>,
    ) {
        // Metadata imports reserve the same namespace as fresh synthesis.
        // Parameter identities can immediately follow the function's ID and
        // are not separate entries in synthetic_definitions.
        let mut next = self.store.next_synthetic_id.get();
        for reserved in
            std::iter::once(id).chain(def.generics.parameters.iter().map(|parameter| parameter.id))
        {
            let index = reserved.index().raw();
            if index >= 0xF000_0000 {
                next = next.max(index - 0xF000_0000 + 1);
            }
        }
        self.store.next_synthetic_id.set(next);
        let has_lazy = def.signature.inputs.iter().any(|p| p.is_lazy);
        self.context
            .store
            .synthetic_definitions
            .borrow_mut()
            .insert(id, def);
        if has_lazy {
            self.invalidate_lazy_callable_names();
        }
    }

    /// True if any declared, imported, or synthetic callable named `name`
    /// has a `@lazy` parameter. Cached across the session so eager calls skip
    /// lazy-argument candidate tracking in O(1).
    pub fn has_lazy_callable_named(self, name: Symbol) -> bool {
        if self.store.lazy_callable_names.borrow().is_none() {
            let mut names = FxHashSet::default();
            let ids: Vec<DefinitionID> = self
                .store
                .type_databases
                .borrow()
                .values()
                .flat_map(|db| {
                    db.def_to_fn_sig
                        .iter()
                        .filter(|(_, sig)| sig.inputs.iter().any(|p| p.is_lazy))
                        .map(|(id, _)| *id)
                })
                .collect();
            for id in ids {
                if let Some(ident) = self.try_definition_ident(id) {
                    names.insert(ident.symbol);
                }
            }
            for def in self.store.synthetic_definitions.borrow().values() {
                if def.signature.inputs.iter().any(|p| p.is_lazy) {
                    names.insert(def.name);
                }
            }
            *self.store.lazy_callable_names.borrow_mut() = Some(names);
        }
        self.store
            .lazy_callable_names
            .borrow()
            .as_ref()
            .is_some_and(|names| !names.is_empty() && names.contains(&name))
    }

    /// Full concrete layout is required before emitting these helper bodies.
    pub fn is_instance_generated(self, id: DefinitionID) -> bool {
        self.store
            .synthetic_definitions
            .borrow()
            .get(&id)
            .is_some_and(|definition| definition.kind.is_instance_generated())
    }

    pub fn definition_is_clone_method(self, method: DefinitionID) -> bool {
        let gcx = self;
        let Some(clone) = gcx.std_item_def(crate::hir::StdItem::Clone) else {
            return false;
        };
        if gcx.is_builtin_clone(method) {
            return true;
        }
        let Some(parent) = gcx.definition_parent(method) else {
            return false;
        };
        parent == clone
            || gcx
                .conformance_records_for_extension(parent.package(), parent)
                .iter()
                .any(|record| record.interface.id == clone)
    }

    pub fn is_builtin_clone(self, id: DefinitionID) -> bool {
        self.store
            .synthetic_definitions
            .borrow()
            .get(&id)
            .is_some_and(|definition| definition.kind.is_builtin_clone())
    }

    pub fn is_tuple_conformance(self, id: DefinitionID) -> bool {
        self.store
            .synthetic_definitions
            .borrow()
            .get(&id)
            .is_some_and(|definition| definition.kind.is_tuple_conformance())
    }

    pub fn is_primitive_operator(self, id: DefinitionID) -> bool {
        self.store
            .synthetic_definitions
            .borrow()
            .get(&id)
            .is_some_and(|definition| definition.kind.is_primitive_operator())
    }

    pub fn register_default_value_expr(
        self,
        id: DefinitionID,
        expr: &'arena hir::Expression,
        caller_bindings: Option<[hir::NodeID; 3]>,
    ) {
        self.context
            .store
            .default_value_exprs
            .borrow_mut()
            .insert(id, (expr, caller_bindings));
    }

    pub fn register_sync_generator(self, id: DefinitionID, element_ty: Ty<'arena>) {
        self.context
            .store
            .sync_generators
            .borrow_mut()
            .insert(id, element_ty);
    }

    pub fn sync_generator_element_ty(self, id: DefinitionID) -> Option<Ty<'arena>> {
        self.context.store.sync_generators.borrow().get(&id).copied()
    }

    pub fn register_async_generator(self, id: DefinitionID, element_ty: Ty<'arena>) {
        self.context
            .store
            .async_generators
            .borrow_mut()
            .insert(id, element_ty);
    }

    pub fn async_generator_element_ty(self, id: DefinitionID) -> Option<Ty<'arena>> {
        self.context
            .store
            .async_generators
            .borrow()
            .get(&id)
            .copied()
    }

    pub fn generator_element_ty(self, id: DefinitionID) -> Option<Ty<'arena>> {
        self.sync_generator_element_ty(id)
            .or_else(|| self.async_generator_element_ty(id))
    }

    pub fn queue_synthetic_mir_body(self, id: DefinitionID, body: Body<'arena>) {
        self.context
            .store
            .queued_mir_bodies
            .borrow_mut()
            .insert(id, body);
    }

    pub fn take_queued_mir_bodies(self) -> FxHashMap<DefinitionID, Body<'arena>> {
        std::mem::take(&mut *self.context.store.queued_mir_bodies.borrow_mut())
    }
}

impl<'arena> GlobalContext<'arena> {
    #[track_caller]
    #[inline]
    pub fn with_type_database<F, T>(self, index: PackageIndex, func: F) -> T
    where
        F: FnOnce(&mut TypeDatabase<'arena>) -> T,
    {
        let mut cache = self.context.store.type_databases.borrow_mut();
        let database = cache.entry(index).or_insert_with(Default::default);
        func(database)
    }

    #[track_caller]
    #[inline]
    pub fn with_session_type_database<F, T>(self, func: F) -> T
    where
        F: FnOnce(&mut TypeDatabase<'arena>) -> T,
    {
        self.with_type_database(self.package_index(), func)
    }
}

// Package iteration helpers
impl<'arena> GlobalContext<'arena> {
    /// Returns package indices for all dependencies plus std (if available).
    /// Does NOT include the current session package.
    pub fn visible_packages(self) -> Vec<PackageIndex> {
        let mapping = self.store.package_mapping.borrow();
        let mut deps: Vec<_> = self
            .config
            .dependencies
            .values()
            .filter_map(|ident| mapping.get(ident.as_str()).cloned())
            .collect();
        drop(mapping);

        // Always include std for Foundation type lookups
        if let Some(std_pkg) = self.std_package_index() {
            if !deps.contains(&std_pkg) {
                deps.push(std_pkg);
            }
        }
        deps
    }

    /// Search session first, then all visible packages. Returns first Some result.
    pub fn find_in_databases<F, T>(self, func: F) -> Option<T>
    where
        F: Fn(&mut TypeDatabase<'arena>) -> Option<T>,
    {
        // Check session first
        if let Some(result) = self.with_session_type_database(&func) {
            return Some(result);
        }

        // Check dependencies
        for index in self.visible_packages() {
            if let Some(result) = self.with_type_database(index, &func) {
                return Some(result);
            }
        }
        None
    }

    /// Collect from session first, then from all visible packages.
    pub fn collect_from_databases<F, T>(self, mut func: F) -> Vec<T>
    where
        F: FnMut(&mut TypeDatabase<'arena>) -> Vec<T>,
    {
        let mut results = self.with_session_type_database(&mut func);
        for index in self.visible_packages() {
            results.extend(self.with_type_database(index, &mut func));
        }
        results
    }

    /// Search every input owner, even when its type is known only through
    /// dependency metadata. Foreign receiver conformances may live alongside
    /// an interface argument rather than the receiver or interface itself.
    pub(crate) fn conformance_ownership_packages(
        self,
        interface: DefinitionID,
        receiver: Ty<'arena>,
        arguments: GenericArguments<'arena>,
    ) -> Vec<PackageIndex> {
        use crate::sema::tycheck::visit::{TypeSuperVisitable, TypeVisitable, TypeVisitor};
        struct Owners<'ctx> {
            gcx: Gcx<'ctx>,
            packages: Vec<PackageIndex>,
        }
        impl<'ctx> TypeVisitor<'ctx> for Owners<'ctx> {
            fn visit_ty(&mut self, ty: Ty<'ctx>) -> bool {
                let ty = crate::sema::tycheck::utils::normalize_aliases(self.gcx, ty);
                match ty.kind() {
                    crate::sema::models::TyKind::Adt(def, _) => {
                        self.packages.push(def.id.package())
                    }
                    crate::sema::models::TyKind::Closure { closure_def_id, .. } => {
                        self.packages.push(closure_def_id.package())
                    }
                    _ => {}
                }
                ty.super_visit_with(self)
            }
        }
        let mut owners = Owners {
            gcx: self,
            packages: self.visible_packages(),
        };
        receiver.visit_with(&mut owners);
        arguments.visit_with(&mut owners);
        for ancestor in self.class_ancestry(receiver) {
            ancestor.visit_with(&mut owners);
        }
        let mut packages = owners.packages;
        packages.extend([self.package_index(), interface.package()]);
        packages.sort_unstable();
        packages.dedup();
        packages
    }
}

impl<'arena> GlobalContext<'arena> {
    #[inline]
    pub fn get_type(self, id: DefinitionID) -> Ty<'arena> {
        self.with_type_database(id.package(), |db| {
            *db.def_to_ty.get(&id).expect("type of definition")
        })
    }

    pub fn try_get_type(self, id: DefinitionID) -> Option<Ty<'arena>> {
        self.with_type_database(id.package(), |db| db.def_to_ty.get(&id).copied())
    }

    pub fn try_get_const(self, id: DefinitionID) -> Option<Const<'arena>> {
        self.with_type_database(id.package(), |db| db.def_to_const.get(&id).cloned())
    }

    pub fn try_get_static_mutability(self, id: DefinitionID) -> Option<hir::Mutability> {
        self.with_type_database(id.package(), |db| {
            db.def_to_static_mutability.get(&id).copied()
        })
    }

    pub fn try_get_alias_type(self, id: DefinitionID) -> Option<Ty<'arena>> {
        self.with_type_database(id.package(), |db| db.resolved_aliases.get(&id).cloned())
    }

    pub fn try_get_interface_alias(
        self,
        id: DefinitionID,
    ) -> Option<&'arena [InterfaceReference<'arena>]> {
        self.with_type_database(id.package(), |db| {
            db.resolved_interface_aliases.get(&id).copied()
        })
    }

    pub fn is_interface_alias(self, id: DefinitionID) -> bool {
        self.with_type_database(id.package(), |db| {
            db.resolved_interface_aliases.contains_key(&id)
                || db.alias_table.interface_sets.contains_key(&id)
        })
    }

    #[inline]
    pub fn get_alias_type(self, id: DefinitionID) -> Ty<'arena> {
        self.with_type_database(id.package(), |db| {
            *db.resolved_aliases
                .get(&id)
                .expect("alias type of definition")
        })
    }

    pub fn get_signature(self, id: DefinitionID) -> &'arena LabeledFunctionSignature<'arena> {
        self.try_get_signature(id)
            .expect("fn signature of definition")
    }

    pub fn try_get_signature(
        self,
        id: DefinitionID,
    ) -> Option<&'arena LabeledFunctionSignature<'arena>> {
        let synthetic_sig = {
            let defs = self.context.store.synthetic_definitions.borrow();
            defs.get(&id).map(|def| def.signature)
        };
        if let Some(signature) = synthetic_sig {
            return Some(signature);
        }

        self.with_type_database(id.package(), |db| db.def_to_fn_sig.get(&id).copied())
    }

    pub fn function_body_output(self, id: DefinitionID) -> Ty<'arena> {
        if let Some(ty) = self.with_type_database(id.package(), |db| {
            db.def_to_async_body_output.get(&id).copied()
        }) {
            ty
        } else {
            self.get_signature(id).output
        }
    }

    pub fn definition_is_async(self, id: DefinitionID) -> bool {
        if let Some(def) = self.store.synthetic_definitions.borrow().get(&id)
            && let crate::sema::models::SyntheticDefinitionKind::FunctionPointerCall { is_async } =
                def.kind
        {
            return is_async;
        }
        self.with_type_database(id.package(), |db| {
            db.def_to_async_body_output.contains_key(&id)
        })
    }

    pub fn async_handle_ty(self) -> Ty<'arena> {
        self.store
            .interners
            .intern_ty(TyKind::Pointer(self.types.uint8, hir::Mutability::Mutable))
    }

    /// Get closure capture information for a closure definition.
    pub fn get_closure_captures(self, id: DefinitionID) -> Option<ClosureCaptures<'arena>> {
        self.with_type_database(id.package(), |db| db.closure_captures.get(&id).cloned())
    }

    /// Store closure capture information.
    pub fn cache_closure_captures(self, id: DefinitionID, captures: ClosureCaptures<'arena>) {
        self.with_type_database(id.package(), |db| {
            db.closure_captures.insert(id, captures);
        });
    }

    #[track_caller]
    pub fn get_struct_definition(self, id: DefinitionID) -> &'arena StructDefinition<'arena> {
        self.with_type_database(id.package(), |db| db.def_to_struct_def.get(&id).cloned())
            .expect("struct definition of definition")
    }

    pub fn try_get_struct_definition(
        self,
        id: DefinitionID,
    ) -> Option<&'arena StructDefinition<'arena>> {
        self.with_type_database(id.package(), |db| db.def_to_struct_def.get(&id).cloned())
    }

    pub fn lookup_field_in_type_head(
        self,
        head: TypeHead,
        name: Symbol,
    ) -> Option<StructField<'arena>> {
        let TypeHead::Nominal(def_id) = head else {
            return None;
        };

        if self.definition_kind(def_id) != DefinitionKind::Struct {
            return None;
        }

        let def = self.get_struct_definition(def_id);
        def.fields.iter().find(|field| field.name == name).copied()
    }

    pub fn get_enum_definition(self, id: DefinitionID) -> &'arena EnumDefinition<'arena> {
        self.with_type_database(id.package(), |db| {
            *db.def_to_enum_def
                .get(&id)
                .expect("enum definition of definition")
        })
    }

    pub fn try_get_enum_definition(
        self,
        id: DefinitionID,
    ) -> Option<&'arena EnumDefinition<'arena>> {
        self.with_type_database(id.package(), |db| db.def_to_enum_def.get(&id).cloned())
    }

    pub fn enum_variant_by_index(
        self,
        enum_id: DefinitionID,
        index: VariantIndex,
    ) -> EnumVariant<'arena> {
        let def = self.get_enum_definition(enum_id);
        *def.variants.get(index.index()).expect("enum variant index")
    }

    pub fn get_interface_requirements(
        self,
        id: DefinitionID,
    ) -> Option<&'arena InterfaceRequirements<'arena>> {
        self.with_type_database(id.package(), |db| {
            db.interface_requirements.get(&id).cloned()
        })
    }

    pub fn get_interface_definition(
        self,
        id: DefinitionID,
    ) -> Option<&'arena InterfaceDefinition<'arena>> {
        self.with_type_database(id.package(), |db| db.def_to_iface_def.get(&id).cloned())
    }

    pub fn get_impl_type_head(self, impl_id: DefinitionID) -> Option<TypeHead> {
        self.with_type_database(impl_id.package(), |db| {
            db.impl_to_type_head.get(&impl_id).cloned()
        })
    }

    pub fn get_impl_target_ty(self, impl_id: DefinitionID) -> Option<Ty<'arena>> {
        self.with_type_database(impl_id.package(), |db| {
            db.impl_to_target_ty.get(&impl_id).cloned()
        })
    }

    /// Get the Self type for an impl block.
    /// - For struct/enum impls: returns the concrete type
    /// - For interface impls: returns the Self type parameter
    pub fn get_impl_self_ty(self, impl_id: DefinitionID) -> Option<Ty<'arena>> {
        if let Some(target) = self.get_impl_target_ty(impl_id) {
            return Some(target);
        }

        let head = self.get_impl_type_head(impl_id)?;
        match head {
            TypeHead::Nominal(target_id) => match self.definition_kind(target_id) {
                DefinitionKind::Interface => {
                    // For interface impls, Self is the abstract Self parameter
                    Some(self.types.self_type_parameter)
                }
                DefinitionKind::Struct | DefinitionKind::Enum => self
                    .get_impl_target_ty(impl_id)
                    .or_else(|| Some(self.get_type(target_id))),
                _ => None,
            },
            TypeHead::Primary(p) => self.get_impl_target_ty(impl_id).or_else(|| {
                Some(match p {
                    PrimaryType::Int(k) => Ty::new_int(self, k),
                    PrimaryType::UInt(k) => Ty::new_uint(self, k),
                    PrimaryType::Float(k) => Ty::new_float(self, k),
                    PrimaryType::String => self.types.string,
                    PrimaryType::Bool => self.types.bool,
                    PrimaryType::Rune => self.types.rune,
                })
            }),
            TypeHead::Tuple(_)
            | TypeHead::Reference
            | TypeHead::Pointer(_)
            | TypeHead::Array
            | TypeHead::Closure(_) => self.get_impl_target_ty(impl_id),
            TypeHead::Parameter(parameter_id) => {
                let parameter = self
                    .generics_of(impl_id)
                    .parameters
                    .iter()
                    .find(|parameter| parameter.id == parameter_id)?;
                Some(Ty::new(
                    TyKind::Parameter(GenericParameter {
                        index: parameter.index,
                        name: parameter.name,
                    }),
                    self,
                ))
            }
        }
    }

    pub fn class_default_contract(
        self,
        id: DefinitionID,
    ) -> Option<crate::sema::models::ClassDefaultContract> {
        self.with_type_database(id.package(), |database| {
            database.def_to_class_default_contract.get(&id).copied()
        })
    }

    pub fn get_mir_body(self, id: DefinitionID) -> &'arena mir::Body<'arena> {
        let packages = self.context.store.mir_packages.borrow();
        let package = packages.get(&id.package()).expect("mir package");
        *package.functions.get(&id).expect("mir body")
    }

    /// Return the target/profile-local MIR for one concrete codegen instance.
    ///
    /// Serialized MIR intentionally stops before escape placement and
    /// safepoint insertion. Those decisions mutate locals and the CFG, so a
    /// generic definition cannot safely share them between instantiations.
    pub fn get_instance_mir_body(
        self,
        instance: Instance<'arena>,
    ) -> CompileResult<&'arena mir::Body<'arena>> {
        mir::analysis::class_self::validate_instance(self, instance.def_id(), instance.args)?;
        if let Some(body) = self
            .context
            .store
            .instance_mir_bodies
            .borrow()
            .get(&instance)
            .copied()
        {
            return Ok(body);
        }

        let mut body = if self.is_builtin_clone(instance.def_id()) {
            mir::copy_clone::build_body(self, instance)?
        } else if self
            .store
            .synthetic_definitions
            .borrow()
            .get(&instance.def_id())
            .is_some_and(|d| {
                matches!(
                    d.kind,
                    crate::sema::models::SyntheticDefinitionKind::FunctionPointerCall { .. }
                )
            })
        {
            mir::function_pointer_call::build_body(self, instance)?
        } else if self.is_primitive_operator(instance.def_id()) {
            mir::primitive_operators::build_body(self, instance)?
        } else if self.is_tuple_conformance(instance.def_id()) {
            mir::tuple_conformances::build_body(self, instance)?
        } else {
            self.get_mir_body(instance.def_id()).clone()
        };
        // Synthetic value operations follow the same GC lowering as source
        // bodies; source/native cleanup elaboration no longer exists here.
        mir::gc_lowering::lower_for_gc(&mut body);
        if self.is_instance_generated(instance.def_id()) {
            mir::optimize::validate::validate_generated_instance_body(self, instance, &body)?;
        }
        mir::optimize::run_instance_passes(self, &mut body, instance.args())?;
        let body = self.context.store.arenas.mir_bodies.alloc(body);
        self.context
            .store
            .instance_mir_bodies
            .borrow_mut()
            .insert(instance, body);

        if self.config.debug.dump_mir {
            let name = crate::codegen::mangle::mangle_instance(self, instance);
            eprintln!("\n=== Final instance MIR: {name} ===");
            eprintln!("{}", mir::pretty::PrettyPrintMir { body, gcx: self });
        }

        Ok(body)
    }

    /// Apply placement and safepoints to an isolated instance. The shared MIR
    /// used for inlining and concrete escape summaries remains unchanged.
    #[cfg(feature = "llvm")]
    pub(crate) fn get_gc_instance_mir_body(
        self,
        instance: Instance<'arena>,
    ) -> CompileResult<&'arena mir::Body<'arena>> {
        if let Some(body) = self
            .store
            .gc_instance_mir_bodies
            .borrow()
            .get(&instance)
            .copied()
        {
            return Ok(body);
        }
        let mut body = self.get_instance_mir_body(instance)?.clone();
        mir::optimize::escape_graph::apply_instance_placement(self, instance, &mut body)?;
        mir::optimize::gc_storage::insert_temporary_storage_lifetimes(
            self,
            &mut body,
            instance.args(),
        );
        mir::optimize::run_passes(
            self,
            &mut body,
            &mut [Box::new(mir::optimize::gc_safepoints::InsertSafepoints)],
        )?;
        mir::optimize::gc_safepoints::merge_consecutive_safepoints(&mut body);
        mir::optimize::validate::validate_body_structure(self, &body, "candidate GC placement")?;
        let body = self.store.arenas.mir_bodies.alloc(body);
        self.store
            .gc_instance_mir_bodies
            .borrow_mut()
            .insert(instance, body);
        Ok(body)
    }

    #[cfg(feature = "llvm")]
    pub(crate) fn is_finalized_gc_instance_mir(
        self,
        instance: Instance<'arena>,
        body: &mir::Body<'arena>,
    ) -> bool {
        self.store
            .gc_instance_mir_bodies
            .borrow()
            .get(&instance)
            .is_some_and(|cached| std::ptr::eq(*cached, body))
    }

    /// Whether `body` is the finalized MIR cached for exactly `instance`.
    /// Codegen uses this guard to make falling back to shared generic MIR a
    /// hard compiler error rather than silently emitting imprecise placement.
    pub fn is_finalized_instance_mir(
        self,
        instance: Instance<'arena>,
        body: &Body<'arena>,
    ) -> bool {
        self.context
            .store
            .instance_mir_bodies
            .borrow()
            .get(&instance)
            .is_some_and(|cached| std::ptr::eq(*cached, body))
    }

    pub fn resolution_output(self, pkg: PackageIndex) -> &'arena ResolutionOutput<'arena> {
        let outputs = self.context.store.resolution_outputs.borrow();
        *outputs.get(&pkg).expect("resolution output")
    }

    pub fn try_resolution_output(
        self,
        pkg: PackageIndex,
    ) -> Option<&'arena ResolutionOutput<'arena>> {
        let outputs = self.context.store.resolution_outputs.borrow();
        outputs.get(&pkg).copied()
    }

    pub fn definition_ident(self, id: DefinitionID) -> crate::span::Identifier {
        if let Some(def) = self.context.store.synthetic_definitions.borrow().get(&id) {
            return crate::span::Identifier {
                symbol: def.name,
                span: def.span,
            };
        }

        let output = self.resolution_output(id.package());
        *output
            .definition_to_ident
            .get(&id)
            .expect("identifier for definition")
    }

    pub fn try_definition_ident(self, id: DefinitionID) -> Option<crate::span::Identifier> {
        if let Some(def) = self.context.store.synthetic_definitions.borrow().get(&id) {
            return Some(crate::span::Identifier {
                symbol: def.name,
                span: def.span,
            });
        }

        let output = self.try_resolution_output(id.package())?;
        output.definition_to_ident.get(&id).copied()
    }

    pub fn definition_symbol_or_fallback(self, id: DefinitionID) -> Symbol {
        self.try_definition_ident(id)
            .map(|ident| ident.symbol)
            .unwrap_or_else(|| {
                self.intern_symbol(&format!(
                    "missing_p{}_d{}",
                    id.package().raw(),
                    id.index().raw()
                ))
            })
    }

    pub fn definition_kind(self, id: DefinitionID) -> DefinitionKind {
        self.try_definition_kind(id).expect("definition kind")
    }

    pub fn try_definition_kind(self, id: DefinitionID) -> Option<DefinitionKind> {
        if let Some(definition) = self.context.store.synthetic_definitions.borrow().get(&id) {
            return Some(match definition.kind {
                crate::sema::models::SyntheticDefinitionKind::ClassPayload { .. } => {
                    DefinitionKind::Struct
                }
                crate::sema::models::SyntheticDefinitionKind::InitializerEnvironment { .. } => {
                    DefinitionKind::Impl
                }
                _ => DefinitionKind::AssociatedFunction,
            });
        }
        self.try_resolution_output(id.package())?
            .definition_to_kind
            .get(&id)
            .copied()
    }

    fn is_current_package_std(self) -> bool {
        self.config.is_std_provider
    }

    pub fn is_std_package(self, pkg: PackageIndex) -> bool {
        if pkg == self.package_index() {
            return self.is_current_package_std();
        }

        self.context.store.std_provider_index.get() == Some(pkg)
    }

    pub fn std_package_index(self) -> Option<PackageIndex> {
        if self.is_current_package_std() {
            return Some(self.package_index());
        }

        if let Some(provider) = self.context.store.std_provider_index.get() {
            return Some(provider);
        }

        if matches!(self.config.std_mode, StdMode::BootstrapStd) {
            return None;
        }

        None
    }

    /// Returns the stored language item entry for the active std provider.
    pub fn std_item_entry(self, item: StdItem) -> Option<StdItemEntry> {
        let std_pkg = self.std_package_index()?;
        let std_items = self.context.store.std_items.borrow();
        let (cached_pkg, registry) = std_items.as_ref()?;
        if *cached_pkg != std_pkg {
            return None;
        }
        registry.get(item)
    }

    /// Returns the DefinitionID for a well-known language item, if available.
    pub fn std_item_def(self, item: StdItem) -> Option<DefinitionID> {
        self.std_item_entry(item).map(|entry| entry.def_id)
    }

    pub fn visible_traits(self, def_id: DefinitionID) -> Rc<FxHashSet<DefinitionID>> {
        if let Some(cached) = self.with_type_database(def_id.package(), |db| {
            db.visible_traits.get(&def_id).cloned()
        }) {
            return cached;
        }

        use crate::sema::resolve::models::{DefinitionKind, Resolution, ScopeEntryKind};

        let mut visible = FxHashSet::default();
        let pkg = def_id.package();
        let resolution_output = self.resolution_output(pkg);

        let mut collect_entry =
            |entry: crate::sema::resolve::models::ScopeEntry<'arena>| match &entry.kind {
                ScopeEntryKind::Resolution(Resolution::Definition(id, kind)) => {
                    if *kind == DefinitionKind::Interface {
                        visible.insert(*id);
                    }
                }
                ScopeEntryKind::Usage { used_entry, .. } => {
                    if let ScopeEntryKind::Resolution(Resolution::Definition(id, kind)) =
                        &used_entry.kind
                        && *kind == DefinitionKind::Interface
                    {
                        visible.insert(*id);
                    }
                }
                _ => {}
            };

        let mut collect_scope = |scope: crate::sema::resolve::models::Scope<'arena>| {
            let table = scope.table.borrow();
            for name_entry in table.values() {
                if let Some(type_entry) = name_entry.ty {
                    collect_entry(type_entry);
                }
                for value_entry in &name_entry.values {
                    collect_entry(*value_entry);
                }
            }
        };

        let mut collect_scope_tree = |root: crate::sema::resolve::models::Scope<'arena>| {
            let mut queue = std::collections::VecDeque::new();
            let mut seen_scopes: FxHashSet<*const crate::sema::resolve::models::ScopeData<'arena>> =
                FxHashSet::default();
            queue.push_back(root);

            while let Some(scope) = queue.pop_front() {
                let scope_ptr = scope.0 as *const crate::sema::resolve::models::ScopeData<'arena>;
                if !seen_scopes.insert(scope_ptr) {
                    continue;
                }

                collect_scope(scope);

                for usage in scope.glob_imports.borrow().iter() {
                    if let Some(module_scope) = usage.module_scope.get() {
                        queue.push_back(module_scope);
                    }
                }

                for usage in scope.glob_exports.borrow().iter() {
                    if let Some(module_scope) = usage.module_scope.get() {
                        queue.push_back(module_scope);
                    }
                }
            }
        };

        // Some nested definitions (especially associated declarations) are not
        // mapped directly. Walk parents until we find the nearest mapped scope.
        let mut scope_owner = Some(def_id);
        let mut current_scope = None;
        while let Some(owner) = scope_owner {
            if let Some(scope) = resolution_output
                .definition_scope_mapping
                .get(&owner)
                .cloned()
            {
                current_scope = Some(scope);
                break;
            }

            scope_owner = resolution_output.definition_to_parent.get(&owner).cloned();
        }

        if current_scope.is_none() {
            current_scope = Some(resolution_output.root_scope);
        }

        while let Some(scope) = current_scope {
            collect_scope_tree(scope);
            current_scope = scope.parent;
        }

        let file_id = self.definition_ident(def_id).span.file;
        if let Some(file_scope) = resolution_output.file_scope_mapping.get(&file_id).cloned() {
            collect_scope_tree(file_scope);
        }

        // The std prelude is implicitly in scope for user packages.
        // Pull interface exports from `std.prelude` so prelude traits are treated as visible.
        if let Some(std_pkg) = self.std_package_index()
            && let Some(std_output) = self.try_resolution_output(std_pkg)
        {
            let prelude_scope = {
                let prelude_symbol = self.intern_symbol("prelude");
                let table = std_output.root_scope.table.borrow();
                table
                    .get(&prelude_symbol)
                    .and_then(|entry| entry.ty)
                    .and_then(|scope_entry| match scope_entry.resolution() {
                        Resolution::Definition(id, DefinitionKind::Module) => {
                            std_output.definition_scope_mapping.get(&id).cloned()
                        }
                        _ => None,
                    })
            };

            if let Some(prelude_scope) = prelude_scope {
                collect_scope_tree(prelude_scope);
            }
        }

        let rc_visible = Rc::new(visible);
        self.with_type_database(def_id.package(), |db| {
            db.visible_traits.insert(def_id, rc_visible.clone());
        });

        rc_visible
    }

    /// Static bounds of the erased container determine its capabilities. The
    /// hidden payload's dynamic type never upgrades a general existential.
    pub(crate) fn existential_requires_interface(self, ty: Ty<'arena>, item: StdItem) -> bool {
        let TyKind::BoxedExistential { interfaces } = ty.kind() else {
            return false;
        };
        let Some(required) = self.std_item_def(item) else {
            return false;
        };
        interfaces
            .iter()
            .any(|interface| self.interface_transitively_requires(interface.id, required))
    }

    /// Returns true if `interface_id` is `target_id` or transitively extends it.
    fn interface_transitively_requires(
        self,
        interface_id: hir::DefinitionID,
        target_id: hir::DefinitionID,
    ) -> bool {
        let mut visited = FxHashSet::default();
        self.interface_transitively_requires_inner(interface_id, target_id, &mut visited)
    }

    fn interface_transitively_requires_inner(
        self,
        interface_id: hir::DefinitionID,
        target_id: hir::DefinitionID,
        visited: &mut FxHashSet<hir::DefinitionID>,
    ) -> bool {
        if interface_id == target_id {
            return true;
        }
        if !visited.insert(interface_id) {
            return false;
        }
        let Some(def) = self.get_interface_definition(interface_id) else {
            return false;
        };
        def.superfaces.iter().any(|super_iface| {
            self.interface_transitively_requires_inner(super_iface.value.id, target_id, visited)
        })
    }

    pub fn definition_visibility(self, id: DefinitionID) -> Visibility {
        let inherited = self
            .store
            .synthetic_definitions
            .borrow()
            .get(&id)
            .and_then(|value| match value.kind {
                crate::sema::models::SyntheticDefinitionKind::InheritedClassInitializer {
                    initializer,
                    ..
                } => Some(initializer),
                _ => None,
            });
        if let Some(initializer) = inherited {
            return self.definition_visibility(initializer);
        }
        let output = self.resolution_output(id.package());
        output
            .definition_to_visibility
            .get(&id)
            .cloned()
            .unwrap_or(Visibility::Public)
    }

    pub fn definition_parent(self, id: DefinitionID) -> Option<DefinitionID> {
        let synthetic = self
            .context
            .store
            .synthetic_definitions
            .borrow()
            .get(&id)
            .map(|definition| definition.kind);
        match synthetic {
            Some(crate::sema::models::SyntheticDefinitionKind::ErasedAsyncSelf {
                context, ..
            }) => return Some(context),
            Some(crate::sema::models::SyntheticDefinitionKind::ErasedAsyncSelfDefault {
                adapter,
                ..
            }) => return self.definition_parent(adapter),
            Some(
                crate::sema::models::SyntheticDefinitionKind::ErasedTakeAs { context }
                | crate::sema::models::SyntheticDefinitionKind::ErasedAsRef { context, .. }
                | crate::sema::models::SyntheticDefinitionKind::ErasedPayloadReference {
                    context,
                    ..
                },
            ) => return Some(context),
            Some(crate::sema::models::SyntheticDefinitionKind::ErasedDefault { .. }) => {
                return self.generics_of(id).parent;
            }
            Some(
                crate::sema::models::SyntheticDefinitionKind::AdoptedClassDefault { .. }
                | crate::sema::models::SyntheticDefinitionKind::DelegatedMethod { .. },
            ) => {
                return self.generics_of(id).parent;
            }
            Some(crate::sema::models::SyntheticDefinitionKind::AdoptedClassDefaultArgument {
                method,
                ..
            }) => return self.definition_parent(method),
            Some(crate::sema::models::SyntheticDefinitionKind::ClassDefaultBody { source }) => {
                return Some(source);
            }
            Some(
                crate::sema::models::SyntheticDefinitionKind::ClassEncoder { class }
                | crate::sema::models::SyntheticDefinitionKind::ClassDecoder { class, .. }
                | crate::sema::models::SyntheticDefinitionKind::ClassDecodingInitializer { class },
            ) => {
                return Some(class);
            }
            Some(crate::sema::models::SyntheticDefinitionKind::ClassPayload { class }) => {
                return Some(class);
            }
            Some(crate::sema::models::SyntheticDefinitionKind::InitializerEnvironment {
                class,
                ..
            }) => return Some(class),
            Some(crate::sema::models::SyntheticDefinitionKind::InheritedClassInitializer {
                class,
                ..
            }) => return Some(class),
            Some(crate::sema::models::SyntheticDefinitionKind::InheritedInitializerDefault {
                initializer,
                ..
            }) => return Some(initializer),
            Some(crate::sema::models::SyntheticDefinitionKind::ClassPayloadInitializer {
                initializer,
                ..
            }) => return self.definition_parent(initializer),
            Some(crate::sema::models::SyntheticDefinitionKind::ClassInitializerDispatch {
                initializer,
            }) => return self.definition_parent(initializer),
            Some(crate::sema::models::SyntheticDefinitionKind::ClassConvenienceInitializer {
                initializer,
            }) => return self.definition_parent(initializer),
            Some(
                crate::sema::models::SyntheticDefinitionKind::ClassConstructionDescriptor { class }
                | crate::sema::models::SyntheticDefinitionKind::ClassObjectDescriptor { class },
            ) => return Some(class),
            _ => {}
        }
        let output = self.resolution_output(id.package());
        output.definition_to_parent.get(&id).cloned()
    }

    pub fn is_visibility_allowed(self, visibility: Visibility, from: DefinitionID) -> bool {
        match visibility {
            Visibility::Public => true,
            Visibility::Internal(owner) => from.package() == owner.package(),
            Visibility::Private(owner) => {
                self.is_within_definition(from, owner)
                    || self.is_within_owned_type_extension(from, owner)
            }
        }
    }

    /// Source-level nominal ownership excludes implementation details such as
    /// the synthetic payload struct of a class. Imported scopes retain these IDs.
    pub fn nested_type_owner(self, id: DefinitionID) -> Option<DefinitionID> {
        let output = self.try_resolution_output(id.package())?;
        if !matches!(
            output.definition_to_kind.get(&id),
            Some(DefinitionKind::Struct | DefinitionKind::Enum | DefinitionKind::Interface)
        ) {
            return None;
        }
        let owner = *output.definition_to_parent.get(&id)?;
        matches!(
            output.definition_to_kind.get(&owner),
            Some(DefinitionKind::Struct | DefinitionKind::Enum)
        )
        .then_some(owner)
    }

    pub fn is_definition_visible(self, target: DefinitionID, from: DefinitionID) -> bool {
        self.is_visibility_allowed(self.definition_visibility(target), from)
            && self
                .nested_type_owner(target)
                .is_none_or(|owner| self.is_definition_visible(owner, from))
    }

    fn is_within_definition(self, mut current: DefinitionID, owner: DefinitionID) -> bool {
        if current == owner {
            return true;
        }
        while let Some(parent) = self.definition_parent(current) {
            if parent == owner {
                return true;
            }
            current = parent;
        }
        false
    }

    /// A type's separately declared methods need the same private-field access
    /// as methods nested in its declaration. Interface ownership alone grants
    /// no access to another package's representation. Unrelated types and
    /// non-type private scopes keep their existing visibility boundary.
    fn is_within_owned_type_extension(self, from: DefinitionID, owner: DefinitionID) -> bool {
        if from.package() != owner.package()
            || !matches!(
                self.try_definition_kind(owner),
                Some(DefinitionKind::Struct | DefinitionKind::Enum)
            )
        {
            return false;
        }
        let mut current = Some(from);
        while let Some(definition) = current {
            if self.get_impl_type_head(definition) == Some(TypeHead::Nominal(owner)) {
                return true;
            }
            if self.get_impl_type_head(definition) == Some(TypeHead::Reference)
                && let Some(mut target) = self.get_impl_target_ty(definition)
            {
                while let TyKind::Reference(inner) = target.kind() {
                    target = inner;
                }
                target = crate::sema::tycheck::utils::normalize_aliases(self, target);
                if matches!(target.kind(), TyKind::Adt(definition, _) if definition.id == owner) {
                    return true;
                }
            }
            current = self.definition_parent(definition);
        }
        false
    }

    pub fn cache_module_artifact(self, artifact: ModuleArtifact) {
        self.context
            .store
            .module_artifacts
            .borrow_mut()
            .insert(self.package_index(), artifact);
    }

    pub fn get_module_artifact(self, pkg: PackageIndex) -> Option<ModuleArtifact> {
        self.context
            .store
            .module_artifacts
            .borrow()
            .get(&pkg)
            .cloned()
    }

    /// Return package artifacts in stable package-index order.
    ///
    /// Deterministic ordering matters when a later stage merges modules for
    /// whole-program optimization or reports the participating inputs.
    pub fn module_artifacts(self) -> Vec<(PackageIndex, ModuleArtifact)> {
        let mut artifacts: Vec<_> = self
            .context
            .store
            .module_artifacts
            .borrow()
            .iter()
            .map(|(package, artifact)| (*package, artifact.clone()))
            .collect();
        artifacts.sort_by_key(|(package, _)| package.raw());
        artifacts
    }

    pub fn cache_specializations(self, pkg: PackageIndex, instances: FxHashSet<Instance<'arena>>) {
        self.context
            .store
            .specialization_instances
            .borrow_mut()
            .insert(pkg, instances);
    }

    pub fn cache_emitted_instances(
        self,
        pkg: PackageIndex,
        instances: FxHashSet<Instance<'arena>>,
    ) {
        self.context
            .store
            .emitted_instances
            .borrow_mut()
            .insert(pkg, instances);
    }

    pub fn emitted_instances_of(self, pkg: PackageIndex) -> Vec<Instance<'arena>> {
        let cache = self.context.store.emitted_instances.borrow();
        match cache.get(&pkg) {
            Some(instances) => instances.iter().cloned().collect(),
            None => Vec::new(),
        }
    }

    pub fn specializations_of(self, pkg: PackageIndex) -> Vec<Instance<'arena>> {
        let cache = self.context.store.specialization_instances.borrow();
        match cache.get(&pkg) {
            Some(instances) => instances.iter().cloned().collect(),
            None => Vec::new(),
        }
    }

    /// Mark an instance as compiled (to avoid duplicate compilation).
    pub fn mark_instance_compiled(self, instance: Instance<'arena>) {
        self.context
            .store
            .compiled_instances
            .borrow_mut()
            .insert(instance);
    }

    /// Check if an instance has already been compiled.
    pub fn is_instance_compiled(self, instance: Instance<'arena>) -> bool {
        self.context
            .store
            .compiled_instances
            .borrow()
            .contains(&instance)
    }

    pub fn all_object_files(self) -> Vec<PathBuf> {
        let mut inputs: Vec<PathBuf> = self
            .context
            .store
            .module_artifacts
            .borrow()
            .values()
            .filter(|artifact| {
                matches!(
                    artifact.kind,
                    crate::compile::config::ModuleArtifactKind::Object
                )
            })
            .flat_map(|artifact| artifact.link_inputs().cloned())
            .collect();
        inputs.extend(self.context.store.all_link_inputs());
        inputs
    }

    pub fn output_root(self) -> &'arena PathBuf {
        &self.context.store.output_root
    }

    pub fn generics_of(self, id: DefinitionID) -> &'arena Generics {
        if let Some(def) = self.context.store.synthetic_definitions.borrow().get(&id) {
            return def.generics;
        }

        let mut database = self.context.store.type_databases.borrow_mut();
        let database = database.entry(id.package()).or_default();

        if let Some(x) = database.def_to_generics.get(&id) {
            x
        } else if let Some(empty) = database.empty_generics {
            empty
        } else {
            let generics = self.context.store.arenas.generics.alloc(Generics {
                parameters: vec![],
                has_self: false,
                parent: None,
                parent_count: 0,
            });
            database.empty_generics = Some(generics);
            generics
        }
    }

    pub fn empty_generics_for_package(self, package: PackageIndex) -> &'arena Generics {
        let mut database = self.context.store.type_databases.borrow_mut();
        let database = database.entry(package).or_default();

        if let Some(empty) = database.empty_generics {
            empty
        } else {
            let generics = self.context.store.arenas.generics.alloc(Generics {
                parameters: vec![],
                has_self: false,
                parent: None,
                parent_count: 0,
            });
            database.empty_generics = Some(generics);
            generics
        }
    }

    pub fn attributes_of(self, id: DefinitionID) -> &'arena hir::AttributeList {
        let mut database = self.context.store.type_databases.borrow_mut();
        let database = database.entry(id.package()).or_default();

        if let Some(attrs) = database.def_to_attributes.get(&id) {
            *attrs
        } else if let Some(empty) = database.empty_attributes {
            empty
        } else {
            let empty = self.context.store.arenas.attributes.alloc(Vec::new());
            database.empty_attributes = Some(empty);
            empty
        }
    }

    pub fn definition_is_unsafe(self, id: DefinitionID) -> bool {
        self.with_type_database(id.package(), |db| db.def_to_unsafe.contains(&id))
    }
}

pub struct CompilerContext<'arena> {
    pub dcx: Rc<DiagCtx>,
    pub store: CompilerStore<'arena>,
    pub types: CommonTypes<'arena>,
}

impl<'arena> CompilerContext<'arena> {
    pub fn new(dcx: Rc<DiagCtx>, store: CompilerStore<'arena>) -> CompilerContext<'arena> {
        let self_symbol = dcx.symbols.intern("Self");
        let types = CommonTypes::new(&store.interners, self_symbol);
        CompilerContext { dcx, store, types }
    }

    pub fn dcx(&self) -> &DiagCtx {
        &self.dcx
    }
}

pub struct CompilerStore<'arena> {
    pub arenas: &'arena CompilerArenas<'arena>,
    pub interners: CompilerInterners<'arena>,
    pub(crate) lowering: crate::sema::tycheck::lower::LoweringRequest,
    pub(crate) allocation_report: RefCell<Option<super::allocation_report::AllocationReport>>,
    pub(crate) embedded_inputs: RefCell<FxHashMap<PackageIndex, super::assets::AssetInputs>>,
    pub resolution_outputs: RefCell<FxHashMap<PackageIndex, &'arena ResolutionOutput<'arena>>>,
    pub package_mapping: RefCell<FxHashMap<EcoString, PackageIndex>>,
    /// Content identities of packages hydrated by the body-analysis API.
    pub(super) frozen_dependency_keys: RefCell<FxHashMap<PackageIndex, blake3::Hash>>,
    pub package_idents: RefCell<FxHashMap<PackageIndex, EcoString>>,
    /// How messages name a package, by identifier, when the build holds
    /// several copies of it: its name, and its name and version.
    pub package_labels: RefCell<FxHashMap<EcoString, (EcoString, EcoString)>>,
    pub type_databases: RefCell<FxHashMap<PackageIndex, TypeDatabase<'arena>>>,
    /// Canonical MIR after local passes and before interprocedural transforms.
    pub inline_mir_packages: RefCell<FxHashMap<PackageIndex, &'arena mir::MirPackage<'arena>>>,
    /// Shared globally optimized MIR before instance-local placement and
    /// safepoint insertion. Specialization traverses this representation;
    /// codegen consumes `instance_mir_bodies` instead.
    pub mir_packages: RefCell<FxHashMap<PackageIndex, &'arena mir::MirPackage<'arena>>>,

    /// Target/profile-local MIR after concrete-instance placement and
    /// safepoint insertion. These bodies are deliberately never serialized.
    pub instance_mir_bodies: RefCell<FxHashMap<Instance<'arena>, &'arena Body<'arena>>>,
    /// Candidate GC placement remains isolated until the G26 cutover.
    pub gc_instance_mir_bodies: RefCell<FxHashMap<Instance<'arena>, &'arena Body<'arena>>>,
    /// Session-local escape summaries for concrete monomorphized instances.
    /// They are recomputed from shared MIR rather than serialized.
    pub instance_escape_summaries:
        RefCell<FxHashMap<Instance<'arena>, crate::mir::InstanceEscapeSummary>>,
    pub queued_mir_bodies: RefCell<FxHashMap<DefinitionID, Body<'arena>>>,
    /// Source headers needed while aliases are lowered, before full canonical
    /// constraints exist. Imported packages already carry collected constraints.
    pub source_generic_bounds: RefCell<FxHashMap<(DefinitionID, DefinitionID), hir::GenericBounds>>,
    pub llvm_modules: RefCell<FxHashMap<PackageIndex, String>>,
    pub module_artifacts: RefCell<FxHashMap<PackageIndex, ModuleArtifact>>,
    pub link_inputs: RefCell<Vec<PathBuf>>,
    /// Optional Clang-compatible linker driver selected by the CLI.
    pub linker: RefCell<Option<PathBuf>>,
    /// Optional sysroot passed to the linker driver.
    pub linker_sysroot: RefCell<Option<PathBuf>>,
    pub output_root: PathBuf,
    pub specialization_instances: RefCell<FxHashMap<PackageIndex, FxHashSet<Instance<'arena>>>>,
    /// Per-package set of instances emitted into that package module artifact.
    pub emitted_instances: RefCell<FxHashMap<PackageIndex, FxHashSet<Instance<'arena>>>>,
    /// Concrete class publications and virtual specializations observed in each
    /// package. Imported facts let the final module close generic dispatch.
    pub class_dispatch_types: RefCell<FxHashMap<PackageIndex, FxHashSet<Ty<'arena>>>>,
    pub class_super_calls: RefCell<FxHashMap<PackageIndex, FxHashSet<crate::span::Span>>>,
    /// HIR nodes that are `${...}` values of an interpolated string, per package.
    pub interpolation_arguments: RefCell<FxHashMap<PackageIndex, FxHashSet<hir::NodeID>>>,
    pub trailing_closure_arguments: RefCell<FxHashMap<PackageIndex, FxHashSet<hir::NodeID>>>,
    /// Resolver facts for the advisory lints, per package; only packages
    /// compiled with `Config::lint_warnings` record any.
    pub lint_facts: RefCell<FxHashMap<PackageIndex, crate::sema::resolve::models::LintFacts>>,
    /// Interfaces whose methods a member lookup found only because the
    /// interface was visible in the caller's scope (an imported interface
    /// makes its methods callable). An over-approximation: a candidate may
    /// be found and then not chosen.
    pub trait_visibility_uses: RefCell<FxHashSet<DefinitionID>>,
    /// `DiagCtx::warning_count` when each package started compiling, so the
    /// package's own warnings can be stored with its metadata.
    pub warning_marks: RefCell<FxHashMap<PackageIndex, usize>>,
    pub class_dispatch_calls: RefCell<FxHashMap<PackageIndex, FxHashSet<Instance<'arena>>>>,
    /// Stored concrete types and generic openings observed in package code.
    /// Imported facts close concrete dispatch in the eventual executable.
    pub erased_opening_types: RefCell<FxHashMap<PackageIndex, FxHashSet<Ty<'arena>>>>,
    pub erased_opening_calls: RefCell<FxHashMap<PackageIndex, FxHashSet<Instance<'arena>>>>,
    /// Global set of instances that have been compiled (to avoid duplicate work)
    pub compiled_instances: RefCell<FxHashSet<Instance<'arena>>>,
    /// Target-specific layout information (shared between MIR and codegen).
    #[cfg(feature = "llvm")]
    pub target_layout: TargetLayout,
    /// Target inputs needed by the frontend and semantic MIR passes.
    pub target_facts: super::target_facts::TargetFacts,
    /// The std provider package index selected by the driver.
    pub std_provider_index: std::cell::Cell<Option<PackageIndex>>,
    /// Cached standard library language items collected from std.
    pub std_items: RefCell<Option<(PackageIndex, StdItemRegistry)>>,

    // Synthetic definitions (for method synthesis linkage)
    pub synthetic_definitions:
        RefCell<FxHashMap<DefinitionID, crate::sema::models::SyntheticDefinition<'arena>>>,
    pub next_synthetic_id: std::cell::Cell<u32>,

    // Default value expressions (mapped by provider ID)
    pub default_value_exprs:
        RefCell<FxHashMap<DefinitionID, (&'arena hir::Expression, Option<[hir::NodeID; 3]>)>>,

    /// Synchronous generator functions mapped to their yielded element type.
    pub sync_generators: RefCell<FxHashMap<DefinitionID, Ty<'arena>>>,
    /// Asynchronous generator functions mapped to their yielded element type.
    pub async_generators: RefCell<FxHashMap<DefinitionID, Ty<'arena>>>,

    // Source constant expressions and their session-local lazy evaluation state.
    constant_header_names: RefCell<FxHashMap<Symbol, Vec<(DefinitionID, DefinitionID)>>>,
    pub(crate) pending_conformances: RefCell<
        FxHashMap<
            DefinitionID,
            (
                TypeHead,
                crate::sema::tycheck::ConformanceHeader,
                hir::Generics,
            ),
        >,
    >,
    pub(crate) pending_class_bases: RefCell<FxHashMap<DefinitionID, hir::Conformances>>,
    pub(crate) decoder_headers:
        RefCell<FxHashMap<DefinitionID, Vec<crate::sema::tycheck::InitializerHeader>>>,
    pub(crate) header_fields: RefCell<crate::sema::tycheck::HeaderFields<'arena>>,
    pub(crate) collecting_constant_headers: std::cell::Cell<bool>,
    pub(crate) constant_member_uses: RefCell<FxHashMap<hir::NodeID, ConstantMemberUse<'arena>>>,
    pub(crate) constant_extension_targets: RefCell<FxHashMap<DefinitionID, &'arena hir::Type>>,
    const_definitions: RefCell<FxHashMap<DefinitionID, &'arena hir::Constant>>,
    const_fn_definitions:
        RefCell<FxHashMap<DefinitionID, (&'arena hir::Function, hir::FunctionContext)>>,
    for_loop_iter_calls: RefCell<FxHashMap<hir::NodeID, bool>>,
    const_eval_states: RefCell<FxHashMap<DefinitionID, ConstEvaluationState>>,
    const_eval_stack: RefCell<Vec<DefinitionID>>,
    lazy_callable_names: RefCell<Option<FxHashSet<Symbol>>>,
}

impl<'arena> CompilerStore<'arena> {
    #[cfg(feature = "llvm")]
    pub fn new(
        arenas: &'arena CompilerArenas<'arena>,
        output_root: PathBuf,
        dcx: &DiagCtx,
        target_override: Option<String>,
        profile: BuildProfile,
    ) -> CompileResult<CompilerStore<'arena>> {
        let target_layout = TargetLayout::new(dcx, target_override.as_deref(), profile)?;
        Ok(Self::with_target(
            arenas,
            output_root,
            target_layout.facts().clone(),
            target_layout,
        ))
    }

    /// Create an analysis-only store from a target descriptor produced by Taro.
    #[cfg(not(feature = "llvm"))]
    pub fn new_for_analysis(
        arenas: &'arena CompilerArenas<'arena>,
        output_root: PathBuf,
        target_facts: super::target_facts::TargetFacts,
    ) -> Self {
        Self::with_target(arenas, output_root, target_facts)
    }

    fn with_target(
        arenas: &'arena CompilerArenas<'arena>,
        output_root: PathBuf,
        target_facts: super::target_facts::TargetFacts,
        #[cfg(feature = "llvm")] target_layout: TargetLayout,
    ) -> Self {
        CompilerStore {
            arenas,
            interners: CompilerInterners::new(arenas),
            lowering: Default::default(),
            package_mapping: Default::default(),
            frozen_dependency_keys: Default::default(),
            package_idents: Default::default(),
            package_labels: Default::default(),
            allocation_report: Default::default(),
            embedded_inputs: Default::default(),
            resolution_outputs: Default::default(),
            type_databases: Default::default(),
            inline_mir_packages: Default::default(),
            mir_packages: Default::default(),
            instance_mir_bodies: Default::default(),
            gc_instance_mir_bodies: Default::default(),
            instance_escape_summaries: Default::default(),

            queued_mir_bodies: Default::default(),
            source_generic_bounds: Default::default(),
            llvm_modules: Default::default(),
            module_artifacts: Default::default(),
            link_inputs: Default::default(),
            linker: Default::default(),
            linker_sysroot: Default::default(),
            output_root,
            specialization_instances: Default::default(),
            emitted_instances: Default::default(),
            class_dispatch_types: Default::default(),
            class_dispatch_calls: Default::default(),
            erased_opening_types: Default::default(),
            erased_opening_calls: Default::default(),
            class_super_calls: Default::default(),
            interpolation_arguments: Default::default(),
            trailing_closure_arguments: Default::default(),
            lint_facts: Default::default(),
            trait_visibility_uses: Default::default(),
            warning_marks: Default::default(),
            compiled_instances: Default::default(),
            target_facts,
            #[cfg(feature = "llvm")]
            target_layout,
            std_provider_index: std::cell::Cell::new(None),
            std_items: Default::default(),
            synthetic_definitions: Default::default(),
            next_synthetic_id: std::cell::Cell::new(0),
            default_value_exprs: Default::default(),
            sync_generators: Default::default(),
            async_generators: Default::default(),
            constant_header_names: Default::default(),
            pending_conformances: Default::default(),
            collecting_constant_headers: Default::default(),
            header_fields: Default::default(),
            decoder_headers: Default::default(),
            pending_class_bases: Default::default(),
            constant_member_uses: Default::default(),
            constant_extension_targets: Default::default(),
            const_definitions: Default::default(),
            const_fn_definitions: Default::default(),
            for_loop_iter_calls: Default::default(),
            const_eval_states: Default::default(),
            const_eval_stack: Default::default(),
            lazy_callable_names: Default::default(),
        }
    }

    pub fn add_link_input(&self, path: PathBuf) {
        self.link_inputs.borrow_mut().push(path);
    }

    pub fn all_link_inputs(&self) -> Vec<PathBuf> {
        self.link_inputs.borrow().clone()
    }

    pub fn configure_linker(&self, linker: Option<PathBuf>, sysroot: Option<PathBuf>) {
        *self.linker.borrow_mut() = linker;
        *self.linker_sysroot.borrow_mut() = sysroot;
    }
}

impl<'arena> CompilerStore<'arena> {
    pub fn alloc_mir_package(
        &self,
        package: mir::MirPackage<'arena>,
    ) -> &'arena mir::MirPackage<'arena> {
        self.arenas.mir_packages.alloc(package)
    }
}
pub struct CompilerInterners<'arena> {
    arenas: &'arena CompilerArenas<'arena>,
    types: RefCell<FxHashMap<TyKind<'arena>, Ty<'arena>>>,
    type_lists: InternedSet<'arena, Vec<Ty<'arena>>>,
    generic_arguments: InternedSet<'arena, Vec<GenericArgument<'arena>>>,
}
impl<'arena> CompilerInterners<'arena> {
    pub fn new(arenas: &'arena CompilerArenas<'arena>) -> CompilerInterners<'arena> {
        CompilerInterners {
            arenas,
            types: Default::default(),
            type_lists: InternedSet::new(),
            generic_arguments: InternedSet::new(),
        }
    }

    /// Only the canonical kind enters the interner. A nested label view belongs
    /// to this use site even when another signature has the same structural type.
    fn canonical_kind(&self, kind: TyKind<'arena>) -> Option<TyKind<'arena>> {
        use TyKind::*;
        Some(match kind {
            Reference(ty) if ty.has_presentation() => Reference(ty.canonical()),
            Pointer(ty, m) if ty.has_presentation() => Pointer(ty.canonical(), m),
            Array { element, len } if element.has_presentation() || len.ty.has_presentation() => {
                Array {
                    element: element.canonical(),
                    len: Const {
                        ty: len.ty.canonical(),
                        ..len
                    },
                }
            }
            Tuple(items) if items.has_presentation() => Tuple(items.canonical()),
            Adt(def, args) if args.has_presentation() => Adt(def, args.canonical()),
            Alias { kind, def_id, args } if args.has_presentation() => Alias {
                kind,
                def_id,
                args: args.canonical(),
            },
            FnPointer {
                inputs,
                output,
                effects,
            } if inputs.has_presentation() || output.has_presentation() => FnPointer {
                inputs: inputs.canonical(),
                output: output.canonical(),
                effects,
            },
            Closure {
                closure_def_id,
                kind,
                captured_generics,
                inputs,
                output,
            } if inputs.has_presentation()
                || output.has_presentation()
                || captured_generics.has_presentation() =>
            {
                Closure {
                    closure_def_id,
                    kind,
                    captured_generics: captured_generics.canonical(),
                    inputs: inputs.canonical(),
                    output: output.canonical(),
                }
            }
            BoxedExistential { interfaces }
                if interfaces.iter().any(|iface| {
                    iface.arguments.has_presentation()
                        || iface.bindings.iter().any(|b| b.ty.has_presentation())
                }) =>
            {
                let interfaces =
                    self.arenas
                        .global
                        .alloc_slice_fill_iter(interfaces.iter().map(|iface| {
                            let bindings = self.arenas.global.alloc_slice_fill_iter(
                                iface.bindings.iter().map(|b| {
                                    crate::sema::models::AssociatedTypeBinding {
                                        ty: b.ty.canonical(),
                                        ..*b
                                    }
                                }),
                            );
                            InterfaceReference {
                                arguments: iface.arguments.canonical(),
                                bindings,
                                ..*iface
                            }
                        }));
                BoxedExistential { interfaces }
            }
            _ => return None,
        })
    }

    pub fn intern_ty(&self, k: TyKind<'arena>) -> Ty<'arena> {
        if let Some(canonical) = self.canonical_kind(k) {
            return self
                .intern_ty(canonical)
                .presented(k, &[], &self.arenas.types);
        }
        *self.types.borrow_mut().entry(k).or_insert_with(|| {
            Ty::from_data(self.arenas.types.alloc(TypeData {
                kind: k,
                canonical: None,
                labels: &[],
            }))
        })
    }

    pub fn intern_ty_list(&self, items: Vec<Ty<'arena>>) -> TyList<'arena> {
        if items.iter().any(|ty| ty.has_presentation()) {
            let canonical = self.intern_ty_list(items.iter().map(|ty| ty.canonical()).collect());
            return canonical.with_presentation(self.arenas.type_lists.alloc(items));
        }
        let ik = self
            .type_lists
            .intern(items, |k| {
                let k = self.arenas.type_lists.alloc(k);
                return InternedInSet(k);
            })
            .0;

        List::from_interned_vec(ik)
    }

    pub fn intern_generic_args(
        &self,
        items: Vec<GenericArgument<'arena>>,
    ) -> GenericArguments<'arena> {
        if items.iter().any(|arg| arg.has_presentation()) {
            let canonical =
                self.intern_generic_args(items.iter().map(|arg| arg.canonical()).collect());
            return canonical.with_presentation(self.arenas.generic_arguments.alloc(items));
        }
        let ik = self
            .generic_arguments
            .intern(items, |k| {
                let k = self.arenas.generic_arguments.alloc(k);
                return InternedInSet(k);
            })
            .0;
        List::from_interned_vec(ik)
    }

    pub fn intern_generic_args_slice(
        &self,
        items: &[GenericArgument<'arena>],
    ) -> GenericArguments<'arena> {
        if items.iter().any(|arg| arg.has_presentation()) {
            return self.intern_generic_args(items.to_vec());
        }
        let list = self
            .generic_arguments
            .intern_ref(items, || {
                let owned = items.to_vec();
                let stored = self.arenas.generic_arguments.alloc(owned);
                InternedInSet(stored)
            })
            .0;

        List::from_interned_vec(list)
    }
}

pub struct CompilerArenas<'arena> {
    pub configs: typed_arena::Arena<Config>,
    pub scopes: typed_arena::Arena<ScopeData<'arena>>,
    pub scope_entries: typed_arena::Arena<ScopeEntryData<'arena>>,
    pub usage_entries: typed_arena::Arena<UsageEntryData<'arena>>,
    pub resolution_outputs: typed_arena::Arena<ResolutionOutput<'arena>>,
    pub(crate) types: typed_arena::Arena<TypeData<'arena>>,
    pub type_lists: typed_arena::Arena<Vec<Ty<'arena>>>,
    pub function_signatures: typed_arena::Arena<LabeledFunctionSignature<'arena>>,
    pub(crate) attributes: typed_arena::Arena<hir::AttributeList>,
    pub(crate) hir_constants: typed_arena::Arena<hir::Constant>,
    pub(crate) const_functions: typed_arena::Arena<hir::Function>,
    pub(crate) expressions: typed_arena::Arena<hir::Expression>,
    pub(crate) hir_types: typed_arena::Arena<hir::Type>,
    pub struct_definitions: typed_arena::Arena<StructDefinition<'arena>>,
    pub enum_definitions: typed_arena::Arena<EnumDefinition<'arena>>,
    pub mir_bodies: typed_arena::Arena<Body<'arena>>,
    pub mir_packages: typed_arena::Arena<mir::MirPackage<'arena>>,
    pub generics: typed_arena::Arena<Generics>,
    pub generic_arguments: typed_arena::Arena<Vec<GenericArgument<'arena>>>,
    pub interface_definitions: typed_arena::Arena<InterfaceDefinition<'arena>>,
    pub interface_requirements: typed_arena::Arena<InterfaceRequirements<'arena>>,

    pub(crate) global: CompilerSlices,
}

/// Store slices of non-owning compiler values in a bump arena.
///
/// The arena skips element destructors. Values that own heap storage belong
/// in a typed arena so dropping a compiler session reclaims that storage too.
#[derive(Default)]
pub(crate) struct CompilerSlices(Bump);

impl CompilerSlices {
    pub(crate) fn alloc_slice_copy<T: Copy>(&self, values: &[T]) -> &mut [T] {
        self.0.alloc_slice_copy(values)
    }

    pub(crate) fn alloc_slice_fill_iter<T: Copy, I>(&self, values: I) -> &mut [T]
    where
        I: IntoIterator<Item = T>,
        I::IntoIter: ExactSizeIterator,
    {
        self.0.alloc_slice_fill_iter(values)
    }
}

impl<'arena> CompilerArenas<'arena> {
    pub fn new() -> CompilerArenas<'arena> {
        CompilerArenas {
            configs: Default::default(),
            scopes: Default::default(),
            scope_entries: Default::default(),
            usage_entries: Default::default(),
            resolution_outputs: Default::default(),
            types: Default::default(),
            type_lists: Default::default(),
            function_signatures: Default::default(),
            attributes: Default::default(),
            hir_constants: Default::default(),
            const_functions: Default::default(),
            expressions: Default::default(),
            hir_types: Default::default(),
            struct_definitions: Default::default(),
            enum_definitions: Default::default(),
            mir_bodies: Default::default(),
            mir_packages: Default::default(),
            generics: Default::default(),
            generic_arguments: Default::default(),
            interface_definitions: Default::default(),
            interface_requirements: Default::default(),
            global: Default::default(),
        }
    }
}

pub struct CommonTypes<'arena> {
    pub bool: Ty<'arena>,
    pub rune: Ty<'arena>,
    pub string: Ty<'arena>,
    pub void: Ty<'arena>,

    pub uint: Ty<'arena>,
    pub uint8: Ty<'arena>,
    pub uint16: Ty<'arena>,
    pub uint32: Ty<'arena>,
    pub uint64: Ty<'arena>,

    pub int: Ty<'arena>,
    pub int8: Ty<'arena>,
    pub int16: Ty<'arena>,
    pub int32: Ty<'arena>,
    pub int64: Ty<'arena>,

    pub float32: Ty<'arena>,
    pub float64: Ty<'arena>,

    pub self_type_parameter: Ty<'arena>,
    pub existential_self: Ty<'arena>,

    pub error: Ty<'arena>,
}

impl<'a> CommonTypes<'a> {
    pub fn new(interner: &CompilerInterners<'a>, self_symbol: Symbol) -> CommonTypes<'a> {
        let mk = |ty| interner.intern_ty(ty);

        CommonTypes {
            bool: mk(TyKind::Bool),
            rune: mk(TyKind::Rune),
            string: mk(TyKind::String),
            void: {
                let list = interner.intern_ty_list(vec![]);
                mk(TyKind::Tuple(list))
            },

            uint: mk(TyKind::UInt(UIntTy::USize)),
            uint8: mk(TyKind::UInt(UIntTy::U8)),
            uint16: mk(TyKind::UInt(UIntTy::U16)),
            uint32: mk(TyKind::UInt(UIntTy::U32)),
            uint64: mk(TyKind::UInt(UIntTy::U64)),

            int: mk(TyKind::Int(IntTy::ISize)),
            int8: mk(TyKind::Int(IntTy::I8)),
            int16: mk(TyKind::Int(IntTy::I16)),
            int32: mk(TyKind::Int(IntTy::I32)),
            int64: mk(TyKind::Int(IntTy::I64)),

            float32: mk(TyKind::Float(FloatTy::F32)),
            float64: mk(TyKind::Float(FloatTy::F64)),

            self_type_parameter: {
                let parameter = GenericParameter {
                    index: 0,
                    name: self_symbol,
                };

                let kind = TyKind::Parameter(parameter);
                mk(kind)
            },

            existential_self: mk(TyKind::ExistentialSelf(0)),
            error: mk(TyKind::Error),
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct TypeDatabase<'arena> {
    pub def_to_ty: FxHashMap<DefinitionID, Ty<'arena>>,
    pub def_to_const: FxHashMap<DefinitionID, Const<'arena>>,
    pub def_to_static_mutability: FxHashMap<DefinitionID, hir::Mutability>,
    pub def_to_fn_sig: FxHashMap<DefinitionID, &'arena LabeledFunctionSignature<'arena>>,
    pub def_to_async_body_output: FxHashMap<DefinitionID, Ty<'arena>>,
    /// Conditional receiver/result proof for adopting generic interface defaults.
    pub def_to_class_default_contract:
        FxHashMap<DefinitionID, crate::sema::models::ClassDefaultContract>,
    pub erased_async_self_arguments: FxHashMap<DefinitionID, GenericArguments<'arena>>,
    pub class_adoptions: Vec<crate::sema::models::ClassAdoption<'arena>>,

    pub def_to_struct_def: FxHashMap<DefinitionID, &'arena StructDefinition<'arena>>,
    pub def_to_enum_def: FxHashMap<DefinitionID, &'arena EnumDefinition<'arena>>,
    pub def_to_constraints: FxHashMap<DefinitionID, Vec<crate::span::Spanned<Constraint<'arena>>>>,
    pub def_to_canon_constraints:
        FxHashMap<DefinitionID, Vec<crate::span::Spanned<Constraint<'arena>>>>,
    pub impl_to_type_head: FxHashMap<DefinitionID, TypeHead>,
    pub impl_to_target_ty: FxHashMap<DefinitionID, Ty<'arena>>,
    pub type_head_to_impls: FxHashMap<TypeHead, Vec<DefinitionID>>,
    pub type_head_to_members: FxHashMap<TypeHead, TypeMemberIndex>,
    /// Native declaration capabilities, independent of ordinary method names.
    pub native_subscripts: FxHashMap<DefinitionID, NativeSubscriptEntry>,
    /// Static class view of each logical subscript, including inherited capabilities.
    pub class_subscripts: FxHashMap<DefinitionID, Vec<(DefinitionID, NativeSubscriptEntry)>>,
    pub type_head_to_properties:
        FxHashMap<TypeHead, FxHashMap<Symbol, ComputedPropertyEntry<'arena>>>,
    pub type_head_to_interface_properties:
        FxHashMap<TypeHead, FxHashMap<(DefinitionID, Symbol), Vec<ComputedPropertyEntry<'arena>>>>,
    pub def_to_generics: FxHashMap<DefinitionID, &'arena Generics>,
    /// Lowered default type for a generic type parameter (keyed by parameter DefinitionID).
    pub generic_type_defaults: FxHashMap<DefinitionID, Ty<'arena>>,
    /// Lowered expected type of a generic const parameter (keyed by parameter DefinitionID).
    pub generic_const_param_tys: FxHashMap<DefinitionID, Ty<'arena>>,
    /// Lowered default value of a generic const parameter (keyed by parameter DefinitionID).
    pub generic_const_defaults: FxHashMap<DefinitionID, Const<'arena>>,
    pub def_to_attributes: FxHashMap<DefinitionID, &'arena hir::AttributeList>,
    pub def_to_unsafe: FxHashSet<DefinitionID>,
    pub def_to_const_fn: FxHashSet<DefinitionID>,
    pub def_to_iface_def: FxHashMap<DefinitionID, &'arena InterfaceDefinition<'arena>>,
    pub interface_to_supers: FxHashMap<DefinitionID, FxHashSet<DefinitionID>>,
    pub conformance_records: FxHashMap<ConformanceRecordId, ConformanceRecord<'arena>>,
    pub conformance_by_interface_head:
        FxHashMap<(DefinitionID, TypeHead), Vec<ConformanceRecordId>>,
    pub conformance_by_interface: FxHashMap<DefinitionID, Vec<ConformanceRecordId>>,
    pub conformance_by_head: FxHashMap<TypeHead, Vec<ConformanceRecordId>>,
    pub conformance_by_extension: FxHashMap<DefinitionID, Vec<ConformanceRecordId>>,
    pub next_conformance_record_index: u32,
    pub interface_requirements: FxHashMap<DefinitionID, &'arena InterfaceRequirements<'arena>>,
    pub selection_cache: FxHashMap<CanonicalGoalKey<'arena>, SelectionResult<'arena>>,
    pub witness_cache: FxHashMap<CanonicalGoalKey<'arena>, ConformanceWitness<'arena>>,
    /// Revised alias table
    pub alias_table: crate::sema::models::PackageAliasTable,
    /// Resolved alias types (cached after lowering)
    pub resolved_aliases: FxHashMap<DefinitionID, Ty<'arena>>,
    /// Fully flattened interface-set alias templates. Their synthetic Self
    /// placeholder is replaced with the bounded type at each use site.
    pub resolved_interface_aliases: FxHashMap<DefinitionID, &'arena [InterfaceReference<'arena>]>,
    /// Closure capture information keyed by closure definition ID
    pub closure_captures: FxHashMap<DefinitionID, ClosureCaptures<'arena>>,
    pub empty_generics: Option<&'arena Generics>,
    pub empty_attributes: Option<&'arena hir::AttributeList>,
    /// Registered synthetic methods for THIR generation
    pub synthetic_methods: FxHashMap<
        (TypeHead, DefinitionID),
        crate::sema::tycheck::derive::SyntheticMethodInfo<'arena>,
    >,
    pub visible_traits: FxHashMap<DefinitionID, Rc<FxHashSet<DefinitionID>>>,
}

#[derive(Debug, Clone, Copy)]
pub struct NativeSubscriptEntry {
    pub getter_is_default: bool,
    pub setter_is_default: bool,
    pub is_override: bool,
    pub is_final: bool,
    pub getter: Option<DefinitionID>,
    pub setter: Option<DefinitionID>,
    pub address: Option<DefinitionID>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NativeSubscriptAccess {
    Get,
    Set,
    Address,
}

impl NativeSubscriptAccess {
    pub fn method_name(self) -> &'static str {
        match self {
            Self::Get => "__subscript_get",
            Self::Set => "__subscript_set",
            Self::Address => "__subscript_address",
        }
    }
    pub fn method(self, entry: NativeSubscriptEntry) -> Option<DefinitionID> {
        match self {
            Self::Get => entry.getter,
            Self::Set => entry.setter,
            Self::Address => entry.address,
        }
    }
}

impl<'ctx> GlobalContext<'ctx> {
    pub fn class_subscripts(self, class: Ty<'ctx>) -> Vec<(DefinitionID, NativeSubscriptEntry)> {
        let TyKind::Adt(definition, _) = class.kind() else {
            return vec![];
        };
        let mut entries = self.with_type_database(definition.id.package(), |db| {
            db.class_subscripts
                .get(&definition.id)
                .cloned()
                .unwrap_or_default()
        });
        // Extensions and conformance-owned defaults may be declared downstream
        // of the nominal class. Keep their families in the declaring package.
        let additions = self.collect_from_databases(|db| db.native_subscripts.iter().map(|(&id, &entry)| (id, entry)).collect()).into_iter().filter(|(id, _)| {
            self.definition_parent(*id).and_then(|parent| self.get_impl_target_ty(parent)).is_some_and(|target| matches!(target.kind(), TyKind::Adt(owner, _) if owner.id == definition.id))
        });
        let adoptions = self.collect_from_databases(|db| db.class_adoptions.iter().filter_map(|adoption| {
            let record = db.conformance_records.get(&adoption.conformance)?;
            matches!(record.interface.self_ty()?.kind(), TyKind::Adt(owner, _) if owner.id == definition.id).then_some(*adoption)
        }).collect());
        let defaults = adoptions.into_iter().flat_map(|adoption| {
            adoption
                .methods
                .iter()
                .filter_map(|method| self.native_subscript_for_accessor(method.slot.implementation))
        });
        for (id, entry) in additions.into_iter().chain(defaults) {
            if !entries.iter().any(|(_, existing)| {
                [entry.getter, entry.setter, entry.address]
                    .into_iter()
                    .flatten()
                    .any(|source| {
                        [existing.getter, existing.setter, existing.address].contains(&Some(source))
                    })
            }) {
                entries.push((id, entry));
            }
        }
        entries
    }

    /// Capability lookup follows the static class view. An inherited getter
    /// can coexist with a setter/address implemented in a different ancestor.
    pub fn native_subscript_for_receiver(
        self,
        accessor: DefinitionID,
        receiver: Ty<'ctx>,
    ) -> Option<(DefinitionID, NativeSubscriptEntry)> {
        let raw = self.native_subscript_for_accessor(accessor)?;
        if self.is_class_type(receiver)
            && self
                .definition_parent(accessor)
                .and_then(|parent| self.get_impl_target_ty(parent))
                .is_some_and(|target| self.is_class_type(target))
        {
            return self
                .class_subscripts(receiver)
                .into_iter()
                .find(|(_, entry)| {
                    [entry.getter, entry.setter, entry.address].contains(&Some(accessor))
                });
        }
        Some(raw)
    }

    pub fn native_subscript_for_accessor(
        self,
        accessor: DefinitionID,
    ) -> Option<(DefinitionID, NativeSubscriptEntry)> {
        let direct = self.with_type_database(accessor.package(), |db| {
            db.native_subscripts.iter().find_map(|(&id, &entry)| {
                [entry.getter, entry.setter, entry.address]
                    .contains(&Some(accessor))
                    .then_some((id, entry))
            })
        });
        if direct.is_some() {
            return direct;
        }
        let kind = self
            .store
            .synthetic_definitions
            .borrow()
            .get(&accessor)
            .map(|definition| definition.kind)?;
        let crate::sema::models::SyntheticDefinitionKind::AdoptedClassDefault {
            conformance,
            source,
        } = kind
        else {
            return None;
        };
        let (id, mut entry) = self.native_subscript_for_accessor(source)?;
        let adoption = self.with_type_database(accessor.package(), |db| {
            db.class_adoptions
                .iter()
                .find(|adoption| adoption.conformance == conformance)
                .copied()
        })?;
        let remap = |requirement: Option<DefinitionID>| {
            requirement.and_then(|requirement| {
                adoption
                    .methods
                    .iter()
                    .find(|method| method.requirement == requirement)
                    .map(|method| method.slot.implementation)
            })
        };
        entry.getter = remap(entry.getter);
        entry.setter = remap(entry.setter);
        entry.address = remap(entry.address);
        Some((id, entry))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ComputedPropertyEntry<'arena> {
    pub property_id: DefinitionID,
    pub ty: Ty<'arena>,
    pub getter_id: DefinitionID,
    pub visibility: crate::sema::resolve::models::Visibility,
}

#[derive(Default, Debug, Clone)]
pub struct MemberSet {
    pub members: Vec<DefinitionID>,
    pub fingerprints: FxHashMap<u64, DefinitionID>,
}

#[derive(Default, Debug, Clone)]
pub struct TypeMemberIndex {
    // Inherent methods from `extend Type`.
    pub inherent_static: FxHashMap<Symbol, MemberSet>,
    pub inherent_constants: FxHashMap<Symbol, Vec<DefinitionID>>,
    pub inherent_instance: FxHashMap<Symbol, MemberSet>,

    // Interface methods from `conform Type to Interface`.
    // Key: (trait_id, method_name) to group overloads per trait
    pub trait_methods: FxHashMap<(DefinitionID, Symbol), MemberSet>,
    // Fast lookup for all trait methods by symbol, regardless of trait.
    pub trait_methods_by_name: FxHashMap<Symbol, Vec<DefinitionID>>,
}

impl<'arena> GlobalContext<'arena> {
    pub fn lookup_computed_property(
        self,
        head: TypeHead,
        name: Symbol,
    ) -> Option<ComputedPropertyEntry<'arena>> {
        self.find_in_databases(|db| {
            db.type_head_to_properties
                .get(&head)
                .and_then(|properties| properties.get(&name).copied())
        })
    }

    pub fn lookup_interface_computed_properties(
        self,
        head: TypeHead,
        interface_id: DefinitionID,
        name: Symbol,
    ) -> Vec<ComputedPropertyEntry<'arena>> {
        self.collect_from_databases(|db| {
            db.type_head_to_interface_properties
                .get(&head)
                .and_then(|properties| properties.get(&(interface_id, name)))
                .cloned()
                .unwrap_or_default()
        })
    }
}

impl<'arena> GlobalContext<'arena> {
    /// Register a synthetic method for later THIR generation.
    pub fn register_synthetic_method(
        self,
        type_head: TypeHead,
        method_id: DefinitionID,
        name: Symbol,
        mut info: crate::sema::tycheck::derive::SyntheticMethodInfo<'arena>,
    ) {
        self.with_session_type_database(|db| {
            // Once THIR synthesis assigns a definition ID, later recursive
            // conformance discovery must not replace it with an older
            // pre-synthesis record. The ID is the durable link serialized in
            // dependency metadata and used to reconstruct synthetic witnesses.
            if info.syn_id.is_none() {
                info.syn_id = db
                    .synthetic_methods
                    .get(&(type_head, method_id))
                    .and_then(|existing| existing.syn_id);
            }
            db.synthetic_methods.insert((type_head, method_id), info);

            // Derived enum members remain interface requirements. For RawValue,
            // their raw type comes from the selected conformance.
            if matches!(
                info.kind,
                crate::sema::models::SyntheticMethodKind::EnumRawValue
                    | crate::sema::models::SyntheticMethodKind::EnumFromRawValue
                    | crate::sema::models::SyntheticMethodKind::EnumCaseName
                    | crate::sema::models::SyntheticMethodKind::EnumCaseAt
            ) {
                return;
            }

            // Also register as a member so lookup finds it
            let members = db.type_head_to_members.entry(type_head).or_default();
            let member_set =
                if info.kind == crate::sema::models::SyntheticMethodKind::MemberwiseDecode {
                    members.inherent_static.entry(name).or_default()
                } else {
                    members.inherent_instance.entry(name).or_default()
                };
            if !member_set.members.contains(&method_id) {
                member_set.members.push(method_id);
            }
        });
    }

    /// Get all registered synthetic methods for THIR generation.
    pub fn get_synthetic_methods(
        self,
    ) -> Vec<(
        (TypeHead, DefinitionID),
        crate::sema::tycheck::derive::SyntheticMethodInfo<'arena>,
    )> {
        self.with_session_type_database(|db| {
            db.synthetic_methods.iter().map(|(k, v)| (*k, *v)).collect()
        })
    }

    pub fn find_synthetic_method(
        self,
        type_head: TypeHead,
        method_id: DefinitionID,
    ) -> Option<crate::sema::tycheck::derive::SyntheticMethodInfo<'arena>> {
        self.find_in_databases(|db| db.synthetic_methods.get(&(type_head, method_id)).cloned())
    }
}

#[cfg(test)]
mod tests;
