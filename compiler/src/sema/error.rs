use crate::{
    compile::context::Gcx,
    hir::{BinaryOperator, UnaryOperator},
    sema::models::{GenericArgument, InterfaceReference, Ty, TyKind},
    span::{Spanned, Symbol},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpectedFound<T> {
    pub expected: T,
    pub found: T,
}

impl<T> ExpectedFound<T> {
    pub fn new(expected: T, found: T) -> Self {
        ExpectedFound { expected, found }
    }
}

#[derive(Debug, Clone)]
pub enum TypeError<'ctx> {
    DynamicArraySpread,
    MissingSpreadList,
    SpreadLengthOverflow,
    Mutability(ExpectedFound<Ty<'ctx>>),
    TyMismatch(ExpectedFound<Ty<'ctx>>),
    TupleArity(ExpectedFound<usize>),
    TupleIndexOutOfBounds(ExpectedFound<usize>),
    PositionalFieldOutOfBounds { owner: Ty<'ctx>, index: usize, arity: usize },
    Apply(ApplyValidationError),
    NoOverloadMatches,
    /// No overload matches, and the only candidate that accepts the arguments
    /// requires a conformance the type lacks.
    NoOverloadMeetsRequirement {
        ty: Ty<'ctx>,
        interface: InterfaceReference<'ctx>,
    },
    AmbiguousOverload,
    /// A `${...}` value whose type has neither `Display` nor `Debug`.
    NotInterpolatable {
        ty: Ty<'ctx>,
        suggestion: Option<String>,
    },
    ExplicitMethodArguments(String),
    AmbiguousConstant {
        name: Symbol,
        on: Ty<'ctx>,
    },
    NoApplicableConstant {
        name: Symbol,
        on: Ty<'ctx>,
    },
    ConstantNotVisible {
        name: Symbol,
        on: Ty<'ctx>,
    },
    AmbiguousProperty {
        name: Symbol,
        on: Ty<'ctx>,
        interfaces: Vec<crate::hir::DefinitionID>,
    },
    NoSuchMember {
        name: Symbol,
        on: Ty<'ctx>,
    },
    FieldNotVisible {
        name: Symbol,
        struct_ty: Ty<'ctx>,
    },
    MethodNotVisible {
        name: Symbol,
        on: Ty<'ctx>,
    },
    NotCallable {
        found: Ty<'ctx>,
    },
    AmbiguousCallable {
        found: Ty<'ctx>,
    },
    DerefCycle {
        ty: Ty<'ctx>,
    },
    NotStructVariant {
        name: Symbol,
    },
    NotAStruct {
        ty: Ty<'ctx>,
    },
    UnknownStructField {
        name: Symbol,
        struct_ty: Ty<'ctx>,
    },
    MissingStructField {
        name: Symbol,
        struct_ty: Ty<'ctx>,
    },
    NotATuple {
        ty: Ty<'ctx>,
    },
    CannotDereference {
        ty: Ty<'ctx>,
    },
    InvalidUnaryOp {
        op: UnaryOperator,
        ty: Ty<'ctx>,
    },
    InvalidBinaryOp {
        op: BinaryOperator,
        lhs: Ty<'ctx>,
        rhs: Ty<'ctx>,
    },
    InvalidAssignOp {
        op: BinaryOperator,
        lhs: Ty<'ctx>,
        rhs: Ty<'ctx>,
    },
    /// `element in container` without a `Contains[Element]` conformance.
    InvalidMembership {
        op: BinaryOperator,
        element: Ty<'ctx>,
        container: Ty<'ctx>,
    },
    /// `target ??= value` whose target is not an optional.
    OptionalAssignmentTarget { target: Ty<'ctx> },
    /// `target ??= value` whose value is neither `T` nor `T?`.
    OptionalAssignmentValue { target: Ty<'ctx>, value: Ty<'ctx> },
    OptionalPropagationReturnType { found: Ty<'ctx> },
    ResultPropagationReturnType { found: Ty<'ctx> },
    NonConformance {
        ty: Ty<'ctx>,
        interface: InterfaceReference<'ctx>,
    },

    ArgCountMismatch(usize, usize),
    ArgMismatch(ExpectedFound<GenericArgument<'ctx>>),

    LayoutIncompatibleCast(ExpectedFound<Ty<'ctx>>),
    UnsafePtrCastNeedsUnsafeBlock,
    ErasedMethodUsesHiddenType,
    UnsafePointerDereference,
    UnsafeCallNeedsUnsafeBlock {
        name: Symbol,
    },
    UnsafeCallableValueNotAllowed {
        name: Symbol,
    },
    InvalidIntegerToRuneCast {
        from: Ty<'ctx>,
    },
}

pub type SpannedError<'ctx> = Spanned<TypeError<'ctx>>;

/// Explains a mismatch between two types that read the same but come from
/// different copies of one package, such as two major versions.
fn separate_copies_note<'ctx>(
    gcx: Gcx<'ctx>,
    expected: Ty<'ctx>,
    found: Ty<'ctx>,
) -> Option<String> {
    let (TyKind::Adt(expected_def, _), TyKind::Adt(found_def, _)) = (expected.kind(), found.kind())
    else {
        return None;
    };
    let (expected_package, found_package) = (expected_def.id.package(), found_def.id.package());
    if expected_package == found_package {
        return None;
    }
    let (expected_name, expected_label) = gcx.package_label(expected_package)?;
    let (found_name, found_label) = gcx.package_label(found_package)?;
    // Same-named types of two different packages are not copies.
    if expected_name != found_name {
        return None;
    }
    Some(format!(
        " (the expected type comes from {expected_label} and the found one from {found_label}; each copy of a package has its own types)"
    ))
}
pub type SpannedErrorList<'ctx> = Vec<SpannedError<'ctx>>;

impl<'ctx> TypeError<'ctx> {
    pub fn format(self, gcx: Gcx<'ctx>) -> String {
        match self {
            TypeError::DynamicArraySpread => "a fixed array requires a statically known spread length".into(),
            TypeError::MissingSpreadList => "dynamic collection spread requires the standard List type".into(),
            TypeError::SpreadLengthOverflow => "collection spread length exceeds the maximum array length".into(),
            TypeError::Mutability(ef) => {
                format!(
                    "mutability mismatch: expected {}, found {} (reference mutabilities differ)",
                    ef.expected.format(gcx),
                    ef.found.format(gcx)
                )
            }
            TypeError::TyMismatch(ef) => {
                let expected = ef.expected.format(gcx);
                let found = ef.found.format(gcx);
                let mut message = format!("expected {expected}, found {found}");
                if expected == found
                    && let Some(note) = separate_copies_note(gcx, ef.expected, ef.found)
                {
                    message.push_str(&note);
                }
                message
            }
            TypeError::TupleArity(ef) => format!(
                "expected tuple of length {}, found {}",
                ef.expected, ef.found
            ),
            TypeError::PositionalFieldOutOfBounds { owner, index, arity } => format!(
                "positional field .{index} is out of bounds for {} ({} {})",
                owner.format(gcx), arity, if arity == 1 { "field" } else { "fields" }
            ),
            TypeError::TupleIndexOutOfBounds(ef) => format!(
                "expected tuple with at least {} elements, found {}",
                ef.expected, ef.found
            ),
            TypeError::Apply(e) => e.format(gcx),
            TypeError::NoOverloadMatches => "no overload matches this call".into(),
            TypeError::NoOverloadMeetsRequirement { ty, interface } => crate::sema::bound_diagnostic::message(gcx, interface.id, ty).unwrap_or_else(|| format!(
                "no overload matches this call: the candidate that accepts these arguments requires type '{}' to conform to interface '{}'",
                ty.format(gcx),
                interface.format(gcx)
            )),
            TypeError::NotInterpolatable { ty, suggestion } => {
                let mut message = format!(
                    "cannot interpolate a value of type '{}': it conforms to neither 'Display' nor 'Debug'",
                    ty.format(gcx)
                );
                if let Some(suggestion) = suggestion {
                    message.push_str("; ");
                    message.push_str(&suggestion);
                }
                message
            }
            TypeError::ExplicitMethodArguments(message) => message.clone(),
            TypeError::AmbiguousOverload => {
                "ambiguous overload; unable to pick a best candidate".into()
            }
            TypeError::AmbiguousConstant { name, on } => format!("associated constant '{}' is ambiguous on type '{}'", gcx.symbol_text(name), on.format(gcx)),
            TypeError::NoApplicableConstant { name, on } => format!("no applicable conformance supplies associated constant '{}' on type '{}'", gcx.symbol_text(name), on.format(gcx)),
            TypeError::ConstantNotVisible { name, on } => format!("associated constant '{}' is not visible on type '{}'", gcx.symbol_text(name), on.format(gcx)),
            TypeError::AmbiguousProperty {
                name,
                on,
                interfaces,
            } => {
                let candidates = interfaces
                    .iter()
                    .map(|id| {
                        gcx.symbol_text(gcx.definition_ident(*id).symbol)
                            .to_string()
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "ambiguous property '{}' on type {}; candidates are declared by {}",
                    gcx.symbol_text(name),
                    on.format(gcx),
                    candidates
                )
            }
            TypeError::NoSuchMember { name, on } => {
                format!(
                    "no member named '{}' found on type {}",
                    gcx.symbol_text(name),
                    on.format(gcx)
                )
            }
            TypeError::FieldNotVisible { name, struct_ty } => {
                format!(
                    "field '{}' of {} is not visible here",
                    gcx.symbol_text(name),
                    struct_ty.format(gcx)
                )
            }
            TypeError::MethodNotVisible { name, on } => {
                format!(
                    "method '{}' on {} is private and cannot be accessed here",
                    gcx.symbol_text(name),
                    on.format(gcx)
                )
            }
            TypeError::NotCallable { found } => {
                format!("cannot call value of type {}", found.format(gcx))
            }
            TypeError::AmbiguousCallable { found } => {
                format!(
                    "ambiguous callable interfaces on {}; convert to a single callable interface before calling",
                    found.format(gcx)
                )
            }
            TypeError::DerefCycle { ty } => format!("Deref lookup has a cycle or exceeds 32 steps at {}", ty.format(gcx)),
            TypeError::NotStructVariant { name } => format!("enum variant '{}' does not have named fields", gcx.symbol_text(name)),
            TypeError::NotAStruct { ty } => {
                format!("type {} is not a struct", ty.format(gcx))
            }
            TypeError::UnknownStructField { name, struct_ty } => {
                format!(
                    "no field '{}' on type {}",
                    gcx.symbol_text(name),
                    struct_ty.format(gcx)
                )
            }
            TypeError::MissingStructField { name, struct_ty } => {
                format!(
                    "missing field '{}' in {} literal",
                    gcx.symbol_text(name),
                    struct_ty.format(gcx)
                )
            }
            TypeError::NotATuple { ty } => {
                format!("type {} is not a tuple", ty.format(gcx))
            }
            TypeError::CannotDereference { ty } => {
                format!(
                    "cannot dereference non-pointer/reference type '{}'",
                    ty.format(gcx)
                )
            }
            TypeError::InvalidUnaryOp { op, ty } => {
                format!(
                    "cannot apply unary operator '{:?}' to type {}",
                    op,
                    ty.format(gcx)
                )
            }
            TypeError::InvalidBinaryOp { op, lhs, rhs } => {
                format!(
                    "cannot apply binary operator '{:?}' to types {} and {}",
                    op,
                    lhs.format(gcx),
                    rhs.format(gcx)
                )
            }
            TypeError::InvalidMembership {
                op,
                element,
                container,
            } => {
                let element = element.format(gcx);
                let container = container.format(gcx);
                format!(
                    "'{}' cannot be used with '{element}' and '{container}': '{container}' does not conform to 'Contains[{element}]'",
                    op.symbol(),
                )
            }
            TypeError::OptionalAssignmentTarget { target } => format!(
                "'??=' needs an optional target, found '{}'",
                target.format(gcx)
            ),
            TypeError::OptionalPropagationReturnType { found } => format!(
                "Optional propagation requires an enclosing Optional return type, found '{}'",
                found.format(gcx)
            ),
            TypeError::ResultPropagationReturnType { found } => format!(
                "Result propagation requires an enclosing Result return type, found '{}'",
                found.format(gcx)
            ),
            TypeError::OptionalAssignmentValue { target, value } => {
                let wrapped = target.format(gcx);
                let inner = match target.kind() {
                    crate::sema::models::TyKind::Adt(_, args) => args
                        .first()
                        .and_then(|arg| arg.ty())
                        .map(|ty| ty.format(gcx))
                        .unwrap_or_else(|| wrapped.clone()),
                    _ => wrapped.clone(),
                };
                format!(
                    "'??=' cannot assign '{}' to a '{wrapped}' target: expected '{inner}' or '{wrapped}'",
                    value.format(gcx)
                )
            }
            TypeError::InvalidAssignOp { op, lhs, rhs } => {
                format!(
                    "cannot apply compound assignment operator '{:?}=' to types {} and {}",
                    op,
                    lhs.format(gcx),
                    rhs.format(gcx)
                )
            }
            TypeError::NonConformance { ty, interface } => {
                crate::sema::bound_diagnostic::message(gcx, interface.id, ty).unwrap_or_else(|| format!(
                    "type '{}' does not conform to interface '{}'",
                    ty.format(gcx),
                    interface.format(gcx)
                ))
            }

            TypeError::ArgCountMismatch(expected, found) => {
                format!("expected {} generic arguments, found {}", expected, found)
            }
            TypeError::ArgMismatch(ef) => {
                let expected = match ef.expected {
                    GenericArgument::Type(t) => t.format(gcx),
                    GenericArgument::Const(_) => format!("const param"),
                };
                let found = match ef.found {
                    GenericArgument::Type(t) => t.format(gcx),
                    GenericArgument::Const(_) => format!("const param"),
                };
                format!("expected argument {expected}, found {found}")
            }
            TypeError::LayoutIncompatibleCast(ef) => {
                format!(
                    "types '{}' and '{}' are not layout compatible for casting",
                    ef.found.format(gcx),
                    ef.expected.format(gcx)
                )
            }
            TypeError::ErasedMethodUsesHiddenType => {
                "cannot call an erased interface method whose arguments or result expose its hidden Self type".into()
            }
            TypeError::UnsafePointerDereference => {
                "dereferencing a raw pointer requires an unsafe { ... } block".into()
            }
            TypeError::UnsafePtrCastNeedsUnsafeBlock => {
                "cast involves pointers and is unsafe; must be inside an unsafe { ... } block"
                    .into()
            }
            TypeError::UnsafeCallNeedsUnsafeBlock { name } => {
                format!(
                    "call to unsafe function '{}' must be inside an unsafe {{ ... }} block",
                    gcx.symbol_text(name)
                )
            }
            TypeError::UnsafeCallableValueNotAllowed { name } => {
                format!(
                    "unsafe function '{}' cannot be used as a value; call it directly inside unsafe {{ ... }}",
                    gcx.symbol_text(name)
                )
            }
            TypeError::InvalidIntegerToRuneCast { from } => {
                format!(
                    "cannot cast '{}' to rune; use checked conversion functions",
                    from.format(gcx)
                )
            }
        }
    }
}

// Validation errors
#[derive(Debug, Clone, Copy)]
pub enum ApplyValidationError {
    SpreadOutsideVariadic,
    LazyArgumentContainsAwait,
    ArityMismatch {
        expected_min: usize,
        expected_max: Option<usize>,
        provided: usize,
    },
    LabelMismatch {
        param_index: usize,
        expected: Option<Symbol>,
        provided: Option<Symbol>,
    },
    MissingRequiredParameter {
        param_index: usize,
        param_name: Symbol,
    },
    ExtraArgument {
        arg_index: usize,
    },
}

impl ApplyValidationError {
    fn format_with_symbol(self, mut symbol_text: impl FnMut(Symbol) -> String) -> String {
        match self {
            ApplyValidationError::SpreadOutsideVariadic => {
                "a spread argument requires a variadic parameter".into()
            }
            ApplyValidationError::LazyArgumentContainsAwait => {
                "lazy argument cannot contain 'await'".into()
            }
            ApplyValidationError::ArityMismatch {
                expected_min,
                expected_max,
                provided,
            } => match expected_max {
                Some(max) if max == expected_min => {
                    format!(
                        "Expected exactly {} argument{}, but {} {} provided",
                        expected_min,
                        if expected_min == 1 { "" } else { "s" },
                        provided,
                        if provided == 1 { "was" } else { "were" }
                    )
                }
                Some(max) => {
                    format!(
                        "Expected {}-{} arguments, but {} {} provided",
                        expected_min,
                        max,
                        provided,
                        if provided == 1 { "was" } else { "were" }
                    )
                }
                None => {
                    format!(
                        "Expected at least {} argument{}, but {} {} provided",
                        expected_min,
                        if expected_min == 1 { "" } else { "s" },
                        provided,
                        if provided == 1 { "was" } else { "were" }
                    )
                }
            },
            ApplyValidationError::LabelMismatch {
                param_index,
                expected,
                provided,
            } => match (expected, provided) {
                (Some(exp), Some(prov)) => {
                    format!(
                        "Argument label mismatch at parameter {}: expected '{}', but '{}' was provided",
                        param_index + 1,
                        symbol_text(exp),
                        symbol_text(prov)
                    )
                }
                (Some(exp), None) => {
                    format!(
                        "Missing argument label at parameter {}: expected '{}', but no label was provided",
                        param_index + 1,
                        symbol_text(exp)
                    )
                }
                (None, Some(prov)) => {
                    format!(
                        "Unexpected argument label at parameter {}: '{}' was provided, but no label was expected",
                        param_index + 1,
                        symbol_text(prov)
                    )
                }
                (None, None) => {
                    format!("Label validation error at parameter {}", param_index + 1)
                }
            },
            ApplyValidationError::MissingRequiredParameter {
                param_index,
                param_name,
            } => {
                format!(
                    "Missing required parameter '{}' at position {}",
                    symbol_text(param_name),
                    param_index + 1
                )
            }
            ApplyValidationError::ExtraArgument { arg_index } => {
                format!(
                    "Extra argument at position {}: no corresponding parameter",
                    arg_index + 1
                )
            }
        }
    }

    pub fn format(self, gcx: Gcx<'_>) -> String {
        self.format_with_symbol(|sym| gcx.symbol_text(sym).to_string())
    }
}
