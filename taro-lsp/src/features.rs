//! Convert current compiler facts into editor responses.

use std::{
    collections::{BTreeMap, HashMap},
    path::Path,
    sync::Arc,
};

use compiler::{
    compile::{
        analysis_products::{
            AnalysisDiagnostic, AnalysisProduct, Argument, ConstantArgument, ConstantArgumentValue,
            DeclarationKey, DefinitionKind, OwnedConstant, SourceRange, TypeShape, TypedOccurrence,
        },
        declarations::{DeclarationComponent, DeclarationRecord},
        source::{SourceText, Utf16Position},
    },
    diagnostics::DiagnosticLevel,
    span::Position,
};
use lsp_types::{
    CompletionItem, CompletionItemKind, Diagnostic, DiagnosticRelatedInformation,
    DiagnosticSeverity, DocumentSymbol, Hover, HoverContents, Location, MarkupContent, MarkupKind,
    NumberOrString, Range, SymbolInformation, SymbolKind, Uri,
};

use crate::supervisor::Supervisor;

pub fn hover(workspace: &Supervisor, path: &Path, position: lsp_types::Position) -> Option<Hover> {
    let Some(occurrence) = occurrence(workspace, path, position) else {
        // The name of a declaration is not a use of it.
        let declaration = declaration_at(workspace, path, position)?;
        let text = workspace.source_text(&declaration.source.path)?;
        let (header, docs) = summary(text.text(), text.byte_offset(declaration.source.start)?)?;
        return Some(markdown_hover(
            header,
            docs,
            readable_range(workspace, &declaration.source),
        ));
    };
    let ty = describe(&occurrence.ty);
    let declared = occurrence.declaration.as_ref().and_then(|declaration| {
        let text = workspace.source_text(&declaration.source.path)?;
        summary(text.text(), text.byte_offset(declaration.source.start)?)
    });
    // A binding is the local declaration of the uses that refer to it.
    let local = occurrence
        .local_declaration
        .as_ref()
        .map(|local| &local.source)
        .or_else(|| {
            workspace
                .current()?
                .occurrences
                .iter()
                .any(|fact| {
                    fact.local_declaration
                        .as_ref()
                        .is_some_and(|local| local.source == occurrence.source)
                })
                .then_some(&occurrence.source)
        });
    let (signature, docs) = match (declared, local) {
        (Some((header, docs)), _) => (header, docs),
        (None, Some(local)) => {
            let name = source_slice(workspace, local);
            match (name, ty) {
                (Some(name), Some(ty)) => (format!("{name}: {ty}"), None),
                (None, Some(ty)) => (ty, None),
                (_, None) => return None,
            }
        }
        (None, None) => (ty?, None),
    };
    Some(markdown_hover(
        signature,
        docs,
        readable_range(workspace, &occurrence.source),
    ))
}

fn markdown_hover(signature: String, docs: Option<String>, range: Option<Range>) -> Hover {
    let mut value = format!("```taro\n{signature}\n```");
    if let Some(docs) = docs {
        value.push_str("\n\n");
        value.push_str(&docs);
    }
    Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::Markdown,
            value,
        }),
        range,
    }
}

/// The declaration whose name is at `position`.
fn declaration_at<'a>(
    workspace: &'a Supervisor,
    path: &Path,
    position: lsp_types::Position,
) -> Option<&'a DeclarationKey> {
    let position = scalar_position(workspace, path, position)?;
    workspace
        .current()?
        .declarations
        .iter()
        .map(|record| &record.location)
        .find(|key| {
            key.kind != DefinitionKind::Impl
                && key.source.path == path
                && key.source.start <= position
                && position < key.source.end
        })
}

/// Every use of the declaration or local at `position` in the package.
pub fn references(
    workspace: &Supervisor,
    path: &Path,
    position: lsp_types::Position,
    include_declaration: bool,
) -> Option<Vec<Location>> {
    let product = workspace.current()?;
    enum Target<'a> {
        Declaration(&'a DeclarationKey),
        Local(&'a SourceRange),
    }
    let target = match occurrence(workspace, path, position) {
        Some(fact) => match (&fact.declaration, &fact.local_declaration) {
            (Some(declaration), _) => Target::Declaration(declaration),
            (None, Some(local)) => Target::Local(&local.source),
            // A binding is the declaration of the locals that refer to it.
            (None, None) => Target::Local(&fact.source),
        },
        None => Target::Declaration(declaration_at(workspace, path, position)?),
    };
    let (declared, uses): (&SourceRange, Vec<&SourceRange>) = match target {
        Target::Declaration(key) => (
            &key.source,
            product
                .occurrences
                .iter()
                .filter(|fact| fact.declaration.as_ref() == Some(key))
                .map(|fact| &fact.source)
                .collect(),
        ),
        Target::Local(binding) => (
            binding,
            product
                .occurrences
                .iter()
                .filter(|fact| {
                    fact.local_declaration
                        .as_ref()
                        .is_some_and(|local| &local.source == binding)
                })
                .map(|fact| &fact.source)
                .collect(),
        ),
    };
    let mut sources = Vec::new();
    if include_declaration {
        sources.push(declared);
    }
    for source in uses {
        if !sources.contains(&source) {
            sources.push(source);
        }
    }
    Some(
        sources
            .into_iter()
            .filter_map(|source| location(workspace, source))
            .collect(),
    )
}

fn symbol_kind(kind: DefinitionKind) -> Option<SymbolKind> {
    Some(match kind {
        DefinitionKind::Struct => SymbolKind::STRUCT,
        DefinitionKind::Enum => SymbolKind::ENUM,
        DefinitionKind::Function => SymbolKind::FUNCTION,
        DefinitionKind::Constant | DefinitionKind::AssociatedConstant => SymbolKind::CONSTANT,
        DefinitionKind::ModuleVariable => SymbolKind::VARIABLE,
        DefinitionKind::Interface => SymbolKind::INTERFACE,
        DefinitionKind::TypeAlias => SymbolKind::CLASS,
        DefinitionKind::Namespace => SymbolKind::NAMESPACE,
        DefinitionKind::Impl => SymbolKind::OBJECT,
        DefinitionKind::Field => SymbolKind::FIELD,
        DefinitionKind::Variant => SymbolKind::ENUM_MEMBER,
        DefinitionKind::AssociatedFunction | DefinitionKind::AssociatedSubscript => {
            SymbolKind::METHOD
        }
        DefinitionKind::AssociatedProperty => SymbolKind::PROPERTY,
        DefinitionKind::AssociatedType => SymbolKind::TYPE_PARAMETER,
        // Constructors repeat their variant, and the rest are not outline items.
        DefinitionKind::Module
        | DefinitionKind::Import
        | DefinitionKind::Export
        | DefinitionKind::TypeParameter
        | DefinitionKind::ConstParameter
        | DefinitionKind::VariantConstructor(_)
        | DefinitionKind::OpaqueType => return None,
    })
}

fn symbol_name(record: &DeclarationRecord) -> String {
    if record.location.kind == DefinitionKind::Impl {
        format!("extend {}", record.location.name)
    } else {
        record.location.name.clone()
    }
}

fn path_of(record: &DeclarationRecord) -> Vec<&DeclarationComponent> {
    let anchor = &record.anchor;
    anchor
        .enclosing
        .iter()
        .chain([&anchor.declaration])
        .collect()
}

/// The declarations of one file, nested in the types and extensions that
/// contain them.
pub fn document_symbols(workspace: &Supervisor, path: &Path) -> Option<Vec<DocumentSymbol>> {
    let product = workspace.current()?;
    let mut records: Vec<_> = product
        .declarations
        .iter()
        .filter(|record| {
            record.location.source.path == path && symbol_kind(record.location.kind).is_some()
        })
        .collect();
    records.sort_by_key(|record| (record.location.source.start, record.location.source.end));
    let index: HashMap<_, _> = records
        .iter()
        .enumerate()
        .map(|(index, record)| (path_of(record), index))
        .collect();
    let parents: Vec<Option<usize>> = records
        .iter()
        .map(|record| {
            let enclosing: Vec<_> = record.anchor.enclosing.iter().collect();
            index.get(&enclosing).copied()
        })
        .collect();
    fn build(
        workspace: &Supervisor,
        records: &[&DeclarationRecord],
        parents: &[Option<usize>],
        parent: Option<usize>,
    ) -> Vec<DocumentSymbol> {
        (0..records.len())
            .filter(|&index| parents[index] == parent)
            .filter_map(|index| {
                let record = records[index];
                let range = readable_range(workspace, &record.location.source)?;
                let children = build(workspace, records, parents, Some(index));
                #[allow(deprecated)]
                Some(DocumentSymbol {
                    name: symbol_name(record),
                    detail: None,
                    kind: symbol_kind(record.location.kind)?,
                    tags: None,
                    deprecated: None,
                    range,
                    selection_range: range,
                    children: (!children.is_empty()).then_some(children),
                })
            })
            .collect()
    }
    Some(build(workspace, &records, &parents, None))
}

const WORKSPACE_SYMBOL_LIMIT: usize = 512;

/// Declarations across the analyzed packages whose names contain the query,
/// ignoring case.
pub fn workspace_symbols<'a>(
    workspaces: impl IntoIterator<Item = &'a Supervisor>,
    query: &str,
) -> Vec<SymbolInformation> {
    let query = query.to_lowercase();
    let mut symbols = Vec::new();
    for workspace in workspaces {
        let Some(product) = workspace.current() else {
            continue;
        };
        let names: HashMap<_, _> = product
            .declarations
            .iter()
            .map(|record| (path_of(record), record))
            .collect();
        for record in &product.declarations {
            let Some(kind) = symbol_kind(record.location.kind) else {
                continue;
            };
            if record.location.kind == DefinitionKind::Impl
                || !record.location.name.to_lowercase().contains(&query)
            {
                continue;
            }
            let Some(location) = location(workspace, &record.location.source) else {
                continue;
            };
            let enclosing: Vec<_> = record.anchor.enclosing.iter().collect();
            let container_name = names
                .get(&enclosing)
                .map(|parent| parent.location.name.clone());
            #[allow(deprecated)]
            symbols.push(SymbolInformation {
                name: record.location.name.clone(),
                kind,
                tags: None,
                deprecated: None,
                location,
                container_name,
            });
            if symbols.len() == WORKSPACE_SYMBOL_LIMIT {
                return symbols;
            }
        }
    }
    symbols
}

fn source_slice(workspace: &Supervisor, source: &SourceRange) -> Option<String> {
    let text = workspace.source_text(&source.path)?;
    let start = text.byte_offset(source.start)?;
    let end = text.byte_offset(source.end)?;
    Some(text.text().get(start..end)?.to_owned())
}

const SIGNATURE_LIMIT: usize = 400;

/// A declaration's header and doc comment, read from the source around the
/// name at byte `name`. The header runs from the declaration's modifiers to
/// its body, so it is the signature as written.
fn summary(text: &str, name: usize) -> Option<(String, Option<String>)> {
    let line_start = text.get(..name)?.rfind('\n').map_or(0, |index| index + 1);
    // A member declared inline, as in `struct Point { x: int32, y: int32 }`,
    // starts after the delimiter before it.
    let start = text[line_start..name]
        .rfind(['{', ';', ',', '('])
        .map_or(line_start, |index| line_start + index + 1);
    let in_list = start != line_start;
    let mut depth = 0usize;
    let mut written = String::new();
    let mut chars = text[start..].chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '/' if chars.peek() == Some(&'/') => {
                if depth == 0 {
                    break;
                }
                // A comment inside a parameter list is not part of the signature.
                while chars.next_if(|&next| next != '\n').is_some() {}
                continue;
            }
            '(' | '[' => depth += 1,
            ')' | ']' if depth == 0 => break,
            ')' | ']' => depth -= 1,
            '{' | '}' | ';' | '\n' if depth == 0 => break,
            ',' if depth == 0 && in_list => break,
            _ => {}
        }
        written.push(ch);
    }
    let mut header = written
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .replace(", )", ")")
        .replace(",)", ")")
        .replace("( ", "(")
        .replace(" )", ")");
    if header.is_empty() {
        return None;
    }
    if header.len() > SIGNATURE_LIMIT {
        let cut = header.floor_char_boundary(SIGNATURE_LIMIT);
        header.truncate(cut);
        header.push('…');
    }
    let docs = text[line_start..start]
        .trim()
        .is_empty()
        .then(|| doc_comment(&text[..line_start]))
        .flatten();
    Some((header, docs))
}

/// The `///` lines directly above a declaration, past any attributes.
fn doc_comment(before: &str) -> Option<String> {
    let mut lines = Vec::new();
    for line in before.lines().rev() {
        let line = line.trim();
        if let Some(doc) = line.strip_prefix("///") {
            lines.push(doc.strip_prefix(' ').unwrap_or(doc));
        } else if line.starts_with('@') && lines.is_empty() {
            continue;
        } else {
            break;
        }
    }
    lines.reverse();
    let docs = lines.join("\n");
    (!docs.trim().is_empty()).then_some(docs)
}

pub fn definition(
    workspace: &Supervisor,
    path: &Path,
    position: lsp_types::Position,
) -> Option<Location> {
    let occurrence = occurrence(workspace, path, position)?;
    let destination = occurrence
        .local_declaration
        .as_ref()
        .map(|binding| &binding.source)
        .or_else(|| {
            occurrence
                .declaration
                .as_ref()
                .map(|declaration| &declaration.source)
        })?;
    location(workspace, destination)
}

pub fn completions(
    workspace: &Supervisor,
    path: &Path,
    position: lsp_types::Position,
) -> Option<Vec<CompletionItem>> {
    let product = workspace.current()?;
    let position = scalar_position(workspace, path, position)?;
    let site = product
        .missing_members
        .iter()
        .find(|site| site.insertion.path == path && site.insertion.start == position)?;
    Some(
        site.items
            .iter()
            .map(|item| CompletionItem {
                label: item.name.clone(),
                kind: Some(if item.is_method {
                    CompletionItemKind::METHOD
                } else {
                    CompletionItemKind::FIELD
                }),
                detail: item.detail.clone(),
                ..CompletionItem::default()
            })
            .collect(),
    )
}

pub fn diagnostics(
    workspace: &Supervisor,
    analysis: &AnalysisProduct,
) -> BTreeMap<Uri, Vec<Diagnostic>> {
    let mut files = BTreeMap::<Uri, Vec<Diagnostic>>::new();
    for source in &analysis.diagnostics {
        let Some((uri, diagnostic)) = diagnostic(workspace, source) else {
            continue;
        };
        files.entry(uri).or_default().push(diagnostic);
    }
    files
}

fn diagnostic(workspace: &Supervisor, source: &AnalysisDiagnostic) -> Option<(Uri, Diagnostic)> {
    let site = source
        .source
        .as_ref()
        .and_then(|source| location(workspace, source))?;
    let related_information = source
        .notes
        .iter()
        .filter_map(|note| {
            Some(DiagnosticRelatedInformation {
                location: location(workspace, note.source.as_ref()?)?,
                message: note.message.clone(),
            })
        })
        .collect::<Vec<_>>();
    let code = source
        .code
        .and_then(|code| i32::try_from(code).ok())
        .map(NumberOrString::Number);
    Some((
        site.uri,
        Diagnostic {
            range: site.range,
            severity: Some(match source.level {
                DiagnosticLevel::Error => DiagnosticSeverity::ERROR,
                DiagnosticLevel::Warn => DiagnosticSeverity::WARNING,
                DiagnosticLevel::Info => DiagnosticSeverity::INFORMATION,
            }),
            code,
            source: Some("taro".into()),
            message: source.message.clone(),
            related_information: (!related_information.is_empty()).then_some(related_information),
            ..Diagnostic::default()
        },
    ))
}

fn occurrence<'a>(
    workspace: &'a Supervisor,
    path: &Path,
    position: lsp_types::Position,
) -> Option<&'a TypedOccurrence> {
    let position = scalar_position(workspace, path, position)?;
    workspace
        .current()?
        .occurrences
        .iter()
        .filter(|fact| {
            fact.source.path == path && fact.source.start <= position && position < fact.source.end
        })
        .min_by_key(|fact| {
            let source = &fact.source;
            let lines = source.end.line - source.start.line;
            let columns = if lines == 0 {
                source.end.offset - source.start.offset
            } else {
                source.end.offset
            };
            (
                lines,
                columns,
                fact.declaration.is_none() && fact.local_declaration.is_none(),
            )
        })
}

fn scalar_position(
    workspace: &Supervisor,
    path: &Path,
    position: lsp_types::Position,
) -> Option<Position> {
    workspace.source_text(path)?.from_utf16(Utf16Position {
        line: position.line,
        column: position.character,
    })
}

fn readable_range(workspace: &Supervisor, source: &SourceRange) -> Option<Range> {
    let text: Arc<SourceText> = workspace.source_text(&source.path)?;
    let to_lsp = |position| {
        let utf16 = text.to_utf16(position)?;
        Some(lsp_types::Position::new(utf16.line, utf16.column))
    };
    Some(Range::new(to_lsp(source.start)?, to_lsp(source.end)?))
}

fn location(workspace: &Supervisor, source: &SourceRange) -> Option<Location> {
    Some(Location::new(
        workspace.document_uri(&source.path)?,
        readable_range(workspace, source)?,
    ))
}

fn describe(ty: &TypeShape) -> Option<String> {
    fn many(types: &[TypeShape]) -> Option<String> {
        Some(
            types
                .iter()
                .map(describe)
                .collect::<Option<Vec<_>>>()?
                .join(", "),
        )
    }
    let description = match ty {
        TypeShape::Bool => "bool".into(),
        TypeShape::Rune => "rune".into(),
        TypeShape::String => "string".into(),
        TypeShape::Int(number) => number.name_str().into(),
        TypeShape::UInt(number) => number.name_str().into(),
        TypeShape::Float(number) => number.name_str().into(),
        TypeShape::Array { element, len } => format!("[{}; {}]", describe(element)?, constant(len)),
        TypeShape::Nominal {
            declaration,
            arguments,
            ..
        }
        | TypeShape::Alias {
            declaration,
            arguments,
            ..
        } => {
            let name = &declaration.as_ref()?.name;
            if arguments.is_empty() {
                name.clone()
            } else {
                let arguments = arguments
                    .iter()
                    .map(|argument| match argument {
                        Argument::Type(ty) => describe(ty),
                        Argument::Constant(value) => Some(constant(value)),
                    })
                    .collect::<Option<Vec<_>>>()?;
                format!("{name}[{}]", arguments.join(", "))
            }
        }
        TypeShape::Pointer(ty, mutability) => {
            let flavor = if mutability.display_str().is_empty() {
                "*const "
            } else {
                "*"
            };
            format!("{flavor}{}", describe(ty)?)
        }
        TypeShape::Reference(ty) => format!("&{}", describe(ty)?),
        TypeShape::Tuple(elements) => format!(
            "({})",
            elements
                .iter()
                .map(|element| {
                    let ty = describe(&element.ty)?;
                    Some(
                        element
                            .label
                            .as_ref()
                            .map_or_else(|| ty.clone(), |label| format!("{label}: {ty}")),
                    )
                })
                .collect::<Option<Vec<_>>>()?
                .join(", ")
        ),
        TypeShape::Function { inputs, output, .. } | TypeShape::Closure { inputs, output, .. } => {
            format!("({}) -> {}", many(inputs)?, describe(output)?)
        }
        TypeShape::Parameter { name, .. } => name.clone(),
        TypeShape::Never => "!".into(),
        TypeShape::Error
        | TypeShape::Unresolved
        | TypeShape::ExistentialSelf(_)
        | TypeShape::Interfaces(_)
        | TypeShape::Opaque(_) => return None,
    };
    Some(description)
}

fn constant(argument: &ConstantArgument) -> String {
    match &argument.value {
        ConstantArgumentValue::Literal(OwnedConstant::Integer(value)) => value.to_string(),
        ConstantArgumentValue::Literal(OwnedConstant::Bool(value)) => value.to_string(),
        ConstantArgumentValue::Parameter { name, .. } => name.clone(),
        _ => "_".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::summary;

    fn at<'a>(text: &'a str, name: &str) -> (String, Option<String>) {
        summary(text, text.find(name).expect("name in text")).expect("declaration summary")
    }

    #[test]
    fn summaries_read_the_header_and_doc_comment() {
        let text = concat!(
            "/// Adds one.\n",
            "///\n",
            "/// Wraps on overflow.\n",
            "@inline\n",
            "public func increment(_ value: int32) -> int32 { value + 1 }\n",
        );
        let (header, docs) = at(text, "increment");
        assert_eq!(header, "public func increment(_ value: int32) -> int32");
        assert_eq!(docs.as_deref(), Some("Adds one.\n\nWraps on overflow."));
    }

    #[test]
    fn summaries_join_multiline_parameters_and_skip_unrelated_comments() {
        let text = concat!(
            "// Not documentation.\n",
            "\n",
            "func combine[T](\n",
            "    _ first: T,\n",
            "    _ second: T, // trailing\n",
            ") -> (T, T) where T: Clone {\n",
            "}\n",
        );
        let (header, docs) = at(text, "combine");
        assert_eq!(
            header,
            "func combine[T](_ first: T, _ second: T) -> (T, T) where T: Clone"
        );
        assert_eq!(docs, None);
    }

    #[test]
    fn summaries_of_inline_members_stop_at_their_neighbours() {
        let text = "struct Point { x: int32, y: int32 }\n";
        assert_eq!(at(text, "y:").0, "y: int32");
        assert_eq!(at(text, "Point").0, "struct Point");
    }
}
