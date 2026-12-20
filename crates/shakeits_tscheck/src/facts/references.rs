//! Bind uses in the checked syntax tree. A symbol ID is meaningful only in
//! this checker, so expose the spans of same-file declarations instead.

use serde_json::{Value, json};
use ts_goport::frontend::prelude::{
    Checker, GoOffsets, Node, SymbolFlags, SyntaxKind, TypeFlags, get_source_file_of_node,
    has_ambient_modifier, is_declaration_name, is_expression_node, is_external_module,
    is_function_like_declaration, is_identifier_name, is_js_doc_kind, is_label_name,
    is_part_of_type_node, is_var_const,
};

pub(super) fn collect(checker: &mut Checker, file: Node, offsets: &GoOffsets) -> Vec<Value> {
    let module = is_external_module(file);
    let mut references = Vec::new();
    let mut stack = Vec::new();
    for statement in file.statements() {
        stack.push((statement, false));
        while let Some((node, in_function)) = stack.pop() {
            if matches!(
                node.kind(),
                SyntaxKind::InterfaceDeclaration | SyntaxKind::TypeAliasDeclaration
            ) || is_part_of_type_node(node)
                || is_js_doc_kind(node.kind())
            {
                continue;
            }
            if node.kind() == SyntaxKind::Identifier {
                if let Some((mut reference, declaration)) = resolve(checker, file, node, offsets) {
                    if module
                        && in_function
                        && let Some(decl) = declaration
                        && let Some(literal) = module_constant(checker, decl, file, statement)
                    {
                        reference["constant"] = literal;
                    }
                    references.push(reference);
                }
                continue;
            }
            // Keep source order without recursing on deeply nested expressions.
            let start = stack.len();
            let inside = in_function || is_function_like_declaration(node);
            node.for_each_child(|child| {
                stack.push((child, inside));
                false
            });
            stack[start..].reverse();
        }
    }
    references
}

fn resolve(
    checker: &mut Checker,
    file: Node,
    id: Node,
    offsets: &GoOffsets,
) -> Option<(Value, Option<Node>)> {
    let parent = id.parent();
    let symbol = if parent.kind() == SyntaxKind::ShorthandPropertyAssignment && parent.name() == id
    {
        // In {x}, the property symbol and the value of x are distinct.
        checker.get_shorthand_assignment_value_symbol(parent)
    } else {
        if parent.kind() == SyntaxKind::MetaProperty
            || is_identifier_name(id)
            || is_declaration_name(id)
            || is_label_name(id)
            || !is_expression_node(id)
        {
            return None;
        }
        checker.get_resolved_symbol_exported(id)
    };
    // An exported const can have a local marker pointing at the symbol
    // with its value declaration. This is distinct from following an alias.
    let symbol = checker.get_export_symbol_of_value_symbol_if_exported(symbol);
    let mut reference = super::identifier(file, id, offsets);
    reference["declaration"] = Value::Null;
    if symbol.is_some() {
        let sym = checker.sym(symbol);
        let decl = sym.value_declaration;
        if !sym.flags.intersects(SymbolFlags::ALIAS)
            && decl.is_some()
            && matches!(
                decl.kind(),
                SyntaxKind::Parameter | SyntaxKind::VariableDeclaration
            )
            && decl.name().kind() == SyntaxKind::Identifier
            && get_source_file_of_node(decl) == file
        {
            reference["declaration"] = super::identifier(file, decl.name(), offsets);
            return Some((reference, Some(decl)));
        }
    }
    Some((reference, None))
}

/// Only a preceding module statement can supply a literal. Never substitute
/// a variable's inferred or annotated type for an actual initializer.
fn module_constant(checker: &mut Checker, decl: Node, file: Node, owner: Node) -> Option<Value> {
    if decl.kind() != SyntaxKind::VariableDeclaration || !is_var_const(decl) {
        return None;
    }
    let statement = decl.parent().parent();
    if statement.kind() != SyntaxKind::VariableStatement
        || statement.parent() != file
        || statement.end() > owner.pos()
        || has_ambient_modifier(statement)
    {
        return None;
    }
    let init = decl.initializer();
    if init.is_nil() {
        return None;
    }
    match init.kind() {
        SyntaxKind::StringLiteral => super::string_literal(init.text()),
        SyntaxKind::TrueKeyword | SyntaxKind::FalseKeyword => {
            Some(json!({"boolean": init.kind() == SyntaxKind::TrueKeyword}))
        }
        SyntaxKind::NumericLiteral => {
            // Use tsc-rs's value of the literal itself, including radix
            // prefixes, separators, exponents and JS number rounding.
            let ty = checker.get_type_at_location(init);
            if ty.is_nil() || checker.ty(ty).flags != TypeFlags::NUMBER_LITERAL {
                return None;
            }
            let n = checker.get_number_literal_value(ty).0;
            (n.fract() == 0.0 && (0.0..=9_007_199_254_740_991.0).contains(&n))
                .then(|| json!({"number": n as u64}))
        }
        _ => None,
    }
}
