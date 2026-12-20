//! Bounded structural facts from the checked signature. A single unsupported
//! member invalidates the entire shape. Never infer a type from a display name.

use serde_json::{Value, json};
use ts_goport::frontend::prelude::{
    Checker, GoUnit, LanguageVariant, Node, ObjectFlags, SymbolFlags, SyntaxKind, TypeFlags,
    TypeId, get_source_file_of_node, go_string_bytes, go_unit_at, is_identifier_text,
    source_file_info,
};
use ts_goport::program;

const MAX_WIDTH: usize = 64;

struct Walk {
    active: Vec<TypeId>,
    nodes_left: usize,
    text_left: usize,
}

pub(super) fn describe(c: &mut Checker, ty: TypeId, optional_parameter: bool) -> Option<Value> {
    let mut walk = Walk {
        active: Vec::new(),
        nodes_left: 256,
        text_left: 16 * 1024,
    };
    let shape = walk.visit(c, ty, false, false)?;
    // An optional parameter is read as T | undefined. Do not silently
    // upgrade it to a required T if the checker did not supply that union.
    if optional_parameter && !shape["union"].as_array()?.iter().any(|v| v == "undefined") {
        return None;
    }
    Some(shape)
}

impl Walk {
    fn visit(
        &mut self,
        c: &mut Checker,
        ty: TypeId,
        field_optional: bool,
        in_array: bool,
    ) -> Option<Value> {
        if ty.is_nil() || self.active.len() >= 16 || self.active.contains(&ty) {
            return None;
        }
        // Charge repeated branches too. A short DAG can expand exponentially.
        self.nodes_left = self.nodes_left.checked_sub(1)?;
        self.active.push(ty);
        let value = self.node(c, ty, field_optional, in_array);
        self.active.pop();
        value
    }

    fn node(
        &mut self,
        c: &mut Checker,
        ty: TypeId,
        field_optional: bool,
        in_array: bool,
    ) -> Option<Value> {
        if let Some(name) = super::wire_type(c, ty) {
            return (name != "void" && !(in_array && c.is_array_type(ty)))
                .then_some(Value::String(name));
        }
        let flags = c.ty(ty).flags;
        if flags == TypeFlags::STRING_LITERAL && !in_array {
            let value = c.get_string_literal_value_ref(ty);
            self.text_left = self.text_left.checked_sub(value.len())?;
            let mut units = Vec::new();
            let mut pos = 0;
            while pos < value.len() {
                let (unit, size) = go_unit_at(value, pos);
                pos += size;
                match unit {
                    GoUnit::Char(ch) => units.extend_from_slice(ch.encode_utf16(&mut [0; 2])),
                    GoUnit::Surrogate(cp) => units.push(u16::try_from(cp).ok()?),
                    GoUnit::InvalidByte(_) => return None,
                }
            }
            return Some(json!({"string": units}));
        }
        if flags == TypeFlags::NUMBER_LITERAL && !in_array {
            let n = c.get_number_literal_value(ty).0;
            return (n.fract() == 0.0 && n.abs() < 9.0e15).then(|| json!({"integer": n as i64}));
        }
        if flags == TypeFlags::UNION && !in_array {
            return self.union(c, ty, field_optional);
        }
        if flags != TypeFlags::OBJECT || c.is_tuple_type(ty) {
            return None;
        }
        if c.is_array_type(ty) {
            if in_array {
                return None;
            }
            let elem = c.get_element_type_of_array_type(ty);
            let shape = self.visit(c, elem, false, true)?;
            return Some(json!({"array": shape, "readonly": c.is_readonly_array_type(ty)}));
        }
        self.object(c, ty, in_array)
    }

    fn union(&mut self, c: &mut Checker, ty: TypeId, field_optional: bool) -> Option<Value> {
        let types = c.ty(ty).types_list();
        if types.len() > MAX_WIDTH {
            return None;
        }
        let mut members = Vec::new();
        let mut absent = None;
        for &t in types.iter() {
            let kind = if t == c.get_null_type() {
                if field_optional {
                    return None;
                }
                "null"
            } else if t == c.get_undefined_type() {
                "undefined"
            } else {
                members.push(t);
                continue;
            };
            if absent.replace(kind).is_some() {
                return None;
            }
        }
        if members.is_empty() {
            return None;
        }
        // TypeScript flattens boolean into its two literal constituents in
        // larger unions. Neither true nor false alone means boolean.
        let mut values = if members.len() == 2
            && members.contains(&c.regular_true_type)
            && members.contains(&c.regular_false_type)
        {
            self.nodes_left = self.nodes_left.checked_sub(1)?;
            vec![json!("boolean")]
        } else {
            members
                .into_iter()
                .map(|t| self.visit(c, t, false, false))
                .collect::<Option<Vec<_>>>()?
        };
        if values.len() > 1
            && !values.iter().all(|v| v.get("string").is_some())
            && !values.iter().all(|v| v.get("integer").is_some())
            && !has_discriminant(&values)
        {
            return None;
        }
        if let Some(kind) = absent
            && !field_optional
        {
            self.nodes_left = self.nodes_left.checked_sub(1)?;
            values.push(json!(kind));
        }
        if values.len() == 1 {
            values.pop()
        } else {
            Some(json!({"union": values}))
        }
    }

    fn object(&mut self, c: &mut Checker, ty: TypeId, in_array: bool) -> Option<Value> {
        let flags = c.ty(ty).object_flags;
        let mapped = flags.intersects(ObjectFlags::MAPPED);
        let (owner, width) = if mapped {
            finite_record(c, ty)?
        } else {
            plain_record(c, ty)?
        };
        if width == 0
            || width > MAX_WIDTH
            || width > self.nodes_left
            || c.type_has_call_or_construct_signatures_exported(ty)
            || !c.get_index_infos_of_type_exported(ty).is_empty()
        {
            return None;
        }
        let properties = c.get_properties_of_type_exported(ty);
        if properties.len() != width {
            return None;
        }
        let mut fields = Vec::with_capacity(width);
        for prop in properties {
            let symbol = c.sym(prop);
            let name = symbol.name.as_str();
            if !symbol.flags.intersects(SymbolFlags::PROPERTY)
                || symbol
                    .flags
                    .intersects(SymbolFlags::ACCESSOR | SymbolFlags::METHOD)
                || symbol.name.is_internal()
                || name == "__proto__"
            {
                return None;
            }
            if mapped {
                let key = c.get_name_type_of_symbol(prop);
                if key.is_nil()
                    || c.ty(key).flags != TypeFlags::STRING_LITERAL
                    || !is_identifier_text(name, LanguageVariant::STANDARD)
                {
                    return None;
                }
            } else {
                let &[decl] = &*symbol.declarations else {
                    return None;
                };
                if decl.parent() != owner
                    || !matches!(
                        decl.kind(),
                        SyntaxKind::PropertySignature
                            | SyntaxKind::PropertyAssignment
                            | SyntaxKind::ShorthandPropertyAssignment
                    )
                    || decl.name().kind() != SyntaxKind::Identifier
                    || decl.name().text() != name
                {
                    return None;
                }
            }
            self.text_left = self.text_left.checked_sub(name.len())?;
            let name = String::from_utf8(go_string_bytes(name).into_owned()).ok()?;
            let optional = symbol.flags.intersects(SymbolFlags::OPTIONAL);
            if optional && in_array {
                return None;
            }
            // With exactOptionalPropertyTypes the checker has a distinct
            // "missing" sentinel. The optional bit carries that information.
            let field = c.get_non_missing_type_of_symbol_exported(prop);
            let shape = self.visit(c, field, optional, in_array)?;
            fields.push(json!({"name": name, "ty": shape, "optional": optional}));
        }
        Some(json!({"object": fields}))
    }
}

fn plain_record(c: &Checker, ty: TypeId) -> Option<(Node, usize)> {
    let t = c.ty(ty);
    if t.symbol.is_nil()
        || t.object_flags.intersects(
            ObjectFlags::CLASS
                | ObjectFlags::REFERENCE
                | ObjectFlags::INSTANTIATED
                | ObjectFlags::REVERSE_MAPPED,
        )
    {
        return None;
    }
    let &[decl] = &*c.sym(t.symbol).declarations else {
        return None;
    };
    let file = get_source_file_of_node(decl);
    if file.is_nil()
        || source_file_info(file).is_declaration_file
        || program::is_source_file_from_external_library(file)
    {
        return None;
    }
    let width = match decl.kind() {
        SyntaxKind::InterfaceDeclaration
            if decl.type_parameters().is_empty() && decl.heritage_clauses().is_nil() =>
        {
            decl.members().len()
        }
        SyntaxKind::TypeLiteral => decl.members().len(),
        SyntaxKind::ObjectLiteralExpression => decl.properties().len(),
        _ => return None,
    };
    Some((decl, width))
}

// Only the standard library's Record with a concrete finite set of plain
// string keys. Its mapped properties are synthetic and lack declarations.
fn finite_record(c: &mut Checker, ty: TypeId) -> Option<(Node, usize)> {
    let decl = c.ty(ty).as_mapped_type().declaration();
    let file = get_source_file_of_node(decl);
    if file.is_nil() || !program::is_source_file_default_library(&source_file_info(file).path) {
        return None;
    }
    let record = c.get_global_record_symbol();
    if record.is_nil()
        || !c.sym(record).declarations.contains(&decl.parent())
        || c.is_generic_mapped_type(ty)
    {
        return None;
    }
    let keys = c.get_constraint_type_from_mapped_type(ty);
    let keys = c.ty(keys);
    let width = if keys.flags == TypeFlags::STRING_LITERAL {
        1
    } else if keys.flags == TypeFlags::UNION
        && keys.types().len() <= MAX_WIDTH
        && keys
            .types()
            .iter()
            .all(|&k| c.ty(k).flags == TypeFlags::STRING_LITERAL)
    {
        keys.types().len()
    } else {
        return None;
    };
    Some((decl, width))
}

fn has_discriminant(values: &[Value]) -> bool {
    let Some(first) = values[0]["object"].as_array() else {
        return false;
    };
    first.iter().any(|field| {
        let kind = if field["ty"].get("string").is_some() {
            "string"
        } else {
            "integer"
        };
        let mut tags = Vec::new();
        values.iter().all(|v| {
            let Some(f) = v["object"]
                .as_array()
                .and_then(|fs| fs.iter().find(|f| f["name"] == field["name"]))
            else {
                return false;
            };
            let Some(lit) = f["ty"].get(kind) else {
                return false;
            };
            if f["optional"] != false || tags.contains(&lit) {
                return false;
            }
            tags.push(lit);
            true
        })
    })
}
