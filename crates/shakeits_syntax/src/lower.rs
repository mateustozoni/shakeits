//! Lower source syntax to the proof IR. Checked implementations also take
//! an independent path from the TypeScript compiler through `checked`.

mod checked;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    self, AssignmentOperator, AssignmentTarget, BindingPattern, Expression, ForStatementInit,
    PropertyKey, SimpleAssignmentTarget, Statement, TSSignature, TSType, TSTypeName,
    TSTypeOperatorOperator,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator, UpdateOperator};

use std::cell::RefCell;
use std::collections::HashMap;

use oxc_ast::Comment;

use crate::LineIndex;
use crate::contracts::ContractText;
use crate::ir::*;
use crate::names::{Bindings, builtin_value};
use crate::signatures::{Class, Literals, Local, References, Signature, Signatures};
use crate::sites::{Body, Callable};

type R<T> = Result<T, LowerError>;

fn err<T>(line: Line, message: impl Into<String>) -> R<T> {
    Err(LowerError {
        message: message.into(),
        line,
    })
}

/// A `type X = ...` or `interface X { ... }` declared at the top of the file.
pub(crate) enum TypeDef<'a> {
    Alias(&'a TSType<'a>),
    Interface(&'a ast::TSInterfaceDeclaration<'a>),
}

pub(crate) struct TypeEnv<'a> {
    pub defs: HashMap<String, TypeDef<'a>>,
    pub names: Bindings,
    pub locals: Option<&'a HashMap<u32, Local>>,
    pub references: Option<(&'a References, Literals)>,
}

/// Where a function body sits: at the top level, or in a class (DESIGN A29).
pub(crate) enum Site<'a> {
    Function(Option<&'a Signatures>),
    /// A static method: no `this`.
    Static,
    /// An instance method: `this` is an object parameter with the class's fields.
    Instance(Vec<(String, Ty)>),
    /// The constructor: it returns the object it builds, and `this` in its
    /// postconditions means that object.
    Ctor(Vec<(String, Ty)>),
}

const CTOR_RULE: &str = "a constructor may only contain `const`/`let` declarations and `this.field = value;` (one per field)";

/// What `this` means while lowering an expression.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ThisMode {
    Off,
    /// The object parameter named `this`.
    Param,
    /// The value being returned (constructor postconditions).
    Result,
}

pub(crate) struct MethodSite<'a> {
    name: &'a str,
    signature: Option<&'a Signature>,
}

pub(crate) fn lower_function<'a>(
    f: &Callable<'a>,
    contract: &ContractText,
    lines: &LineIndex,
    loops: &LoopCtx<'_>,
    types: &TypeEnv<'a>,
    site: &Site<'_>,
    method: Option<MethodSite<'_>>,
) -> R<Function> {
    let line = lines.line(f.span.start);
    let name = match (&method, &f.id) {
        (Some(m), _) => m.name.to_string(),
        (None, Some(id)) => id.name.to_string(),
        (None, None) => return err(line, "anonymous function"),
    };
    let (req_this, ens_this) = match site {
        Site::Instance(_) => (ThisMode::Param, ThisMode::Param),
        Site::Ctor(_) => (ThisMode::Off, ThisMode::Result),
        _ => (ThisMode::Off, ThisMode::Off),
    };
    if f.r#async || f.generator {
        return err(
            line,
            format!("`{name}`: async and generator functions are not supported yet"),
        );
    }

    let resolved = match (site, &f.id) {
        (Site::Function(Some(signatures)), Some(id)) => {
            let Some(sig) = signatures.functions.get(&id.span.start) else {
                return err(line, format!("missing checked signature for `{name}`"));
            };
            if sig.name != name || sig.span != (id.span.start..id.span.end) {
                return err(line, format!("checked signature does not match `{name}`"));
            }
            Some(sig)
        }
        _ => method.and_then(|m| m.signature),
    };
    if resolved.is_some_and(|s| s.parameters.len() != f.params.items.len()) {
        return err(
            line,
            format!("checked parameter count does not match `{name}`"),
        );
    }
    let mut params = Vec::new();
    if let Site::Instance(fields) = site {
        params.push(("this".to_string(), Ty::Object(fields.clone())));
    }
    for (index, p) in f.params.items.iter().enumerate() {
        if matches!(site, Site::Ctor(_)) && (p.accessibility.is_some() || p.readonly) {
            return err(
                line,
                format!(
                    "`{name}`: constructor parameter properties are not supported (declare the field and assign it)"
                ),
            );
        }
        let (pname, span) = match &p.pattern {
            BindingPattern::BindingIdentifier(b) => (b.name.to_string(), b.span.start..b.span.end),
            _ => {
                return err(
                    line,
                    format!("`{name}`: destructured parameters are not supported yet"),
                );
            }
        };
        if p.initializer.is_some() {
            return err(
                line,
                format!("`{name}`: default values for parameters are not supported"),
            );
        }
        let checked = if let Some(sig) = resolved {
            let param = &sig.parameters[index];
            if param.name != pname || param.span != span {
                return err(
                    line,
                    format!("checked parameter does not match `{name}.{pname}`"),
                );
            }
            param.ty.as_ref()
        } else {
            None
        };
        let jsdoc = contract
            .param_types
            .iter()
            .find(|(n, _)| *n == pname)
            .map(|(_, t)| t.as_str());
        // Never reinterpret an unsupported checker type by looking at
        // its name, an alias in the source file or a JSDoc comment.
        let ty = match (checked, &p.type_annotation, jsdoc) {
            (Some(ty), _, _) => ty.clone(),
            (None, _, _) if resolved.is_some() => {
                return err(
                    line,
                    format!("`{name}`: unsupported compiler type for parameter `{pname}`"),
                );
            }
            (None, Some(t), _) => {
                lower_type(&t.type_annotation, lines.line(t.span.start), types, 0)?
            }
            (None, None, Some(t)) => jsdoc_ty(t, line, &types.names, f.span.start)?,
            (None, None, None) => {
                return err(
                    line,
                    format!(
                        "`{name}`: parameter `{pname}` needs a type (`: number` in TS, `@param {{number}} {pname}` in JS)"
                    ),
                );
            }
        };
        let ty = if p.optional {
            make_union(vec![ty], 1, line)?
        } else {
            ty
        };
        params.push((pname, ty));
    }
    if f.params.rest.is_some() {
        return err(
            line,
            format!("`{name}`: rest parameters are not supported yet"),
        );
    }
    let ctor_ret = match site {
        Site::Ctor(fields) => Some(Ty::Object(fields.clone())),
        _ => None,
    };
    let resolved_ret = ctor_ret.or_else(|| resolved.and_then(|s| s.result.clone()));
    let ret = match (resolved_ret, &f.return_type, &contract.return_type) {
        (Some(t), _, _) => t,
        (None, _, _) if resolved.is_some() => {
            return err(line, format!("`{name}`: unsupported compiler return type"));
        }
        (None, Some(t), _) => lower_type(&t.type_annotation, lines.line(t.span.start), types, 0)?,
        (None, None, Some(t)) => jsdoc_ty(t, line, &types.names, f.span.start)?,
        (None, None, None) => {
            return err(
                line,
                format!("`{name}`: needs an explicit return type (`@returns {{...}}` in JS)"),
            );
        }
    };

    let requires = contract
        .requires
        .iter()
        .map(|(text, l)| lower_contract_expr(text, *l, false, req_this, types, f.span.start))
        .collect::<R<Vec<_>>>()?;
    let ensures = contract
        .ensures
        .iter()
        .map(|(text, l)| lower_contract_expr(text, *l, true, ens_this, types, f.span.start))
        .collect::<R<Vec<_>>>()?;

    if contract.decreases.len() > 1 {
        return err(
            contract.decreases[1].1,
            format!("`{name}` takes at most one `@decreases` measure"),
        );
    }
    let decreases = contract
        .decreases
        .first()
        .map(|(text, l)| {
            if text.is_empty() {
                err(*l, "`@decreases` needs an expression")
            } else {
                lower_contract_expr(text, *l, false, req_this, types, f.span.start)
            }
        })
        .transpose()?;

    let lower = Lower {
        lines,
        in_ensures: false,
        loops: Some(loops),
        annotations: RefCell::default(),
        types,
        origin: Origin::Body(f.span),
        this: if matches!(site, Site::Instance(_)) {
            ThisMode::Param
        } else {
            ThisMode::Off
        },
    };
    let mut body = match f.body {
        Body::Block(b) => match site {
            Site::Ctor(fields) => lower.ctor_body(&b.statements, fields, line),
            _ => lower.stmts(&b.statements),
        },
        Body::Expression(expr) => lower.expr(expr).map(|value| {
            vec![Stmt::Return {
                line: value.line,
                value: Some(value),
            }]
        }),
        Body::Ambient => err(line, "function has no body"),
    };
    // Keep the existing diagnostic for unsupported syntax. For every
    // accepted body, independently check the two runtime trees, including
    // operands, binding sites and control flow, before exposing its IR.
    if let Ok(reference) = &body
        && let Some(checked) = resolved.and_then(|sig| sig.body.as_ref())
    {
        compare_body(checked, &crate::body::project(&f.body), &name, lines, line)?;
        let compiled = checked::lower(&lower, checked, site, line)?;
        if reference != &compiled {
            return err(
                line,
                format!(
                    "compiler and proof parser disagree on the proof instructions for `{name}`"
                ),
            );
        }
        body = Ok(compiled);
    }

    Ok(Function {
        name,
        params,
        ret,
        requires,
        ensures,
        decreases,
        body,
        line,
        verify: contract.verify,
    })
}

fn compare_body(
    checked: &shakeits_body::Body,
    parsed: &shakeits_body::Body,
    name: &str,
    lines: &LineIndex,
    line: Line,
) -> R<()> {
    use shakeits_body::Body::Parsed;
    let (Parsed(expected), Parsed(actual)) = (checked, parsed) else {
        return err(
            line,
            format!("cannot confirm runtime syntax for the body of `{name}`"),
        );
    };
    if expected == actual && !actual.is_empty() {
        return Ok(());
    }
    let first = expected
        .iter()
        .zip(actual)
        .take_while(|(a, b)| a == b)
        .count();
    let line = actual.get(first).map_or(line, |step| lines.line(step.at));
    err(
        line,
        format!(
            "compiler and proof parser disagree on the body of `{name}` at syntax node {}",
            first + 1
        ),
    )
}

const UNSUPPORTED_TYPE: &str = "supported types are `number`, `boolean`, `string`, arrays `T[]` / `Array<T>` (readonly or not) of those or of immutable objects, `void`, immutable objects (type literals, or `type`/`interface` declared in this file) of those, `T | undefined` / `T | null`, string and integer literal unions, and discriminated unions of objects";

/// Bit 0 denotes `undefined`, bit 1 denotes `null`. Aliases and optional
/// members must undergo the same check as a union written in full.
pub(crate) fn make_union(members: Vec<Ty>, mut nulls: u8, line: Line) -> R<Ty> {
    let mut rest: Vec<Ty> = Vec::new();
    for m in members {
        match m {
            Ty::Optional(t) => {
                nulls |= 1;
                rest.push(*t);
            }
            Ty::Nullable(t) => {
                nulls |= 2;
                rest.push(*t);
            }
            m => rest.push(m),
        }
    }
    if nulls == 3 {
        return err(
            line,
            "a type with both `null` and `undefined` is not supported (choose `T | null` or `T | undefined`)",
        );
    }
    let inner = if rest.is_empty() {
        return err(
            line,
            "`undefined` / `null` alone is not a supported type (use `T | undefined`)",
        );
    } else if rest.len() == 1 {
        rest.pop().expect("one member")
    } else if rest.iter().all(|t| matches!(t, Ty::Lits(_))) {
        let mut lits: Vec<Lit> = Vec::new();
        for t in rest {
            let Ty::Lits(ls) = t else { unreachable!() };
            for l in ls {
                if !lits.contains(&l) {
                    lits.push(l);
                }
            }
        }
        let strs = lits.iter().filter(|l| matches!(l, Lit::Str(_))).count();
        if strs != 0 && strs != lits.len() {
            return err(line, "a literal union must be all strings or all integers");
        }
        Ty::Lits(lits)
    } else if rest.iter().all(|t| matches!(t, Ty::Object(_))) {
        discriminated(rest, line)?
    } else {
        return err(
            line,
            "unsupported union: only `T | undefined`, `T | null`, unions of string or integer literals, and discriminated unions of object types are supported",
        );
    };
    if matches!(inner, Ty::Void) {
        return err(line, "`void` cannot be part of a union");
    }
    Ok(match nulls {
        1 => Ty::Optional(Box::new(inner)),
        2 => Ty::Nullable(Box::new(inner)),
        _ => inner,
    })
}

/// Object types that all fix one field to a distinct single literal.
fn discriminated(objs: Vec<Ty>, line: Line) -> R<Ty> {
    let objs: Vec<Vec<(String, Ty)>> = objs
        .into_iter()
        .map(|t| match t {
            Ty::Object(fs) => fs,
            _ => unreachable!(),
        })
        .collect();
    let single = |fs: &Vec<(String, Ty)>, name: &str| -> Option<Lit> {
        match fs.iter().find(|(n, _)| n == name) {
            Some((_, Ty::Lits(ls))) if ls.len() == 1 => Some(ls[0].clone()),
            _ => None,
        }
    };
    let tag = objs[0].iter().map(|(n, _)| n.clone()).find(|n| {
        let lits: Vec<Option<Lit>> = objs.iter().map(|fs| single(fs, n)).collect();
        lits.iter().all(|l| l.is_some())
            && lits.iter().enumerate().all(|(i, l)| {
                !lits[..i].contains(l)
                    && matches!(
                        (l, lits[0].as_ref()),
                        (Some(Lit::Str(_)), Some(Lit::Str(_)))
                            | (Some(Lit::Int(_)), Some(Lit::Int(_)))
                    )
            })
    });
    let Some(tag) = tag else {
        return err(
            line,
            "a union of object types needs a discriminant: a field that has a different single literal type (`kind: \"circle\"`) in every member",
        );
    };
    let variants = objs
        .iter()
        .map(|fs| Variant {
            lit: single(fs, &tag).expect("checked above"),
            fields: fs.iter().filter(|(n, _)| *n != tag).cloned().collect(),
        })
        .collect();
    Ok(Ty::Union { tag, variants })
}

/// A string or integer literal type.
fn literal_type(l: &ast::TSLiteral<'_>, line: Line) -> R<Ty> {
    let int = |v: f64| -> R<Ty> {
        if v.fract() == 0.0 && v.abs() < 9.0e15 {
            Ok(Ty::Lits(vec![Lit::Int(v as i64)]))
        } else {
            err(line, "only integer number literal types are supported")
        }
    };
    match l {
        ast::TSLiteral::StringLiteral(s) => {
            Ok(Ty::Lits(vec![Lit::Str(s.value.encode_utf16().collect())]))
        }
        ast::TSLiteral::NumericLiteral(n) => int(n.value),
        ast::TSLiteral::UnaryExpression(u)
            if u.operator == UnaryOperator::UnaryNegation
                && matches!(&u.argument, Expression::NumericLiteral(_)) =>
        {
            let Expression::NumericLiteral(n) = &u.argument else {
                unreachable!()
            };
            int(-n.value)
        }
        _ => err(
            line,
            "only string and integer literal types are supported (not boolean, bigint or template literals)",
        ),
    }
}

/// Does a value of this type need its shape fixed by the declared type
/// (optional fields to fill in, literals to check)?
fn needs_ascription(t: &Ty) -> bool {
    match t {
        Ty::Optional(_) | Ty::Nullable(_) | Ty::Lits(_) | Ty::Union { .. } => true,
        Ty::Object(fs) => fs.iter().any(|(_, t)| needs_ascription(t)),
        _ => false,
    }
}

/// `T[]`, where `T` is a scalar or an object without arrays.
pub(crate) fn array_of(elem: Ty, line: Line) -> R<Ty> {
    fn has_array(t: &Ty) -> bool {
        match t {
            Ty::Array(_) => true,
            Ty::Object(fs) => fs.iter().any(|(_, t)| has_array(t)),
            _ => false,
        }
    }
    fn has_union(t: &Ty) -> bool {
        match t {
            Ty::Optional(_) | Ty::Nullable(_) | Ty::Lits(_) | Ty::Union { .. } => true,
            Ty::Object(fs) => fs.iter().any(|(_, t)| has_union(t)),
            _ => false,
        }
    }
    if has_union(&elem) {
        return err(
            line,
            "array elements cannot be optional, nullable, literal-union or discriminated-union types (use a plain `number`, `string`, ... or an object of those)",
        );
    }
    if elem == Ty::Void || has_array(&elem) {
        return err(
            line,
            "array elements must be `number`, `boolean`, `string` or objects of those (no arrays of arrays, no arrays inside array elements)",
        );
    }
    Ok(Ty::Array(Box::new(elem)))
}

fn lower_type<'a>(t: &TSType<'a>, line: Line, env: &TypeEnv<'a>, depth: u32) -> R<Ty> {
    if depth > 16 {
        return err(
            line,
            "type nesting is too deep (recursive types are not supported)",
        );
    }
    Ok(match t {
        TSType::TSNumberKeyword(_) => Ty::Number,
        TSType::TSBooleanKeyword(_) => Ty::Boolean,
        TSType::TSStringKeyword(_) => Ty::String,
        TSType::TSVoidKeyword(_) => Ty::Void,
        TSType::TSLiteralType(l) => literal_type(&l.literal, line)?,
        TSType::TSParenthesizedType(p) => {
            return lower_type(&p.type_annotation, line, env, depth + 1);
        }
        TSType::TSUnionType(u) => {
            let mut members = Vec::new();
            let mut nulls = 0u8;
            for m in &u.types {
                match m {
                    TSType::TSUndefinedKeyword(_) => nulls |= 1,
                    TSType::TSNullKeyword(_) => nulls |= 2,
                    m => members.push(lower_type(m, line, env, depth + 1)?),
                }
            }
            make_union(members, nulls, line)?
        }
        TSType::TSArrayType(a) => {
            array_of(lower_type(&a.element_type, line, env, depth + 1)?, line)?
        }
        // `readonly T[]` is the same type: parameters are never mutated.
        TSType::TSTypeOperatorType(op) if op.operator == TSTypeOperatorOperator::Readonly => {
            return lower_type(&op.type_annotation, line, env, depth + 1);
        }
        TSType::TSTypeLiteral(l) => Ty::Object(object_fields(&l.members, line, env, depth)?),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else {
                return err(line, UNSUPPORTED_TYPE);
            };
            let name = id.name.as_str();
            if name == "Readonly"
                && let Some(args) = &r.type_arguments
                && let [inner] = args.params.as_slice()
            {
                env.names.check_type(name, id.span.start, line)?;
                return lower_type(inner, line, env, depth + 1);
            }
            if (name == "Array" || name == "ReadonlyArray")
                && let Some(args) = &r.type_arguments
                && let [inner] = args.params.as_slice()
            {
                env.names.check_type(name, id.span.start, line)?;
                return array_of(lower_type(inner, line, env, depth + 1)?, line);
            }
            if r.type_arguments.is_some() {
                return err(line, format!("generic type `{name}<...>` is not supported"));
            }
            let def = env.defs.get(name);
            if def.is_some() {
                env.names.check_alias(name, id.span.start, line)?;
            }
            match def {
                Some(TypeDef::Alias(t)) => lower_type(t, line, env, depth + 1)?,
                Some(TypeDef::Interface(i)) => {
                    if !i.extends.is_empty() || i.type_parameters.is_some() {
                        return err(
                            line,
                            format!(
                                "interface `{name}` uses `extends` or generics, which are not supported"
                            ),
                        );
                    }
                    Ty::Object(object_fields(&i.body.body, line, env, depth)?)
                }
                None => {
                    return err(
                        line,
                        format!(
                            "unknown type `{name}` (only types declared in this file are supported)"
                        ),
                    );
                }
            }
        }
        _ => return err(line, UNSUPPORTED_TYPE),
    })
}

fn object_fields<'a>(
    members: &[TSSignature<'a>],
    line: Line,
    env: &TypeEnv<'a>,
    depth: u32,
) -> R<Vec<(String, Ty)>> {
    let mut fields: Vec<(String, Ty)> = Vec::new();
    for m in members {
        let TSSignature::TSPropertySignature(p) = m else {
            return err(
                line,
                "object types may only contain plain fields (no methods or index signatures)",
            );
        };
        let PropertyKey::StaticIdentifier(key) = &p.key else {
            return err(line, "object field names must be plain identifiers");
        };
        let name = key.name.to_string();
        if p.computed {
            return err(
                line,
                format!("field `{name}` is computed, which is not supported"),
            );
        }
        let Some(ann) = &p.type_annotation else {
            return err(line, format!("field `{name}` needs a type"));
        };
        let ty = lower_type(&ann.type_annotation, line, env, depth + 1)?;
        if ty == Ty::Void {
            return err(line, format!("field `{name}` cannot have type void"));
        }
        let ty = if p.optional {
            make_union(vec![ty], 1, line)?
        } else {
            ty
        };
        if fields.iter().any(|(n, _)| *n == name) {
            return err(line, format!("duplicate field `{name}`"));
        }
        fields.push((name, ty));
    }
    Ok(fields)
}

/// A JSDoc type string, for `.js` files. Objects are written inline:
/// `{x: number, y: string}`.
fn jsdoc_ty(t: &str, line: Line, names: &Bindings, at: u32) -> R<Ty> {
    let t = t.trim();
    let alts = split_union(t);
    if alts.len() > 1 {
        let mut members = Vec::new();
        let mut nulls = 0u8;
        for a in alts {
            match a.trim() {
                "undefined" => nulls |= 1,
                "null" => nulls |= 2,
                a => members.push(jsdoc_ty(a, line, names, at)?),
            }
        }
        return make_union(members, nulls, line);
    }
    if t.starts_with(['"', '\'']) {
        // Let the same parser decode escapes in JSDoc and TypeScript.
        let allocator = Allocator::default();
        let Ok(Expression::StringLiteral(lit)) =
            Parser::new(&allocator, t, SourceType::ts()).parse_expression()
        else {
            return err(line, "invalid JSDoc string literal type");
        };
        return Ok(Ty::Lits(vec![Lit::Str(lit.value.encode_utf16().collect())]));
    }
    if let Ok(n) = t.parse::<i64>() {
        return Ok(Ty::Lits(vec![Lit::Int(n)]));
    }
    if let Some(inner) = t.strip_prefix('{').and_then(|s| s.strip_suffix('}')) {
        let mut fields: Vec<(String, Ty)> = Vec::new();
        for part in split_top_level(inner) {
            let part = part.trim();
            if part.is_empty() {
                continue;
            }
            let Some((name, ty)) = part.split_once(':') else {
                return err(
                    line,
                    format!("JSDoc object field `{part}` needs `name: type`"),
                );
            };
            let name = name.trim();
            let (name, optional) = match name.strip_suffix('?') {
                Some(n) => (n.trim_end(), true),
                None => (name, false),
            };
            if name.is_empty()
                || !name
                    .chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '$')
            {
                return err(
                    line,
                    format!("JSDoc object field `{name}` is not a plain identifier"),
                );
            }
            let mut ty = jsdoc_ty(ty, line, names, at)?;
            if optional {
                ty = make_union(vec![ty], 1, line)?;
            }
            if ty == Ty::Void || fields.iter().any(|(n, _)| n == name) {
                return err(
                    line,
                    format!("bad or duplicate JSDoc object field `{name}`"),
                );
            }
            fields.push((name.to_string(), ty));
        }
        return Ok(Ty::Object(fields));
    }
    if let Some(rest) = t.strip_prefix("readonly ") {
        return jsdoc_ty(rest, line, names, at);
    }
    if let Some(inner) = t.strip_suffix("[]") {
        return array_of(jsdoc_ty(inner, line, names, at)?, line);
    }
    for head in ["Array<", "ReadonlyArray<"] {
        if let Some(inner) = t.strip_prefix(head).and_then(|r| r.strip_suffix('>')) {
            names.check_type(head.trim_end_matches('<'), at, line)?;
            return array_of(jsdoc_ty(inner, line, names, at)?, line);
        }
    }
    Ok(match t.replace(' ', "").as_str() {
        "number" => Ty::Number,
        "boolean" => Ty::Boolean,
        "string" => Ty::String,
        "void" | "undefined" => Ty::Void,
        other => return err(line, format!("JSDoc type `{other}` is not supported in v0")),
    })
}

/// Split at `|` that is not inside brackets or quotes.
fn split_union(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0i32, 0);
    let mut quote: Option<char> = None;
    for (i, c) in s.char_indices() {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '"' | '\'') => quote = Some(c),
            (None, '{' | '<' | '(' | '[') => depth += 1,
            (None, '}' | '>' | ')' | ']') => depth -= 1,
            (None, '|') if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}

/// Split at commas that are not inside `{}`, `<>` or `()`.
fn split_top_level(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0i32, 0);
    for (i, c) in s.char_indices() {
        match c {
            '{' | '<' | '(' | '[' => depth += 1,
            '}' | '>' | ')' | ']' => depth -= 1,
            ',' | ';' if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}

/// Contract expressions are parsed on their own with oxc's expression parser.
fn lower_contract_expr(
    text: &str,
    line: Line,
    in_ensures: bool,
    this: ThisMode,
    types: &TypeEnv<'_>,
    at: u32,
) -> R<Expr> {
    if text.is_empty() {
        return err(line, "empty contract clause");
    }
    let allocator = Allocator::default();
    let src = allocator.alloc_str(text);
    let expr = Parser::new(&allocator, src, SourceType::ts())
        .parse_expression()
        .map_err(|e| LowerError {
            message: format!(
                "cannot parse contract `{text}`: {}",
                e.first().map(|d| d.to_string()).unwrap_or_default()
            ),
            line,
        })?;
    // Every node of a contract reports the line of its tag.
    let lines = LineIndex { starts: vec![0] };
    let mut e = Lower {
        lines: &lines,
        in_ensures,
        loops: None,
        annotations: RefCell::default(),
        types,
        origin: Origin::Contract(at),
        this,
    }
    .expr(&expr)
    .map_err(|e| LowerError { line, ..e })?;
    set_line(&mut e, line);
    Ok(e)
}

fn set_line(e: &mut Expr, line: Line) {
    e.line = line;
    match &mut e.kind {
        ExprKind::Num(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Var(_)
        | ExprKind::Undef
        | ExprKind::Null
        | ExprKind::Result => {}
        ExprKind::OptField(a, _) | ExprKind::TypeIs(a, _) | ExprKind::Ascribe(a, _) => {
            set_line(a, line)
        }
        ExprKind::Coalesce(a, b) => {
            set_line(a, line);
            set_line(b, line);
        }
        ExprKind::Length(a)
        | ExprKind::IsInteger(a)
        | ExprKind::IsNaN(a)
        | ExprKind::IsFinite(a)
        | ExprKind::Unary(_, a)
        | ExprKind::Field(a, _) => set_line(a, line),
        ExprKind::Object(fields) => fields.iter_mut().for_each(|(_, a)| set_line(a, line)),
        ExprKind::ArrayLit(es, _) => es.iter_mut().for_each(|a| set_line(a, line)),
        ExprKind::ArrayFill(a, b) => {
            set_line(a, line);
            set_line(b, line);
        }
        ExprKind::Method(a, _, args) => {
            set_line(a, line);
            args.iter_mut().for_each(|a| set_line(a, line));
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
            set_line(a, line);
            set_line(b, line);
        }
        ExprKind::Math(_, args) => args.iter_mut().for_each(|a| set_line(a, line)),
        ExprKind::Cond(a, b, c) => {
            set_line(a, line);
            set_line(b, line);
            set_line(c, line);
        }
        ExprKind::Call(_, args) => args.iter_mut().for_each(|a| set_line(a, line)),
        ExprKind::Quant { lo, hi, body, .. } => {
            set_line(lo, line);
            set_line(hi, line);
            set_line(body, line);
        }
    }
}

/// A parsed contract has its own offsets. Never look up those offsets
/// in the original compiler program, even when the spelling agrees.
enum Origin {
    Body(Span),
    Contract(u32),
}

type LoopAnnotations = (Vec<Expr>, Option<Expr>);

struct Lower<'l, 'c, 't> {
    lines: &'l LineIndex,
    in_ensures: bool,
    loops: Option<&'l LoopCtx<'c>>,
    /// Parse loop contracts once. Each lowering attaches the same clauses
    /// at the original loop token, independently of traversal order.
    annotations: RefCell<HashMap<u32, LoopAnnotations>>,
    /// The file's type declarations, to read `const xs: T[] = []`.
    types: &'l TypeEnv<'t>,
    origin: Origin,
    /// What `this` means here (DESIGN A29).
    this: ThisMode,
}

/// What the lowering of loop statements needs to find their `@invariant`s.
pub(crate) struct LoopCtx<'l> {
    /// `.sts` contract blocks by the offset of the statement they precede.
    pub native: RefCell<&'l mut HashMap<u32, ContractText>>,
    pub comments: &'l [Comment],
    pub source: &'l str,
}

impl<'t> Lower<'_, '_, 't> {
    fn builtin(&self, name: &str, at: u32, line: Line) -> R<()> {
        let site = match self.origin {
            Origin::Body(_) => at,
            Origin::Contract(site) => site,
        };
        self.types.names.check_value(name, site, line)
    }

    fn reference(&self, id: &ast::IdentifierReference<'_>, line: Line) -> R<ExprKind> {
        if let Origin::Body(span) = self.origin
            && let Some((refs, literals)) = &self.types.references
        {
            return refs.resolve(
                (id.name.as_str(), id.span),
                span,
                &self.types.names,
                literals,
                line,
            );
        }
        Ok(ExprKind::Var(id.name.to_string()))
    }

    fn target(&self, id: &ast::IdentifierReference<'_>, line: Line) -> R<String> {
        match self.reference(id, line)? {
            ExprKind::Var(name) => Ok(name),
            _ => err(line, format!("cannot modify module constant `{}`", id.name)),
        }
    }

    fn line(&self, node: &impl GetSpan) -> Line {
        self.lines.line(node.span().start)
    }

    fn stmts(&self, stmts: &[Statement<'t>]) -> R<Vec<Stmt>> {
        let mut out = Vec::new();
        for s in stmts {
            self.stmt(s, &mut out)?;
        }
        Ok(out)
    }

    /// A constructor body: `const`/`let` declarations and `this.f = e;`, one
    /// assignment per field. It is lowered to a function that returns the
    /// object (DESIGN A29).
    fn ctor_body(
        &self,
        stmts: &[Statement<'t>],
        fields: &[(String, Ty)],
        line: Line,
    ) -> R<Vec<Stmt>> {
        let mut out = Vec::new();
        let mut assigned = Vec::new();
        for s in stmts {
            let sline = self.line(s);
            match s {
                Statement::VariableDeclaration(v) => self.var_decl(v, sline, &mut out)?,
                Statement::ExpressionStatement(es) => {
                    let Expression::AssignmentExpression(a) = &es.expression else {
                        return err(sline, CTOR_RULE);
                    };
                    let AssignmentTarget::StaticMemberExpression(m) = &a.left else {
                        return err(sline, CTOR_RULE);
                    };
                    if a.operator != AssignmentOperator::Assign
                        || !matches!(m.object, Expression::ThisExpression(_))
                    {
                        return err(sline, CTOR_RULE);
                    }
                    let fname = m.property.name.to_string();
                    if !fields.iter().any(|(n, _)| *n == fname) {
                        return err(sline, format!("`this.{fname}` is not a declared field"));
                    }
                    if assigned.contains(&fname) {
                        return err(sline, format!("`this.{fname}` is assigned twice"));
                    }
                    // A later declaration may pop a local array. Evaluate
                    // this expression now, before that mutation takes place.
                    assigned.push(fname.clone());
                    out.push(Stmt::InitField {
                        name: fname,
                        value: self.expr(&a.right)?,
                        line: sline,
                    });
                }
                _ => return err(sline, CTOR_RULE),
            }
        }
        for (n, _) in fields {
            if !assigned.contains(n) {
                return err(line, format!("the constructor never assigns `this.{n}`"));
            }
        }
        out.push(Stmt::ReturnThis { line });
        Ok(out)
    }

    fn block(&self, s: &Statement<'t>) -> R<Vec<Stmt>> {
        match s {
            Statement::BlockStatement(b) => self.scoped_stmts(&b.body),
            other => self.stmts(std::slice::from_ref(other)),
        }
    }

    fn scoped_stmts(&self, stmts: &[Statement<'t>]) -> R<Vec<Stmt>> {
        let mut body = self.stmts(stmts)?;
        let mut locals = Vec::new();
        for stmt in stmts {
            if let Statement::VariableDeclaration(decl) = stmt {
                block_bindings(decl, &mut locals);
            }
        }
        if !locals.is_empty() && !matches!(body.last(), Some(Stmt::Return { .. })) {
            // A switch case consumes its trailing break. Keep that marker
            // last, and release the case's bindings before falling through
            // to the code after the switch.
            let end = body.len() - usize::from(matches!(body.last(), Some(Stmt::Break { .. })));
            body.insert(end, Stmt::EndScope(locals));
        }
        Ok(body)
    }

    fn stmt(&self, s: &Statement<'t>, out: &mut Vec<Stmt>) -> R<()> {
        let line = self.line(s);
        match s {
            Statement::BlockStatement(b) => out.extend(self.scoped_stmts(&b.body)?),
            Statement::EmptyStatement(_) => {}
            Statement::VariableDeclaration(v) => self.var_decl(v, line, out)?,
            Statement::ReturnStatement(r) => {
                let value = r.argument.as_ref().map(|e| self.expr(e)).transpose()?;
                out.push(Stmt::Return { value, line });
            }
            Statement::IfStatement(i) => out.push(Stmt::If {
                cond: self.expr(&i.test)?,
                then: self.block(&i.consequent)?,
                els: match &i.alternate {
                    Some(a) => self.block(a)?,
                    None => Vec::new(),
                },
                line,
            }),
            Statement::ExpressionStatement(e) => self.expr_stmt(&e.expression, line, out)?,
            Statement::SwitchStatement(sw) => self.switch(sw, line, out)?,
            Statement::WhileStatement(w) => {
                let (invariants, decreases) = self.loop_clauses(w.span.start, line)?;
                out.push(Stmt::While {
                    cond: self.expr(&w.test)?,
                    invariants,
                    decreases,
                    body: self.block(&w.body)?,
                    step: Vec::new(),
                    line,
                });
            }
            Statement::ForStatement(f) => {
                let (invariants, decreases) = self.loop_clauses(f.span.start, line)?;
                let mut bindings = Vec::new();
                match &f.init {
                    None => {}
                    Some(ForStatementInit::VariableDeclaration(v)) => {
                        self.var_decl(v, line, out)?;
                        block_bindings(v, &mut bindings);
                    }
                    Some(init) => match init.as_expression() {
                        Some(e) => self.expr_stmt(e, line, out)?,
                        None => return err(line, "unsupported for-loop initialiser"),
                    },
                }
                let Some(test) = &f.test else {
                    return err(line, "a for loop needs a condition");
                };
                let body = self.block(&f.body)?;
                let mut step = Vec::new();
                if let Some(u) = &f.update {
                    self.expr_stmt(u, line, &mut step)?;
                }
                out.push(Stmt::While {
                    cond: self.expr(test)?,
                    invariants,
                    decreases,
                    body,
                    step,
                    line,
                });
                if !bindings.is_empty() {
                    out.push(Stmt::EndScope(bindings));
                }
            }
            Statement::DoWhileStatement(_)
            | Statement::ForOfStatement(_)
            | Statement::ForInStatement(_) => {
                return err(
                    line,
                    "only `while` and `for (init; cond; update)` loops are supported",
                );
            }
            Statement::BreakStatement(b) => {
                if b.label.is_some() {
                    return err(line, "labelled `break` is not supported");
                }
                out.push(Stmt::Break { line });
            }
            Statement::ContinueStatement(c) => {
                if c.label.is_some() {
                    return err(line, "labelled `continue` is not supported");
                }
                out.push(Stmt::Continue { line });
            }
            _ => return err(line, "statement not supported in v0"),
        }
        Ok(())
    }

    fn var_decl(&self, v: &ast::VariableDeclaration<'t>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
        for d in &v.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else {
                return err(line, "destructuring is not supported yet");
            };
            let name = id.name.to_string();
            let annotation = if let Some(locals) = self.types.locals {
                if !matches!(
                    v.kind,
                    ast::VariableDeclarationKind::Let | ast::VariableDeclarationKind::Const
                ) {
                    return err(line, "typed local declarations must use `let` or `const`");
                }
                let Some(local) = locals.get(&id.span.start) else {
                    return err(line, format!("missing checked local variable `{name}`"));
                };
                let binding = &local.binding;
                if binding.name != name
                    || binding.span != (id.span.start..id.span.end)
                    || (d.type_annotation.is_some() && !local.annotated)
                {
                    return err(
                        line,
                        format!("checked local variable does not match `{name}`"),
                    );
                }
                if local.annotated {
                    let Some(ty) = &binding.ty else {
                        return err(
                            line,
                            format!("unsupported compiler type for local variable `{name}`"),
                        );
                    };
                    Some(ty.clone())
                } else {
                    // Infer unannotated values by evaluating the initializer.
                    // Neither a narrowed literal nor an evolving array is a
                    // new proof assumption about a local.
                    None
                }
            } else {
                d.type_annotation
                    .as_ref()
                    .map(|ann| lower_type(&ann.type_annotation, line, self.types, 0))
                    .transpose()?
            };
            let declared = annotation.as_ref().filter(|ty| needs_ascription(ty));
            let Some(init) = &d.init else {
                // `let x: number | undefined;` starts out `undefined`.
                if let Some(ty) = declared
                    && matches!(ty, Ty::Optional(_))
                {
                    out.push(Stmt::Let {
                        name,
                        init: Expr {
                            kind: ExprKind::Ascribe(
                                Box::new(Expr {
                                    kind: ExprKind::Undef,
                                    line,
                                }),
                                ty.clone(),
                            ),
                            line,
                        },
                        line,
                    });
                    continue;
                }
                return err(
                    line,
                    format!("`{name}` must be initialised where it is declared"),
                );
            };
            if let Some((arr, "pop")) = self.array_method(init)
                && matches!(init, Expression::CallExpression(c) if c.arguments.is_empty())
            {
                out.push(Stmt::Pop {
                    name: self.target(arr, line)?,
                    bind: Some(name),
                    line,
                });
                continue;
            }
            let mut init_expr = self.expr(init)?;
            // `const xs: T[] = []`: the annotation gives the empty array its type.
            if let (Some(ann), ExprKind::ArrayLit(es, ty @ None)) =
                (&annotation, &mut init_expr.kind)
                && es.is_empty()
            {
                *ty = Some(ann.clone());
            }
            if let Some(ty) = declared {
                init_expr = Expr {
                    kind: ExprKind::Ascribe(Box::new(init_expr), ty.clone()),
                    line,
                };
            }
            out.push(Stmt::Let {
                name,
                init: init_expr,
                line,
            });
        }
        Ok(())
    }

    /// `switch (e) { case a: ...; break; default: ... }` as an if/else chain.
    /// Every case must end in `break` or `return` (no fallthrough, except
    /// several `case` labels sharing one body), and `default` must be last.
    fn switch(&self, sw: &ast::SwitchStatement<'t>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
        // Not a valid JS identifier, so a source variable cannot read it.
        let name = format!("#switch${}", sw.span.start);
        out.push(Stmt::Let {
            name: name.clone(),
            init: self.expr(&sw.discriminant)?,
            line,
        });
        let var = || Expr {
            kind: ExprKind::Var(name.clone()),
            line,
        };
        // (tests, body); `None` tests is `default`.
        let mut groups: Vec<(Option<Vec<Expr>>, Vec<Stmt>)> = Vec::new();
        let mut pending: Vec<Expr> = Vec::new();
        let mut pending_default = false;
        let n = sw.cases.len();
        for (k, c) in sw.cases.iter().enumerate() {
            match &c.test {
                Some(t) => pending.push(Expr {
                    kind: ExprKind::Binary(BinOp::Eq, Box::new(var()), Box::new(self.expr(t)?)),
                    line: self.line(c),
                }),
                None => pending_default = true,
            }
            if c.consequent.is_empty() && k + 1 < n {
                continue;
            }
            let mut body = self.scoped_stmts(&c.consequent)?;
            let ends_in_break = matches!(body.last(), Some(Stmt::Break { .. }));
            if ends_in_break {
                body.pop();
            }
            let ends = ends_in_break || matches!(body.last(), Some(Stmt::Return { .. }));
            if !ends && k + 1 < n {
                return err(
                    self.line(c),
                    "a `case` must end with `break` or `return`: fallthrough is not supported",
                );
            }
            if has_free_break(&body) {
                return err(
                    self.line(c),
                    "`break` inside a `case` is only supported as its last statement",
                );
            }
            if pending_default && (k + 1 < n || !pending.is_empty()) {
                if k + 1 < n {
                    return err(
                        self.line(c),
                        "`default` must be the last case of a `switch`",
                    );
                }
                return err(
                    self.line(c),
                    "`default` cannot share a body with other `case` labels",
                );
            }
            let tests = if pending_default {
                None
            } else {
                Some(std::mem::take(&mut pending))
            };
            pending_default = false;
            groups.push((tests, body));
        }
        let mut chain: Vec<Stmt> = Vec::new();
        for (tests, body) in groups.into_iter().rev() {
            match tests {
                None => chain = body,
                Some(tests) => {
                    let cond = tests
                        .into_iter()
                        .reduce(|a, b| Expr {
                            line,
                            kind: ExprKind::Binary(BinOp::Or, Box::new(a), Box::new(b)),
                        })
                        .expect("a case has a test");
                    chain = vec![Stmt::If {
                        cond,
                        then: body,
                        els: chain,
                        line,
                    }];
                }
            }
        }
        out.extend(chain);
        out.push(Stmt::EndScope(vec![name]));
        Ok(())
    }

    /// `xs.push(..)` / `xs.pop()`: the array's name and the method.
    fn array_method<'a>(
        &self,
        e: &'a Expression<'t>,
    ) -> Option<(&'a ast::IdentifierReference<'t>, &'static str)> {
        let Expression::CallExpression(c) = e else {
            return None;
        };
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return None;
        };
        let Expression::Identifier(id) = &m.object else {
            return None;
        };
        let method = match m.property.name.as_str() {
            "push" => "push",
            "pop" => "pop",
            _ => return None,
        };
        Some((id, method))
    }

    /// `x = e`, `x += e`, `x++`, `xs[i] = e`, `xs.push(e)`, `xs.pop()`,
    /// `console.assert(e)`.
    fn expr_stmt(&self, e: &Expression<'t>, line: Line, out: &mut Vec<Stmt>) -> R<()> {
        let var = |name: &str| Expr {
            kind: ExprKind::Var(name.to_string()),
            line,
        };
        match e {
            Expression::AssignmentExpression(a) => {
                if let AssignmentTarget::ComputedMemberExpression(m) = &a.left
                    && let Expression::Identifier(id) = &m.object
                {
                    let name = self.target(id, line)?;
                    let index = self.expr(&m.expression)?;
                    let rhs = self.expr(&a.right)?;
                    let value = match a.operator {
                        AssignmentOperator::Assign => rhs,
                        op => {
                            let bop = match op {
                                AssignmentOperator::Addition => BinOp::Add,
                                AssignmentOperator::Subtraction => BinOp::Sub,
                                AssignmentOperator::Multiplication => BinOp::Mul,
                                AssignmentOperator::Division => BinOp::Div,
                                _ => return err(line, "this compound assignment is not supported"),
                            };
                            let cur = Expr {
                                kind: ExprKind::Index(
                                    Box::new(var(&name)),
                                    Box::new(index.clone()),
                                ),
                                line,
                            };
                            Expr {
                                kind: ExprKind::Binary(bop, Box::new(cur), Box::new(rhs)),
                                line,
                            }
                        }
                    };
                    out.push(Stmt::Store {
                        name,
                        index,
                        value,
                        line,
                    });
                    return Ok(());
                }
                let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else {
                    return err(
                        line,
                        "only assignment to local variables and `xs[i] = v` on local arrays is supported: object fields are immutable (build a new object instead of assigning a field)",
                    );
                };
                let name = self.target(id, line)?;
                let rhs = self.expr(&a.right)?;
                let op = match a.operator {
                    AssignmentOperator::Assign => None,
                    AssignmentOperator::Addition => Some(BinOp::Add),
                    AssignmentOperator::Subtraction => Some(BinOp::Sub),
                    AssignmentOperator::Multiplication => Some(BinOp::Mul),
                    AssignmentOperator::Division => Some(BinOp::Div),
                    AssignmentOperator::Remainder => Some(BinOp::Rem),
                    _ => return err(line, "this compound assignment is not supported"),
                };
                let value = match op {
                    None => rhs,
                    Some(op) => Expr {
                        kind: ExprKind::Binary(op, Box::new(var(&name)), Box::new(rhs)),
                        line,
                    },
                };
                out.push(Stmt::Assign { name, value, line });
            }
            Expression::UpdateExpression(u) => {
                let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument else {
                    return err(
                        line,
                        "`++`/`--` only on local variables (object fields cannot be mutated)",
                    );
                };
                let name = self.target(id, line)?;
                let op = match u.operator {
                    UpdateOperator::Increment => BinOp::Add,
                    UpdateOperator::Decrement => BinOp::Sub,
                };
                let one = Expr {
                    kind: ExprKind::Num(1.0),
                    line,
                };
                out.push(Stmt::Assign {
                    value: Expr {
                        kind: ExprKind::Binary(op, Box::new(var(&name)), Box::new(one)),
                        line,
                    },
                    name,
                    line,
                });
            }
            Expression::CallExpression(c) if let Some((id, method)) = self.array_method(e) => {
                let name = self.target(id, line)?;
                match (method, c.arguments.as_slice()) {
                    ("push", [arg]) => {
                        let Some(arg) = arg.as_expression() else {
                            return err(line, "spread arguments are not supported");
                        };
                        out.push(Stmt::Push {
                            name,
                            value: self.expr(arg)?,
                            line,
                        });
                    }
                    ("pop", []) => out.push(Stmt::Pop {
                        name,
                        bind: None,
                        line,
                    }),
                    ("push", _) => {
                        return err(line, "`push` takes exactly one argument here");
                    }
                    _ => return err(line, "`pop` takes no arguments"),
                }
            }
            Expression::CallExpression(c) if is_member(&c.callee, "console", "assert") => {
                self.builtin("console", c.span.start, line)?;
                let [arg] = c.arguments.as_slice() else {
                    return err(line, "console.assert takes exactly one argument here");
                };
                let Some(arg) = arg.as_expression() else {
                    return err(line, "spread arguments are not supported");
                };
                out.push(Stmt::Assert {
                    cond: self.expr(arg)?,
                    line,
                });
            }
            _ => {
                return err(
                    line,
                    "only assignments, `++`/`--` and console.assert(...) are supported as expression statements",
                );
            }
        }
        Ok(())
    }

    /// The `@invariant` clauses written above the loop starting at `start`.
    fn loop_clauses(&self, start: u32, line: Line) -> R<(Vec<Expr>, Option<Expr>)> {
        let Some(ctx) = self.loops else {
            return err(line, "loops are not allowed here");
        };
        let native = ctx.native.borrow_mut().remove(&start).unwrap_or_default();
        let mut clauses = native.invariants;
        let mut decreases = native.decreases;
        let (inv, dec) =
            crate::contracts::loop_clauses_before(ctx.source, ctx.comments, start, |o| {
                self.lines.line(o)
            });
        clauses.extend(inv);
        decreases.extend(dec);
        if decreases.len() > 1 {
            return err(
                decreases[1].1,
                "a loop takes at most one `@decreases` measure",
            );
        }
        let invariants = clauses
            .iter()
            .map(|(text, l)| lower_contract_expr(text, *l, false, self.this, self.types, start))
            .collect::<R<Vec<_>>>()?;
        let decreases = decreases
            .first()
            .map(|(text, l)| {
                if text.is_empty() {
                    err(*l, "`@decreases` needs an expression")
                } else {
                    lower_contract_expr(text, *l, false, self.this, self.types, start)
                }
            })
            .transpose()?;
        if self.types.references.is_some() {
            self.annotations
                .borrow_mut()
                .insert(start, (invariants.clone(), decreases.clone()));
        }
        Ok((invariants, decreases))
    }

    /// `forall(lo, hi, k => body)` and `exists(lo, hi, k => body)`.
    fn quantifier(&self, forall: bool, args: &[ast::Argument<'t>], line: Line) -> R<Expr> {
        let name = if forall { "forall" } else { "exists" };
        let usage = format!("{name}(lo, hi, k => condition)");
        let [lo, hi, f] = args else {
            return err(line, format!("{name} takes three arguments: {usage}"));
        };
        let (Some(lo), Some(hi), Some(Expression::ArrowFunctionExpression(f))) =
            (lo.as_expression(), hi.as_expression(), f.as_expression())
        else {
            return err(line, format!("expected {usage}"));
        };
        let var = match f.params.items.as_slice() {
            [p] if !f.r#async && p.initializer.is_none() && f.params.rest.is_none() => {
                match &p.pattern {
                    BindingPattern::BindingIdentifier(b) => b.name.to_string(),
                    _ => return err(line, format!("expected {usage}")),
                }
            }
            [_] => return err(line, format!("expected {usage}")),
            _ => return err(line, format!("the function in {name} takes one parameter")),
        };
        if var == "result" || builtin_value(&var) {
            return err(
                line,
                format!("`{var}` is reserved in a {name} binder; use another parameter name"),
            );
        }
        let body = match f.body.as_expression() {
            Some(e) => self.expr(e)?,
            None => {
                return err(
                    line,
                    format!("the function in {name} must be `k => expression`"),
                );
            }
        };
        Ok(Expr {
            kind: ExprKind::Quant {
                forall,
                var,
                lo: Box::new(self.expr(lo)?),
                hi: Box::new(self.expr(hi)?),
                body: Box::new(body),
            },
            line,
        })
    }

    /// `` `a${x}b` `` is `"a" + String(x) + "b"`: a string part is itself, an
    /// integer is converted exactly (DESIGN A27), anything else is an error.
    fn template(&self, t: &ast::TemplateLiteral<'t>, line: Line) -> R<Expr> {
        let lit = |s: Vec<u16>| Expr {
            kind: ExprKind::Str(s),
            line,
        };
        let mut acc: Option<Expr> = None;
        let push = |acc: &mut Option<Expr>, e: Expr| {
            *acc = Some(match acc.take() {
                None => e,
                Some(a) => Expr {
                    kind: ExprKind::Binary(BinOp::Add, Box::new(a), Box::new(e)),
                    line,
                },
            });
        };
        for (i, q) in t.quasis.iter().enumerate() {
            let Some(cooked) = &q.value.cooked else {
                return err(line, "invalid escape in template literal");
            };
            if !cooked.is_empty() || i == 0 {
                push(&mut acc, lit(cooked.encode_utf16().collect()));
            }
            if let Some(e) = t.expressions.get(i) {
                // A string part is itself; an integer is converted (A27).
                let part = self.expr(e)?;
                let part_line = part.line;
                push(
                    &mut acc,
                    Expr {
                        kind: ExprKind::Method(Box::new(part), "$toString".into(), Vec::new()),
                        line: part_line,
                    },
                );
            }
        }
        Ok(acc.unwrap_or_else(|| lit(Vec::new())))
    }

    /// `new Array(n).fill(v)` / `Array(n).fill(v)`.
    fn array_fill(&self, c: &ast::CallExpression<'t>, line: Line) -> R<Option<Expr>> {
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return Ok(None);
        };
        if m.property.name != "fill" {
            return Ok(None);
        }
        let ctor_args = match &m.object {
            Expression::NewExpression(n) if matches!(&n.callee, Expression::Identifier(id) if id.name == "Array") => {
                &n.arguments
            }
            Expression::CallExpression(k) if matches!(&k.callee, Expression::Identifier(id) if id.name == "Array") => {
                &k.arguments
            }
            _ => return Ok(None),
        };
        self.builtin("Array", c.span.start, line)?;
        let ([len], [val]) = (ctor_args.as_slice(), c.arguments.as_slice()) else {
            return err(
                line,
                "write `new Array(n).fill(v)` with exactly one argument each",
            );
        };
        let (Some(len), Some(val)) = (len.as_expression(), val.as_expression()) else {
            return err(line, "spread arguments are not supported");
        };
        Ok(Some(Expr {
            kind: ExprKind::ArrayFill(Box::new(self.expr(len)?), Box::new(self.expr(val)?)),
            line,
        }))
    }

    /// In `a?.b.c`, an absent `a` skips both links. A present `a` still
    /// requires `a.b` to be present. Parentheses start a separate chain.
    fn chain(&self, e: &ast::ChainElement<'t>, line: Line) -> R<Expr> {
        let ast::ChainElement::StaticMemberExpression(m) = e else {
            return err(
                line,
                "optional chaining is only supported on field access (`p?.x`), not on calls or `[i]`",
            );
        };
        let mut links = vec![(m.property.name.to_string(), m.optional)];
        let mut base = &m.object;
        while let Expression::StaticMemberExpression(inner) = base {
            links.push((inner.property.name.to_string(), inner.optional));
            base = &inner.object;
        }
        links.reverse();
        Ok(Expr {
            kind: ExprKind::OptField(Box::new(self.expr(base)?), links),
            line,
        })
    }

    fn expr(&self, e: &Expression<'t>) -> R<Expr> {
        let line = self.line(e);
        let b = |x: Expr| Box::new(x);
        let kind = match e {
            Expression::NumericLiteral(n) => ExprKind::Num(n.value),
            Expression::BooleanLiteral(v) => ExprKind::Bool(v.value),
            Expression::StringLiteral(s) => ExprKind::Str(s.value.encode_utf16().collect()),
            Expression::TemplateLiteral(t) => return self.template(t, line),
            Expression::ArrayExpression(a) => {
                let mut elems = Vec::new();
                for el in &a.elements {
                    match el.as_expression() {
                        Some(e) => elems.push(self.expr(e)?),
                        None => {
                            return err(
                                line,
                                "spread and holes in array literals are not supported",
                            );
                        }
                    }
                }
                ExprKind::ArrayLit(elems, None)
            }
            Expression::ObjectExpression(o) => {
                let mut fields: Vec<(String, Expr)> = Vec::new();
                for p in &o.properties {
                    let ast::ObjectPropertyKind::ObjectProperty(p) = p else {
                        return err(line, "object spread is not supported");
                    };
                    if p.kind != ast::PropertyKind::Init || p.method || p.computed {
                        return err(
                            line,
                            "object literals may only contain `name: value` fields",
                        );
                    }
                    let PropertyKey::StaticIdentifier(key) = &p.key else {
                        return err(line, "object field names must be plain identifiers");
                    };
                    let name = key.name.to_string();
                    if fields.iter().any(|(n, _)| *n == name) {
                        return err(line, format!("duplicate field `{name}`"));
                    }
                    fields.push((name, self.expr(&p.value)?));
                }
                ExprKind::Object(fields)
            }
            Expression::Identifier(id) => {
                if matches!(id.name.as_str(), "undefined" | "NaN" | "Infinity") {
                    self.builtin(id.name.as_str(), id.span.start, line)?;
                }
                if self.in_ensures && id.name == "result" {
                    ExprKind::Result
                } else if id.name == "undefined" {
                    ExprKind::Undef
                } else if id.name == "NaN" {
                    ExprKind::Num(f64::NAN)
                } else if id.name == "Infinity" {
                    ExprKind::Num(f64::INFINITY)
                } else {
                    self.reference(id, line)?
                }
            }
            Expression::ThisExpression(_) => match self.this {
                ThisMode::Param => ExprKind::Var("this".into()),
                ThisMode::Result => ExprKind::Result,
                ThisMode::Off => {
                    return err(
                        line,
                        "`this` is only supported in instance methods (and in constructor postconditions)",
                    );
                }
            },
            Expression::NullLiteral(_) => ExprKind::Null,
            Expression::ParenthesizedExpression(p) => return self.expr(&p.expression),
            Expression::ChainExpression(c) => return self.chain(&c.expression, line),
            // `xs[i]!` is fine: the bounds obligation on `xs[i]` proves it is defined.
            Expression::TSNonNullExpression(n)
                if matches!(n.expression, Expression::ComputedMemberExpression(_)) =>
            {
                return self.expr(&n.expression);
            }
            Expression::TSAsExpression(_) | Expression::TSNonNullExpression(_) => {
                return err(
                    line,
                    "type assertions are not supported (they would be trusted, not checked)",
                );
            }
            Expression::StaticMemberExpression(m) if m.property.name == "length" && !m.optional => {
                ExprKind::Length(b(self.expr(&m.object)?))
            }
            Expression::StaticMemberExpression(m) if !m.optional => {
                ExprKind::Field(b(self.expr(&m.object)?), m.property.name.to_string())
            }
            Expression::ComputedMemberExpression(m) if !m.optional => {
                ExprKind::Index(b(self.expr(&m.object)?), b(self.expr(&m.expression)?))
            }
            Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::UnaryNegation => {
                    ExprKind::Unary(UnOp::Neg, b(self.expr(&u.argument)?))
                }
                UnaryOperator::LogicalNot => ExprKind::Unary(UnOp::Not, b(self.expr(&u.argument)?)),
                op => {
                    return err(
                        line,
                        format!("unary operator `{}` not supported", op.as_str()),
                    );
                }
            },
            Expression::BinaryExpression(x) => {
                let op = match x.operator {
                    BinaryOperator::Addition => BinOp::Add,
                    BinaryOperator::Subtraction => BinOp::Sub,
                    BinaryOperator::Multiplication => BinOp::Mul,
                    BinaryOperator::Division => BinOp::Div,
                    BinaryOperator::Remainder => BinOp::Rem,
                    BinaryOperator::StrictEquality => BinOp::Eq,
                    BinaryOperator::StrictInequality => BinOp::Ne,
                    BinaryOperator::LessThan => BinOp::Lt,
                    BinaryOperator::LessEqualThan => BinOp::Le,
                    BinaryOperator::GreaterThan => BinOp::Gt,
                    BinaryOperator::GreaterEqualThan => BinOp::Ge,
                    // `x == null` / `x != null` is the usual "is absent" test.
                    BinaryOperator::Equality | BinaryOperator::Inequality
                        if is_nullish(&x.left) || is_nullish(&x.right) =>
                    {
                        // Lower both sides so shadowing checks also apply to `undefined`.
                        let left = self.expr(&x.left)?;
                        let right = self.expr(&x.right)?;
                        let arg = if is_nullish(&x.left) { right } else { left };
                        let test = Expr {
                            kind: ExprKind::Unary(UnOp::IsNullish, b(arg)),
                            line,
                        };
                        return Ok(if x.operator == BinaryOperator::Equality {
                            test
                        } else {
                            Expr {
                                kind: ExprKind::Unary(UnOp::Not, b(test)),
                                line,
                            }
                        });
                    }
                    BinaryOperator::Equality | BinaryOperator::Inequality => {
                        return err(
                            line,
                            "use `===` / `!==`; loose equality is only supported against `null` / `undefined`",
                        );
                    }
                    op => {
                        return err(
                            line,
                            format!("operator `{}` not supported in v0", op.as_str()),
                        );
                    }
                };
                // `typeof e === "number"`
                if matches!(op, BinOp::Eq | BinOp::Ne)
                    && let Some((arg, ty)) =
                        typeof_test(&x.left, &x.right).or_else(|| typeof_test(&x.right, &x.left))
                {
                    let test = Expr {
                        kind: ExprKind::TypeIs(b(self.expr(arg)?), ty),
                        line,
                    };
                    return Ok(if op == BinOp::Eq {
                        test
                    } else {
                        Expr {
                            kind: ExprKind::Unary(UnOp::Not, b(test)),
                            line,
                        }
                    });
                }
                ExprKind::Binary(op, b(self.expr(&x.left)?), b(self.expr(&x.right)?))
            }
            Expression::LogicalExpression(x) => {
                let op = match x.operator {
                    LogicalOperator::And => BinOp::And,
                    LogicalOperator::Or => BinOp::Or,
                    LogicalOperator::Coalesce => {
                        return Ok(Expr {
                            kind: ExprKind::Coalesce(
                                b(self.expr(&x.left)?),
                                b(self.expr(&x.right)?),
                            ),
                            line,
                        });
                    }
                };
                ExprKind::Binary(op, b(self.expr(&x.left)?), b(self.expr(&x.right)?))
            }
            Expression::ConditionalExpression(c) => ExprKind::Cond(
                b(self.expr(&c.test)?),
                b(self.expr(&c.consequent)?),
                b(self.expr(&c.alternate)?),
            ),
            Expression::CallExpression(c) => {
                if c.optional {
                    return err(line, "optional calls are not supported");
                }
                if let Expression::Identifier(id) = &c.callee
                    && (id.name == "forall" || id.name == "exists")
                {
                    self.builtin(id.name.as_str(), id.span.start, line)?;
                    return self.quantifier(id.name == "forall", &c.arguments, line);
                }

                if let Some(fill) = self.array_fill(c, line)? {
                    return Ok(fill);
                }
                if let Expression::StaticMemberExpression(m) = &c.callee
                    && matches!(m.object, Expression::ThisExpression(_))
                {
                    return err(
                        line,
                        format!(
                            "calling the method `this.{}(...)` is not supported yet: calls between class methods are not modelled (DESIGN A29)",
                            m.property.name
                        ),
                    );
                }
                let mut args = Vec::new();
                for a in &c.arguments {
                    match a.as_expression() {
                        Some(a) => args.push(self.expr(a)?),
                        None => return err(line, "spread arguments are not supported"),
                    }
                }
                if let Expression::StaticMemberExpression(m) = &c.callee
                    && matches!(&m.object, Expression::Identifier(id) if id.name == "Math")
                {
                    self.builtin("Math", c.span.start, line)?;
                    let (f, arity) = match m.property.name.as_str() {
                        "abs" => (MathFn::Abs, 1..=1),
                        "min" => (MathFn::Min, 2..=usize::MAX),
                        "max" => (MathFn::Max, 2..=usize::MAX),
                        "floor" => (MathFn::Floor, 1..=1),
                        "ceil" => (MathFn::Ceil, 1..=1),
                        "trunc" => (MathFn::Trunc, 1..=1),
                        other => {
                            return err(
                                line,
                                format!(
                                    "`Math.{other}` is not supported (abs, min, max, floor, ceil, trunc are)"
                                ),
                            );
                        }
                    };
                    if !arity.contains(&args.len()) {
                        return err(
                            line,
                            format!(
                                "wrong number of arguments to `Math.{}` (min and max need at least two)",
                                f.name()
                            ),
                        );
                    }
                    return Ok(Expr {
                        kind: ExprKind::Math(f, args),
                        line,
                    });
                }
                let number_pred = ["isInteger", "isNaN", "isFinite"]
                    .into_iter()
                    .find(|p| is_member(&c.callee, "Number", p));
                if let Some(pred) = number_pred {
                    self.builtin("Number", c.span.start, line)?;
                    let [a] = <[Expr; 1]>::try_from(args).map_err(|_| LowerError {
                        message: format!("Number.{pred} takes one argument"),
                        line,
                    })?;
                    match pred {
                        "isInteger" => ExprKind::IsInteger(b(a)),
                        "isNaN" => ExprKind::IsNaN(b(a)),
                        _ => ExprKind::IsFinite(b(a)),
                    }
                } else if let Expression::StaticMemberExpression(m) = &c.callee
                    && !m.optional
                {
                    let name = m.property.name.as_str();
                    let ok = match name {
                        "charAt" | "startsWith" | "endsWith" | "includes" | "indexOf"
                        | "lastIndexOf" | "at" | "repeat" => args.len() == 1,
                        "slice" => matches!(args.len(), 0..=2),
                        "substring" | "padStart" | "padEnd" => matches!(args.len(), 1..=2),
                        "replace" | "replaceAll" => args.len() == 2,
                        "trim" | "trimStart" | "trimEnd" | "toUpperCase" | "toLowerCase" => {
                            args.is_empty()
                        }
                        "split" => {
                            if args.len() > 1 {
                                return err(
                                    line,
                                    "`.split(sep, limit)` is not supported: drop the limit and take the pieces you need (DESIGN A28)",
                                );
                            }
                            true
                        }
                        _ => {
                            return err(
                                line,
                                format!(
                                    "method `.{name}(...)` is not supported (strings: charAt, at, startsWith, endsWith, includes, indexOf, lastIndexOf, slice, substring, split, repeat, padStart, padEnd, trim, trimStart, trimEnd, toUpperCase, toLowerCase, replace, replaceAll); calls to class methods (`C.m(...)`) are not supported either (DESIGN A29)"
                                ),
                            );
                        }
                    };
                    if !ok {
                        return err(line, format!("wrong number of arguments to `.{name}`"));
                    }
                    ExprKind::Method(b(self.expr(&m.object)?), name.to_string(), args)
                } else if let Expression::Identifier(id) = &c.callee
                    && matches!(id.name.as_str(), "String" | "isAscii")
                    && args.len() == 1
                {
                    self.builtin(id.name.as_str(), id.span.start, line)?;
                    // `String(n)` converts integers (DESIGN A27); `isAscii(s)` is
                    // a contract predicate.
                    let name = if id.name == "String" {
                        "$toString"
                    } else {
                        "$isAscii"
                    };
                    let a = args.into_iter().next().expect("one argument");
                    ExprKind::Method(b(a), name.to_string(), Vec::new())
                } else if let Expression::Identifier(id) = &c.callee
                    && id.name == "implies"
                {
                    self.builtin("implies", id.span.start, line)?;
                    let [a, b] = <[Expr; 2]>::try_from(args).map_err(|_| LowerError {
                        message: "implies takes two arguments".into(),
                        line,
                    })?;
                    ExprKind::Binary(BinOp::Implies, Box::new(a), Box::new(b))
                } else if let Expression::Identifier(id) = &c.callee {
                    ExprKind::Call(id.name.to_string(), args)
                } else {
                    return err(
                        line,
                        "only calls to top-level functions in the same file are supported",
                    );
                }
            }
            _ => return err(line, "expression not supported in v0"),
        };
        Ok(Expr { kind, line })
    }
}

/// A `break` that would leave the enclosing `switch` (loops own their own).
fn has_free_break(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Break { .. } => true,
        Stmt::If { then, els, .. } => has_free_break(then) || has_free_break(els),
        _ => false,
    })
}

fn block_bindings(decl: &ast::VariableDeclaration<'_>, out: &mut Vec<String>) {
    if decl.kind == ast::VariableDeclarationKind::Var {
        return; // function scoped
    }
    for item in &decl.declarations {
        if let BindingPattern::BindingIdentifier(id) = &item.id {
            out.push(id.name.to_string());
        }
    }
}

fn is_nullish(e: &Expression<'_>) -> bool {
    matches!(e, Expression::NullLiteral(_))
        || matches!(e, Expression::Identifier(id) if id.name == "undefined")
}

/// `typeof x` against a string literal: the operand and the type name.
fn typeof_test<'a, 't>(
    t: &'a Expression<'t>,
    s: &Expression<'t>,
) -> Option<(&'a Expression<'t>, String)> {
    let Expression::UnaryExpression(u) = t else {
        return None;
    };
    let Expression::StringLiteral(lit) = s else {
        return None;
    };
    (u.operator == UnaryOperator::Typeof).then(|| {
        (
            &u.argument,
            String::from_utf16_lossy(&lit.value.encode_utf16().collect::<Vec<_>>()),
        )
    })
}

fn is_member(e: &Expression<'_>, object: &str, property: &str) -> bool {
    matches!(e, Expression::StaticMemberExpression(m)
        if m.property.name == property
        && matches!(&m.object, Expression::Identifier(id) if id.name == object))
}

/// The type from a JSDoc `@type {T}` comment above a class field.
fn jsdoc_field_type(comment: &str) -> Option<String> {
    let rest = &comment[comment.find("@type")? + "@type".len()..];
    let open = rest.find('{')?;
    let mut depth = 0usize;
    for (i, ch) in rest[open..].char_indices() {
        match ch {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(rest[open + 1..open + i].trim().to_string());
                }
            }
            _ => {}
        }
    }
    None
}

/// The instance fields of a class, and whether any has an initialiser.
fn class_fields<'a>(
    c: &ast::Class<'a>,
    lines: &LineIndex,
    loops: &LoopCtx<'_>,
    types: &TypeEnv<'a>,
    checked: Option<&Class>,
) -> R<(Vec<(String, Ty)>, bool)> {
    let mut fields: Vec<(String, Ty)> = Vec::new();
    let mut any_init = false;
    for el in &c.body.body {
        let line = lines.line(el.span().start);
        let p = match el {
            ast::ClassElement::PropertyDefinition(p) if !p.r#static => p,
            ast::ClassElement::AccessorProperty(_) => {
                return err(line, "`accessor` fields are not supported");
            }
            _ => continue,
        };
        let PropertyKey::StaticIdentifier(key) = &p.key else {
            return err(
                line,
                "class fields must have plain names (private `#x` and computed fields are not supported)",
            );
        };
        let name = key.name.to_string();
        let jsdoc =
            crate::contracts::doc_comment_before(loops.source, loops.comments, p.span.start)
                .and_then(|(text, _)| jsdoc_field_type(text));
        let ty = match (checked, &p.type_annotation, jsdoc) {
            (Some(class), _, _) => {
                let Some(field) = class.fields.get(&key.span.start) else {
                    return err(
                        line,
                        format!("missing checked field `{}.{name}`", class.name),
                    );
                };
                if field.name != name || field.span != (key.span.start..key.span.end) {
                    return err(
                        line,
                        format!("checked field does not match `{}.{name}`", class.name),
                    );
                }
                let Some(ty) = &field.ty else {
                    return err(
                        line,
                        format!(
                            "unsupported compiler type for field `{}.{name}`",
                            class.name
                        ),
                    );
                };
                ty.clone()
            }
            (None, Some(t), _) => lower_type(&t.type_annotation, line, types, 0)?,
            (None, None, Some(t)) => jsdoc_ty(&t, line, &types.names, p.span.start)?,
            (None, None, None) => {
                return err(
                    line,
                    format!(
                        "field `{name}` needs a type (`: number` in TS, `/** @type {{number}} */` in JS)"
                    ),
                );
            }
        };
        let ty = if p.optional {
            make_union(vec![ty], 1, line)?
        } else {
            ty
        };
        if ty == Ty::Void {
            return err(line, format!("field `{name}` cannot have type void"));
        }
        if fields.iter().any(|(n, _)| *n == name) {
            return err(line, format!("duplicate field `{name}`"));
        }
        any_init |= p.value.is_some();
        fields.push((name, ty));
    }
    if checked.is_some_and(|class| class.fields.len() != fields.len()) {
        return err(
            lines.line(c.span.start),
            "checked class field list does not match the source",
        );
    }
    Ok((fields, any_init))
}

/// An invariant is evaluated in several different methods, so its free
/// variables cannot refer to any constructor or method parameter. A bound
/// index is visible only inside its quantifier body, never in its bounds.
fn check_invariant_scope<'a>(e: &'a Expr, bound: &mut Vec<&'a str>) -> R<()> {
    use ExprKind::*;
    match &e.kind {
        Var(n) if n != "this" && !bound.contains(&n.as_str()) => {
            return err(
                e.line,
                format!(
                    "`{n}` is out of scope in a class @invariant. Use fields of `this` or a quantified index"
                ),
            );
        }
        Result => return err(e.line, "`result` is out of scope in a class @invariant"),
        Num(_) | Bool(_) | Str(_) | Var(_) | Undef | Null => {}
        Length(a)
        | Field(a, _)
        | OptField(a, _)
        | TypeIs(a, _)
        | Ascribe(a, _)
        | IsInteger(a)
        | IsNaN(a)
        | IsFinite(a)
        | Unary(_, a) => check_invariant_scope(a, bound)?,
        Binary(_, a, b) | Coalesce(a, b) | ArrayFill(a, b) | Index(a, b) => {
            check_invariant_scope(a, bound)?;
            check_invariant_scope(b, bound)?;
        }
        Cond(c, a, b) => {
            check_invariant_scope(c, bound)?;
            check_invariant_scope(a, bound)?;
            check_invariant_scope(b, bound)?;
        }
        Object(fields) => {
            for (_, v) in fields {
                check_invariant_scope(v, bound)?;
            }
        }
        Method(_, _, args) | ArrayLit(args, _) | Math(_, args) | Call(_, args) => {
            if let Method(receiver, _, _) = &e.kind {
                check_invariant_scope(receiver, bound)?;
            }
            for arg in args {
                check_invariant_scope(arg, bound)?;
            }
        }
        Quant {
            var, lo, hi, body, ..
        } => {
            check_invariant_scope(lo, bound)?;
            check_invariant_scope(hi, bound)?;
            bound.push(var);
            check_invariant_scope(body, bound)?;
            bound.pop();
        }
    }
    Ok(())
}

/// Lower the methods of a class (DESIGN A29). A class whose members carry no
/// contract and that has no `@invariant` is left alone, like an unannotated
/// function. Otherwise every problem is an error: a contracted method is never
/// skipped silently.
pub(crate) fn lower_class<'a>(
    c: &'a ast::Class<'a>,
    contract: &ContractText,
    lines: &LineIndex,
    loops: &LoopCtx<'_>,
    types: &TypeEnv<'a>,
    docs: &mut crate::contracts::Docs,
    signatures: Option<&Signatures>,
) -> (Vec<Function>, Vec<LowerError>) {
    let mut fns = Vec::new();
    let mut errs = Vec::new();
    let cline = lines.line(c.span.start);
    let cname =
        c.id.as_ref()
            .map(|i| i.name.to_string())
            .unwrap_or_default();

    // Pull each member's contract out first, so that none is left over.
    let mut members = Vec::new();
    for el in &c.body.body {
        let start = el.span().start;
        let (_, mut mc) = docs.remove(&start).unwrap_or_default();
        if let Some(n) = loops.native.borrow_mut().remove(&start) {
            mc.merge(n);
        }
        members.push(mc);
    }

    if contract.verify && contract.requires.is_empty() && contract.ensures.is_empty() {
        errs.push(LowerError {
            message: "`@verify` belongs on individual class methods. Use `@invariant` for a class"
                .into(),
            line: cline,
        });
    }
    for (_, l) in contract
        .requires
        .iter()
        .chain(&contract.ensures)
        .chain(&contract.decreases)
    {
        errs.push(LowerError {
            message: "only `@invariant` can be written on a class".into(),
            line: *l,
        });
    }
    let has_inv = !contract.invariants.is_empty();
    let mut wants = has_inv;
    for (el, mc) in c.body.body.iter().zip(&members) {
        if let ast::ClassElement::MethodDefinition(_) = el {
            wants |= mc.verify;
        } else if mc.verify {
            errs.push(LowerError {
                message: "class fields and static blocks cannot carry contracts. Annotate a method or constructor".into(),
                line: lines.line(el.span().start),
            });
        }
        if let Some((_, l)) = mc.invariants.first().or(mc.decreases.first()) {
            errs.push(LowerError {
                message: "`@invariant` goes on the class (or above a loop), `@decreases` above a loop or function".into(),
                line: *l,
            });
        }
    }
    if !wants {
        return (fns, errs);
    }
    if c.heritage.is_some() || c.type_parameters.is_some() {
        errs.push(LowerError {
            message: format!(
                "class `{cname}`: `extends` and generic classes are not supported for contracts yet (DESIGN A29)"
            ),
            line: cline,
        });
        return (fns, errs);
    }
    let checked_class = if let Some(signatures) = signatures {
        let checked = c.id.as_ref().and_then(|id| {
            signatures
                .classes
                .get(&id.span.start)
                .filter(|class| class.name == cname && class.span == (id.span.start..id.span.end))
        });
        if checked.is_none() {
            errs.push(LowerError {
                message: format!("no matching checked class for `{cname}`. Typed classes must be named and have no heritage clauses"),
                line: cline,
            });
            return (fns, errs);
        }
        checked
    } else {
        None
    };
    let (fields, any_init) = match class_fields(c, lines, loops, types, checked_class) {
        Ok(f) => f,
        Err(e) => {
            errs.push(e);
            return (fns, errs);
        }
    };
    for (text, l) in &contract.invariants {
        if let Err(e) = lower_contract_expr(text, *l, false, ThisMode::Param, types, c.span.start)
            .and_then(|expr| check_invariant_scope(&expr, &mut Vec::new()))
        {
            errs.push(e);
            return (fns, errs);
        }
    }
    if has_inv {
        if any_init {
            errs.push(LowerError {
                message: format!(
                    "class `{cname}` has an `@invariant`, so its fields cannot have initialisers: assign them in the constructor"
                ),
                line: cline,
            });
        }
        let has_ctor = c.body.body.iter().any(|el| {
            matches!(el, ast::ClassElement::MethodDefinition(m)
                if m.kind == ast::MethodDefinitionKind::Constructor)
        });
        if !has_ctor {
            errs.push(LowerError {
                message: format!(
                    "class `{cname}` has an `@invariant` and needs an explicit constructor, where it is checked"
                ),
                line: cline,
            });
        }
    }

    for (el, mc) in c.body.body.iter().zip(&members) {
        let ast::ClassElement::MethodDefinition(m) = el else {
            continue;
        };
        let line = lines.line(m.span.start);
        let is_static = m.r#static;
        let instance = !is_static && m.kind != ast::MethodDefinitionKind::Constructor;
        let checked = mc.verify
            || (has_inv && (instance || m.kind == ast::MethodDefinitionKind::Constructor));
        if !checked {
            continue;
        }
        let PropertyKey::StaticIdentifier(key) = &m.key else {
            errs.push(LowerError {
                message: "method names must be plain identifiers".into(),
                line,
            });
            continue;
        };
        let mname = key.name.to_string();
        let site = match m.kind {
            ast::MethodDefinitionKind::Constructor => Site::Ctor(fields.clone()),
            ast::MethodDefinitionKind::Method if is_static => Site::Static,
            ast::MethodDefinitionKind::Method => Site::Instance(fields.clone()),
            _ => {
                errs.push(LowerError {
                    message: format!(
                        "`{cname}.{mname}`: getters and setters are not supported with contracts or an `@invariant` (DESIGN A29)"
                    ),
                    line,
                });
                continue;
            }
        };
        let mut eff = mc.clone();
        eff.verify = true;
        match site {
            Site::Instance(_) => {
                eff.requires.extend(contract.invariants.iter().cloned());
                eff.ensures.extend(contract.invariants.iter().cloned());
            }
            Site::Ctor(_) => eff.ensures.extend(contract.invariants.iter().cloned()),
            _ => {}
        }
        let full = if m.kind == ast::MethodDefinitionKind::Constructor {
            format!("{cname}.constructor")
        } else {
            format!("{cname}.{mname}")
        };
        let signature = if let Some(class) = checked_class {
            let member = class.methods.get(&key.span.start).filter(|member| {
                member.is_static == is_static
                    && member.signature.name == mname
                    && member.signature.span == (key.span.start..key.span.end)
            });
            let Some(member) = member else {
                errs.push(LowerError {
                    line,
                    message: format!("missing or mismatched checked signature for `{full}`"),
                });
                continue;
            };
            Some(&member.signature)
        } else {
            None
        };
        match lower_function(
            &Callable::function(&m.value),
            &eff,
            lines,
            loops,
            types,
            &site,
            Some(MethodSite {
                name: &full,
                signature,
            }),
        ) {
            Ok(f) => fns.push(f),
            Err(e) => errs.push(e),
        }
    }
    (fns, errs)
}
