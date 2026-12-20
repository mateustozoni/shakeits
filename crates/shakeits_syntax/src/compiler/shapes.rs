//! Read structural types without ever interpolating their spelling into
//! TypeScript, SMT-LIB or Lean. The proof IR has the final say about which
//! array and union shapes it can model.

use super::ty;
use crate::ir::{Lit, Ty};
use crate::lower::{array_of, make_union};
use oxc_syntax::identifier::is_identifier_name;
use serde::Deserialize;

#[derive(Debug, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub(super) enum Shape {
    Named(String),
    Object {
        object: Vec<Field>,
    },
    Array {
        array: Box<Shape>,
        #[serde(rename = "readonly")]
        _readonly: bool,
    },
    Union {
        union: Vec<Shape>,
    },
    String {
        string: Vec<u16>,
    },
    Integer {
        integer: i64,
    },
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Field {
    name: String,
    ty: Shape,
    optional: bool,
}

pub(super) fn checked_type(
    simple: Option<&str>,
    shape: Option<Shape>,
) -> Result<Option<Ty>, String> {
    match (simple, shape) {
        (None, None) => Ok(None),
        (Some(name), None) => ty(name).map(Some),
        (None, Some(shape)) => shape.lower(0, &mut 256).map(Some),
        (Some(_), Some(_)) => Err("conflicting types in compiler signature".into()),
    }
}

impl Shape {
    fn lower(self, depth: u32, budget: &mut usize) -> Result<Ty, String> {
        if depth > 16 || *budget == 0 {
            return Err("compiler type exceeds the supported nesting or size".into());
        }
        *budget -= 1;
        match self {
            Self::Named(name) => ty(&name),
            Self::Integer { integer } if integer.unsigned_abs() < 9_000_000_000_000_000 => {
                Ok(Ty::Lits(vec![Lit::Int(integer)]))
            }
            Self::Integer { .. } => Err("unsupported integer literal type".into()),
            Self::String { string } => Ok(Ty::Lits(vec![Lit::Str(string)])),
            Self::Object { object } => {
                if object.is_empty() || object.len() > 64 {
                    return Err("unsupported object size in compiler type".into());
                }
                let mut fields = Vec::with_capacity(object.len());
                for Field { name, ty, optional } in object {
                    if !is_identifier_name(&name) || fields.iter().any(|(n, _)| n == &name) {
                        return Err(format!("invalid or duplicate compiler field `{name}`"));
                    }
                    let mut field = ty.lower(depth + 1, budget)?;
                    if field == Ty::Void {
                        return Err(format!("field `{name}` cannot have type void"));
                    }
                    if optional {
                        if matches!(field, Ty::Optional(_)) {
                            return Err(format!("ambiguous absence in field `{name}`"));
                        }
                        field = make_union(vec![field], 1, 1).map_err(|e| e.message)?;
                    }
                    fields.push((name, field));
                }
                Ok(Ty::Object(fields))
            }
            Self::Array { array, .. } => {
                // Both readonly and mutable parameters are immutable in proofs.
                array_of(array.lower(depth + 1, budget)?, 1).map_err(|e| e.message)
            }
            Self::Union { union } => {
                if !(2..=64).contains(&union.len()) {
                    return Err("unsupported union size in compiler type".into());
                }
                let mut members = Vec::new();
                let mut nulls = 0;
                for member in union {
                    match member {
                        Self::Named(s) if s == "undefined" => nulls |= 1,
                        Self::Named(s) if s == "null" => nulls |= 2,
                        // The checker emits flat unions. Nesting here could
                        // disguise a second distinct absent value.
                        Self::Union { .. } => return Err("nested compiler union".into()),
                        t => members.push(t.lower(depth + 1, budget)?),
                    }
                }
                make_union(members, nulls, 1).map_err(|e| e.message)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    fn decode(value: Value) -> Result<Ty, String> {
        let shape = serde_json::from_value(value).map_err(|e| e.to_string())?;
        Ok(checked_type(None, Some(shape))?.unwrap())
    }

    #[test]
    fn compiler_records_preserve_order_tags_and_utf16_code_units() {
        let item = |tag| {
            json!({"object": [
                {"name":"kind","ty":{"string":[tag]},"optional":false},
                {"name":"value","ty":"number","optional":true}
            ]})
        };
        let shape = json!({"union": [item(0xd800), item(0xfffd)]});
        let Ty::Union { tag, variants } = decode(shape).unwrap() else {
            panic!()
        };
        assert_eq!(tag, "kind");
        assert_eq!(variants[0].lit, Lit::Str(vec![0xd800]));
        assert_eq!(variants[1].lit, Lit::Str(vec![0xfffd]));
        assert_eq!(variants[0].fields[0].1, Ty::Optional(Box::new(Ty::Number)));
        let point = json!({"object":[{"name":"x","ty":"number","optional":false}]});
        assert_eq!(
            decode(json!({"array": point, "readonly": true})).unwrap(),
            Ty::Array(Box::new(Ty::Object(vec![("x".into(), Ty::Number)])))
        );
    }

    #[test]
    fn reject_ambiguous_or_unrepresentable_shapes() {
        let field = json!({"name":"x","ty":"string","optional":false});
        for value in [
            json!({"object":[field,field]}),
            json!({"object":[{"name":"x-y","ty":"number","optional":false}]}),
            json!({"object":[{"name":"x","ty":"void","optional":false}]}),
            json!({"array":"number[]","readonly":true}),
            json!({"array":{"integer":1},"readonly":false}),
            json!({"union":["undefined","number","null"]}),
            json!({"union":["string","number"]}),
            json!({"union":["undefined",{"union":["number","null"]}]}),
            json!({"string":[65536]}),
            json!({"integer":9_007_199_254_740_993i64}),
            json!({"string":[1],"integer":1}),
            json!({"object": []}),
        ] {
            assert!(decode(value.clone()).is_err(), "{value}");
        }
        assert!(checked_type(Some("number"), Some(Shape::Named("number".into()))).is_err());
        let mut deep = json!("number");
        for _ in 0..17 {
            deep = json!({"object":[{"name":"a","ty":deep,"optional":false}]});
        }
        assert!(decode(deep).is_err());
    }
}
