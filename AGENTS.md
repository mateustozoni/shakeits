# Agent instructions

ShakeITS is a contract verifier for TypeScript and JavaScript: `@requires` /
`@ensures` contracts are proved with Z3. Contracts are not ordinary comments,
so read the matching skill before you write any.

| To write | Read |
| --- | --- |
| `.sts`, or `.ts` / `.js` with `@requires` / `@ensures` / `@context` | `skills/shakeits/SKILL.md` |
| a message from `shakeits check` | `skills/shakeits/references/errors.md` |
| `@context` blocks and stamps | `skills/shakeits/references/context.md` |
| Rust in `crates/` | `CONTRIBUTING.md` and `docs/DESIGN.md` |

Prerequisites: a Rust toolchain for the crates, and `z3` for checking (`z3
--version`; or `shakeits doctor`). Before you finish Rust changes run
`cargo fmt --all`, `cargo clippy --workspace --all-targets -- -D warnings`,
`cargo test --workspace` and `./scripts/check-examples.sh`.
