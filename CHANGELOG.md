# Changelog

ShakeITS is a research preview: expect breaking changes between minor versions.

## 0.2.0

- `--float`: opt-in IEEE 754 double mode (`NaN`, `Infinity`, `-0`, rounding),
  with `Number.isNaN` / `Number.isFinite` in contracts (DESIGN A20).
- `shakeits lean check` and `check --lean-proofs`: exported Lean 4 proofs are
  checked back (statement unchanged, no `sorry`/axioms, `lake` build).
- `--typecheck-contracts`: contracts are type-checked as TypeScript through the
  optional `shakeits-tsc` helper built on tsc-rs (see `docs/tsc-rs.md`).
- Research-preview notice everywhere; the Portuguese README now matches the
  English one.

## 0.1.0

- Contracts (`@requires`, `@ensures`, `@invariant`, `@context`) in `.sts`,
  `.ts` (JSDoc) and `.js`, proved with Z3: numbers, booleans, `number[]`,
  strings and immutable objects; loops, `forall`/`exists`/`implies`.
- `--strict`, `--emit-lean`, `--json`, `shakeits init|doctor|update|build|context`,
  MCP server, agent skill, installers and npm launcher.
