# ShakeITS design notes (v0)

This file records the decisions behind the first version and, above all, the
**assumptions** it makes. Each assumption is marked **A#** so issues and PRs
can refer to it.

## Goal

A Rattle-style workflow for TypeScript: contracts reviewed by humans, code
(and later proofs) written by AI, everything checked by a machine. Unlike
Rattle, the guarantee stops at the semantics of a TypeScript subset: the code
runs on V8, Bun or Deno, so the JavaScript engine is trusted.

## Pipeline

1. **Contracts out.** For `.sts` files, a pre-pass finds `@requires`,
   `@ensures` and `@verify` lines above declarations, blanks them out (same
   offsets and line numbers) and remembers which declaration each block
   belongs to. For `.ts` and `.js`, the same tags are read from the `/** */`
   comment right above the function.
2. **Parse.** The blanked source is parsed with oxc (TS for `.sts`/`.ts`,
   ES module for `.js`). Each contract clause is parsed with oxc's expression
   parser.
3. **Lower.** Supported constructs become the ShakeITS IR
   (`shakeits_syntax::ir`): owned, lifetime-free, about a dozen node kinds.
   An unsupported construct makes that one function "skipped", with a reason;
   the rest of the file is still checked.
4. **Obligations.** `shakeits_verify` symbolically executes each function:
   `if` forks the path, `const`/`let`/assignment update the environment, every
   `return` must establish every `@ensures`. Side conditions (array bounds,
   division by zero, callee preconditions, `console.assert`) become
   obligations at the point where they occur, under the current path.
   `&&`, `||` and `?:` guard their right operand, so
   `i < xs.length && xs[i] > 0` is fine.
5. **Solve.** Each obligation is a self-contained SMT-LIB 2 script,
   `path ∧ ¬goal`, sent to Z3. `unsat` means proved; `sat` gives a
   counterexample from `(get-value ...)` on the parameters.

Calls are **modular**: the caller proves the callee's `@requires` and then
assumes only its `@ensures` about a fresh result. This keeps proofs local and
lets recursion through, at the price of proving partial correctness only.

## Assumptions

- **A1. Verification, not a faster type checker.** Fast native TypeScript
  checkers already exist (TypeScript 7 in Go, tsc-rs and tsrs in Rust).
  ShakeITS adds proofs on top.
- **A2. `number` is a mathematical real** (SMT `Real`). This is unsound for
  floating point: rounding, `NaN`, `±Infinity` and `-0` are not modelled.
  Division by zero is ruled out by an obligation precisely because `Infinity`
  is not in the model. Moving to SMT `FloatingPoint` (or an `int` refinement
  for safe integers) is planned.
- **A3. `number[]` is an immutable SMT array plus a length `>= 0`.** Reading
  `xs[i]` requires `Number.isInteger(i) && 0 <= i < xs.length`; holes and
  sparse arrays are not modelled.
- **A4. oxc as the parser for now.** The design doc plans a fork of tsc-rs so
  contracts become real syntax with type checking and an LSP. tsc-rs is not
  published as a library crate, so v0 uses oxc (MIT, on crates.io) and keeps
  the front end behind the IR so it can be swapped.
- **A5. `.sts` is the dialect's file extension**, and `shakeits build`
  emits `.ts` by blanking contract lines (no source maps needed).
- **A6. The `.sts` pre-pass is line based.** A line that starts with
  `@requires` inside a multi-line template literal would be misread. This
  goes away with A4's real parser.
- **A7. Types are trusted from annotations** (or JSDoc in `.js`). ShakeITS
  does not run a type checker yet; run `tsc` alongside it.
- **A8. Z3 as an external process** over SMT-LIB text, not linked as a
  library. Keeps the build simple and lets other SMT solvers be swapped in.
- **A9. Apache-2.0**, as chosen when the repository was created: the same
  as Rattle and TypeScript, and compatible with depending on oxc and tsc-rs
  (both MIT).
- **A10. Opt-in per function.** Only functions with `@requires`,
  `@ensures` or `@verify` are verified, so the tool can run on an existing
  codebase without noise.

- **A11. `@context` staleness is detected, not judged.** The stamp is an
  FNV-1a fingerprint (32 bits) of the function's source, whitespace
  collapsed, plus its contract clauses. ShakeITS can tell that the code moved
  since the context was reviewed; it cannot tell whether the text is still
  true. `--stamp` means "a person or agent reviewed it". Generating the text
  is left to an LLM through `shakeits context --prompt`; ShakeITS itself
  calls no model.

- **A12. Integers get their own sort.** A `number` that is known to be an
  integer (integer literals, `.length`, parameters whose `@requires` says
  `Number.isInteger(p)`, loop variables whose `@invariant` says it, callee
  results whose `@ensures` says it) is an SMT `Int`; other numbers are
  `Real`. Z3 times out on trivial facts like "`i < n` implies `i + 1 <= n`"
  when integers are encoded as reals with `is_int`, but proves them
  instantly over `Int`. The integer facts are only ever taken from
  clauses that are themselves proved, so this does not weaken anything.
- **A13. Loops are checked with their invariants only.** At the loop: the
  invariants hold on entry; for an arbitrary iteration (every variable the
  body assigns is forgotten, the invariants and condition are assumed) the
  body re-establishes them; after the loop only the invariants and the
  negated condition are known. No termination proof (partial correctness).
- **A14. `@ensures` sees parameters as the caller passed them.** Reassigning
  a parameter inside the body does not change what `@ensures` means.

- **A15. Strict mode checks the file, not the program.** `--strict` (or
  `[check] strict = true`) reports, in each checked file, every use of
  `any`, `as` casts and `<T>x` assertions (except `as const`), non-null `!`
  (except directly on an index, `xs[i]!`), `@ts-ignore` / `@ts-expect-error`
  / `@ts-nocheck`, `eval`, `Function(...)`, and `declare` functions,
  variables and ambient modules. What it guarantees: inside that file, the
  types ShakeITS reads (A7) are not overridden by a hole, and values are not
  introduced without an implementation. What it does not guarantee:
  - **Imported modules are not checked.** A function calls an import whose
    own file was never run through strict mode, or is `any` all the way down.
    Run `shakeits check --strict` on every file in the project, or on
    the whole `src/` tree in CI.
  - **Holes spelled another way are not seen.** Reaching `eval` through
    `globalThis.eval` or `window.eval`, `setTimeout("code")`, `@ts-check` /
    `// @ts-nocheck` added by a tool at build time, or a type coming from
    `.d.ts` files that someone else wrote, all slip through. The rules match
    syntax, not types.
  - **Types are still not checked by ShakeITS** (A7). Strict mode removes
    the easy escape hatches; `tsc` must still pass.
  - Parsing failures have no strict findings; the syntax error is reported
    by the check itself, which fails anyway.

## Open questions

- Lean 4, Z3, or both in layers (Z3 first, Lean for what Z3 can't do)?
- Compete or collaborate with [LemmaScript](https://github.com/midspiral/LemmaScript)?
- Fork tsc-rs or tsrs for the front end?
- Integers: a branded `int` type, or always `Number.isInteger` in contracts?
- Should `shakeits build` call an LLM itself to refresh stale contexts, or
  leave that to an agent through the MCP server?
