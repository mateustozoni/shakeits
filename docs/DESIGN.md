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

1. **Contracts out.** In `.sts`, oxc tokens and expression spans identify
   annotations and their target functions or loops (A6). The front end
   blanks only the annotation spans, preserving byte offsets and line
   numbers. In `.ts` and `.js`, tags come from the `/** */` comment right
   above the function or from comments immediately above a loop.
2. **Parse.** The blanked source is parsed with oxc (TS for `.sts`/`.ts`,
   ES module for `.js`). Each contract clause is parsed with oxc's expression
   parser.
3. **Lower.** Supported constructs become the ShakeITS IR
   (`shakeits_syntax::ir`): owned, lifetime-free, about a dozen node kinds.
   An unsupported construct makes that one function "skipped", with a reason;
   the rest of the file is still checked. A skipped opted-in function makes
   the overall result unsuccessful, even when all generated obligations pass.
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
  is not in the model. `--float` replaces this with IEEE 754 doubles (A20).
- **A3. `number[]` is an immutable SMT array plus a length `>= 0`.** Reading
  `xs[i]` requires `Number.isInteger(i) && 0 <= i < xs.length`; holes and
  sparse arrays are not modelled.
- **A4. oxc lowers the proof language.** The optional tsc-rs front end parses,
  binds and checks TypeScript in a separate compiler workspace (A30).
  Both paths share contract discovery and the proof IR.
- **A5. `.sts` is the dialect's file extension**, and `shakeits build`
  emits `.ts` by blanking contract lines (no source maps needed).
- **A6. Native annotations use oxc's TypeScript grammar.** A tag begins
  a line after optional indentation. In a temporary copy we substitute
  an assignment prefix for the tag, padded to the same byte length. oxc
  determines whether that offset starts a code token and how far its
  expression statement extends. This keeps template text, quoted strings,
  comments and regular expressions intact. The original expression goes to
  the expression parser with its internal line breaks. The next token must
  start another annotation or a compatible function, method, class,
  `while` or `for`. In a class body the temporary assignment parses as
  a field initializer. Its span identifies the clause before a method or
  constructor (A29). A bare `@verify` there opts the method in.
  Free-form `@context` prose requires a complete top-level prefix and an
  explicit `@end`. The build emits it as a doc comment, preserving line
  numbers but potentially changing byte offsets in the emitted file.
  This remains a pre-pass. Spell decorator calls without a space
  before `(` when their names overlap with contract tags. The CLI and
  MCP build commands reject syntax and attachment errors before emitting
  TypeScript. They do not require that the function be in the proof subset.
- **A7. The default path trusts annotations** (or JSDoc in `.js`).
  Run the project's `tsc` alongside it. Use `--typed` to resolve signatures
  with the pinned compiler and `--strict` to flag additional trust assumptions.
- **A8. Z3 as an external process** over SMT-LIB text, not linked as a
  library. Keeps the build simple and lets other SMT solvers be swapped in.
- **A9. Apache-2.0**, as chosen when the repository was created: the same
  as Rattle and TypeScript, and compatible with depending on oxc and tsc-rs
  (both MIT).
- **A10. Opt-in per function.** A top-level function opts in with `@requires`,
  `@ensures`, `@verify` or its own `@decreases`. A measure on a loop inside
  the function leaves the enclosing function's opt-in unchanged.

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
  negated condition are known. `break` and `continue` (A23) refine this. Without
  `@decreases` there is no termination proof (partial correctness, A24).
- **A14. `@ensures` sees parameters as the caller passed them.** Reassigning
  a parameter inside the body does not change what `@ensures` means.
- **A15. Strict mode checks the file, not the program.** `--strict` (or
  `[check] strict = true`) reports, in each checked file, every use of
  `any`, `as` casts and `<T>x` assertions (except `as const`), non-null `!`
  (except directly on an index, `xs[i]!`), definite assignment assertions
  on fields and variables (`items!: string[]`, `let n!: number`), `@ts-ignore`
  / `@ts-expect-error` / `@ts-nocheck`, `eval`, `Function(...)`, and `declare`
  classes, fields, functions, variables and ambient modules. Inside that file, the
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
- **A16. Strings are UTF-16 code units, modelled as SMT strings.** SMT-LIB
  strings are sequences of Unicode code points; JavaScript strings are
  sequences of UTF-16 code units, so `"😀".length` is 2 in JS and 1 for a
  naive SMT string. ShakeITS keeps JS semantics: string literals are turned
  into their code units (an astral character becomes two surrogates, so the
  literal above has length 2), and every string the solver invents (a
  parameter, a call result, a havocked loop variable) is constrained to
  characters `<= 0xFFFF` with a regular-expression membership fact. Under that
  restriction a code point is a code unit, so `str.len`, `str.at`,
  `str.indexof`, `str.prefixof` and the others agree with `.length`,
  `charAt`, `indexOf`, `startsWith`. Lone surrogates are legal values (as
  in JS). TypeScript and JSDoc string literal types, including discriminant
  tags, preserve the same units as expressions. For example, `"\uD800"` and
  `"\uFFFD"` remain distinct in the type, SMT and Lean. No normalisation or
  locale comparison is modelled.
  `<`/`>` compare by code unit, as JS does. Counterexamples print characters as
  `\u{..}` escapes.
- **A17. Out-of-range string access is an obligation, not `""`/`undefined`.**
  `s[i]` and `s.charAt(i)` require `Number.isInteger(i) && 0 <= i < s.length`
  (JS gives `undefined` / `""` otherwise). `slice(a, b)` requires integer
  `a, b >= 0`; for those, `str.substr s a (b - a)` equals JS `slice`,
  including clamping past the end and `a >= b` giving `""`. `indexOf` returns
  `-1` when absent, like `str.indexof`. Implicit string conversion
  (`"a" + 1`) is rejected instead of modelled. *Superseded in part by A27:*
  `slice` now takes negative indices, and `${n}` / `String(n)` convert integers.
- **A18. Objects are immutable bundles of fields, flattened.** An object
  value is a map from field name to value, held by the verifier; there is
  no SMT datatype. A parameter of object type becomes one constant per field
  (`p_p__x`, nested ones `p_p__q__x`), so equality of whole objects does not
  exist as a term. `===` on objects is rejected because JS compares
  references, which these values do not have. Fields are never assigned
  (rejected). Number fields are `Real` (no per-field integer sort yet: say
  `Number.isInteger(p.x)` in the contract). A returned or passed object must
  have exactly the declared fields. `c ? p : q` on objects is merged field by
  field. Objects with `number[]` fields work in code and contracts, but
  `===` on the arrays is not supported and a called function cannot return
  an array field.
- **A19. The Lean translation is trusted; Lean proofs are checked back.**
  `--emit-lean` turns the SMT-LIB script of an obligation into a Lean 4
  theorem (`Real` to `ℝ`, `Int` to `ℤ`, `(Array Int Real)` to `ℤ → ℝ`,
  `to_real` to a cast, `to_int` to `Int.floor`, `is_int` to `∃ k : ℤ`, asserts
  to hypotheses, the negated final assert to the goal). If that translation
  were wrong, a Lean proof could prove something other than the obligation;
  that part stays trusted. `shakeits lean check DIR FILE...` and
  `shakeits check --lean-proofs DIR` close the rest: the theorem is
  regenerated and the proof file must state exactly it (text from `theorem
  NAME` to `:=`, whitespace and comments aside); `sorry`, `admit`, `axiom`,
  `unsafe`, `native_decide`, `implemented_by` and a few notation/macro
  commands are rejected by a textual scan (comments ignored, so it guards
  against mistakes, not adversaries). With `lake` on PATH, Lean also checks
  an application of the declaration at the regenerated type. A single complete
  `#print axioms` report may list only `propext`, `Classical.choice` and
  `Quot.sound`. Without `lake`, nothing counts as proved. Only use trusted
  projects and proof files, as Lake and Lean can execute code.
  `shakeits lean prove` is opt-in. It tries a fixed set of arithmetic tactics
  on untouched exported placeholders and stages the replacement only after
  the same checks pass. It skips hand-written proofs and refuses exports marked
  refuted. The normal check still consults Lean only for Z3's unknowns.
  String terms (A16) become `List ℕ`. Every element stands for one UTF-16
  code unit, including a lone surrogate. The SMT range assertion becomes
  `∀ c ∈ s, 0 ≤ c ∧ c ≤ 65535`. The exporter preserves the actual bounds,
  so the same translation handles the ASCII test. It rejects quantified
  string binders because an unrestricted list can contain larger numbers.
  String literals are decoded directly into code units. A scalar outside
  the BMP in an SMT escape is rejected because expanding it would change
  the length of that SMT literal.
  Equality, concatenation, length, indexing, substrings, prefix and suffix
  tests, containment and first-match search are expressed directly in
  the regenerated statement. This keeps the semantics covered by the
  proof checker even when users edit their proof files. `str.substr`
  returns the empty list on a negative start and otherwise takes the
  requested count after dropping the start. Negative counts become zero.
  `str.at` takes one unit. `str.indexof` scans indices from the requested
  start through the length inclusive so an empty needle can match the
  final boundary. Negative starts and missing matches return `-1`.

- **A20. Opt-in IEEE 754 mode (`--float`, `[check] float`, MCP `float`).** It
  is one switch per run, not a per-function tag, so a file is never half in one
  model and the cross-function `@requires`/`@ensures` stay in one sort.
  Modelled: `number` is `(_ FloatingPoint 11 53)` with rounding mode RNE;
  `+ - * /` are `fp.add/sub/mul/div`; unary minus is `fp.neg`; `<`, `<=`, `>`,
  `>=`, `===`, `!==` are `fp.lt/leq/gt/geq/eq` (so `NaN !== NaN` and
  `0 === -0`, as in JS; `Object.is` is not modelled); literals are exact bit
  patterns; `NaN`, `Infinity`, `-0`; `Number.isNaN`, `Number.isFinite`,
  `Number.isInteger` (finite and equal to its truncation). Division by zero is
  not an obligation in float mode: it yields `±Infinity`/`NaN`, which are
  values now. It remains an obligation in Real mode.

  **Exact integers in float mode.** Array lengths are bounded by 2^32−1
  and input string lengths by 2^53−1. Lengths, indices and small integer
  constants can use SMT `Int` so that ordinary array loops remain tractable.
  This representation has only positive zero. Integer constant expressions
  round to binary64 at every arithmetic step. Symbolic negation and products
  use floating-point operations to preserve negative zero. Symbolic sums and
  differences between two exact integers may stay in `Int` with an obligation
  that the result lies in [−2^53, 2^53]. A quantified formula can reuse this
  fact once checked for an arbitrary index. Assumed callee contracts use
  floating point where such a check is unavailable.
  An integer loop variable in this representation must fit it again at every
  back edge, including after a `continue`. A double assigned to such a variable
  must be integral, in range and different from −0. Some correct programs
  therefore fail these sufficient conditions. Double-valued `@decreases`
  measures must be proved finite and integral. Their strict decrease is checked
  after rounding, so an increment absorbed at 2^53 cannot prove termination.
  A `number` parameter or call result remains a double even with
  `Number.isInteger`. Numeric literal types containing 0 admit either zero sign.
  Large JSDoc numeric literals round to binary64. Discriminant tags outside
  [−2^53, 2^53] are rejected because rounding could merge distinct variants.
  Indexing with a double requires proving it is an integer in `[0, length)`
  (`fp.roundToIntegral` equals itself, not infinite), then uses
  `to_int(fp.to_real x)`. `forall`/`exists` ranges compare doubles to the Int
  bound variable and require all indices in range to fit [−2^53, 2^53].
  `Math.*` and `%` are covered by A23 (only the subset listed
  there). Not modelled: `**`, `toFixed`, `parseFloat`,
  number-to-string conversion outside A27, `Object.is`, NaN payloads, and
  anything outside doubles (x87 extended precision, `float32` via
  `Math.fround`). Z3's
  bit-blasting makes `fp.mul`/`fp.div` goals slow (`x * 0.1 * 10 === x`
  times out at 10 s), so keep contracts bounded and small. Lean export is not
  implemented for `FloatingPoint`.
- **A22. Arrays are values; only unaliased local arrays are mutated.** An
  array is one SMT `(Array Int sort)` per scalar leaf of its element type plus
  one shared `Int` length; an array of objects has one column per field (A18).
  `number` elements are `Real` (`Float64` with `--float`). String columns
  carry the UTF-16 range fact (A16) for every element. Since an array is an
  SMT term, `xs[i] = v`, `push` and `pop` rebind the variable to a new term
  (`store`, length +/- 1). That is sound only if no other name sees the old
  array, so: parameters are never mutated; a variable counts as mutable only
  if bound to a fresh array (literal, `new Array(n).fill(v)`, `slice()`, a
  call); `const b = a` of a mutable array, putting one inside an object
  literal, and re-pointing a mutable variable at an alias are rejected; a
  returned array (or object holding one) must be fresh, so that a callee
  result never aliases a caller's array. Type annotations, field access and
  the branches of `??` and `?:` can preserve an existing reference. Calls
  accepting or returning arrays or objects must target a verified function
  so the callee's mutation and freshness rules are checked too. A `void`
  call cannot stand for a value. Assumptions: `xs[i] = v` requires `0 <= i < length`
  (JS would extend the array, not modelled); `pop` requires a non-empty array;
  `new Array(n)` requires an integer `0 <= n < 2^32`; the 2^32-1 length limit
  is checked on `push` in float mode only. Stale elements are unobservable.
  Loops that mutate an array forget it (fresh array and length)
  and keep only the `@invariant`s. Object fields remain immutable. Lean
  export reports an unsupported sort for `Bool` columns and for
  `store`/constant arrays instead of translating them.
- **A23. `break`, `continue`, `%` and `Math.*`.**
  *Control flow.* `continue` runs the `for` update (kept apart from the body in
  the IR for this reason) and then must re-establish every invariant, exactly
  like falling off the end of the body. `break` ends the path with the state it
  has: the negated loop condition is *not* assumed, and the invariants are not
  assumed either (they may be broken mid-iteration); what follows the loop is
  checked once for the normal exit and once per `break`. Variables declared in
  the loop go out of scope on `break`. Labels are rejected; `break` and
  `continue` bind to the innermost loop.
  *`%`.* JavaScript remainder: the sign follows the dividend,
  `a % b = a >= 0 ? mod(a, b) : -mod(-a, b)` with SMT-LIB `mod` (which is
  non-negative for either sign of `b`). It is an obligation that `b` is not 0
  (as for `/`). In Real mode `%` is only modelled on integers: an operand
  that is not already an `Int` gets an obligation `is_int` ("left/right operand
  of `%` is an integer"), so state `Number.isInteger(x)` in the contract; a
  fractional remainder (`5.5 % 2`) is out of scope. The result is an `Int`.
  In float mode both operands must already be exact integers (literals,
  lengths, counters); `x % 0` is NaN and a zero remainder of a negative
  dividend is `-0`. A general double remainder (an `fmod`) is rejected
  (`fp.rem` is the IEEE remainder, which differs).
  *`Math`.* `abs`, `min`, `max` (two or more arguments), `floor`, `ceil`,
  `trunc`. Real mode: `abs`/`min`/`max` are `ite` terms (Int when all operands
  are), `floor = to_int`, `ceil = -to_int(-x)`, `trunc` by sign; the last
  three give an `Int`. Float mode: `abs` is `fp.abs`; `min`/`max` are `ite`
  chains with JS semantics (NaN if any operand is NaN; `-0 < +0`), because
  `fp.min`/`fp.max` differ on both; `floor`/`ceil`/`trunc` are
  `fp.roundToIntegral` with RTN/RTP/RTZ (NaN, infinities and `-0` come out as
  in JS). Other `Math.*` functions are rejected. Lean export translates `mod`
  (to `%`, `Int.emod`) and `to_int`; float obligations are still not exported.
- **A24. Termination is opt-in, via `@decreases`.** A loop may carry one
  `@decreases EXPR` (above the loop beside `@invariant`; a `// @decreases`
  comment in `.ts`/`.js`). `EXPR` must be integer-valued. In default mode
  it must have sort `Int` (state `Number.isInteger` for the variables it
  uses). In float mode, double-valued measures require the additional
  finiteness and integrality checks in A20. Obligations, assuming
  the invariants and the loop condition at the start of an arbitrary iteration
  with measure `m0`: `m0 >= 0`, and at every way of reaching the next iteration
  (end of body, each `continue`, after the `for` update) `m1 < m0`. Together
  with integrality this is a well-founded argument. `break` and `return`
  need nothing. A function is reported as `terminates` only if every loop has
  `@decreases`, it is not recursive (no call-graph cycle), and everything it
  calls is likewise terminating and, if it has loops, verified. Calls are still
  checked modularly, so the claim is "given the callees' contracts". Loops
  without `@decreases` stay partial correctness. `shakeits check
  --require-termination` (`[check] require_termination`) fails functions that
  cannot be reported as terminating. Recursion: see A25.
- **A25. Recursion terminates through a function-level `@decreases`.** Calls
  to verified functions are modular (A8), so recursion needs no extra rule for
  correctness: the callee's `@ensures` is the induction hypothesis. For
  termination, a function-level `@decreases EXPR` (beside `@requires`, or in
  its JSDoc) is an integer measure over the parameters. In every function of a
  strongly connected component of the call graph (a function that calls itself
  is a component of one), each call to a member of the same component gets two
  obligations, under the caller's `@requires`, the path to the call and the
  callee's `@requires` at the arguments: the callee's measure evaluated at the
  arguments is `>= 0`, and strictly less than the caller's measure at entry.
  This is the standard rule and is sound only because every member declares a
  measure; the measures need not share a shape, but they are compared as
  integers, so they must be comparable in meaning. If any member of the
  component has no `@decreases` (or is not verified), none of them is reported
  as terminating. Calls leaving the component need no obligation (the callee
  terminates on its own, checked by the DFS of A24). Loops inside a recursive
  function keep their own `@decreases`; the entry measure is a function of the
  parameters' entry values, so it stays valid inside loops. The call graph
  includes calls in array literals and both arguments of array construction.
  Calls in contracts must have a finite expansion. An assumption which
  refers back to itself through another contract is rejected.
- **A26. Optional values, literal unions and discriminated unions are
  flattened values, and narrowing is just the path condition.** `T | undefined`
  (including `x?: T`) and `T | null` each carry a presence flag (SMT Bool),
  the kind of absence and the payload of `T`, flattened like objects (A18).
  When the flag is false the payload is ignored. Only `undefined` represents
  an omitted argument or field. Strict equality distinguishes the two values,
  and `typeof null` is `"object"`. Loose equality with either literal, `??`
  and `?.` test for both. Each `?.` skips the rest of its chain on absence,
  yielding `undefined`. An ordinary `.` within that chain still requires
  a present receiver whenever it executes. A nullable field read through
  `?.` can therefore produce two nested flags, one for the skipped access
  and one for the field itself. A declared type admitting both kinds of
  absence is rejected, including through aliases or `?` declarations.
  Where a definite value is needed, the verifier emits obligations that
  all applicable flags hold. `if (x !== undefined)`, `@requires`,
  `&&` and `?:` all put the condition on the path, and the obligation is
  discharged under it, so any proof Z3 can do works. A literal union is a
  String, Int or Float64 (A20) with `t = l1 or t = l2 ...`, assumed for
  parameters, fields and call results and an obligation wherever a value flows
  into a declared type (return, argument, `const x: T = e`, assignment to an
  optional variable). A discriminated union is its tag (a literal union) plus
  the fields of every variant, one constant each (`p_s~i__f`); reading a field
  of only some variants is an obligation that the tag selects one of them, and
  a field shared by several is an `ite` over the tag. A union value is built
  from an object literal whose tag is a literal; the other variants' fields are
  fresh constants. `switch` is lowered to an if/else chain (cases must end in
  `break` or `return`, no fallthrough), so an exhaustive `switch` needs no
  `default`: the unmatched path contradicts the tag's membership fact. Arrays
  cannot hold optional or union elements, and these values introduce no new
  SMT sort, so Lean export behaves as before.

- **A27. More string methods, with JS semantics.** All live in
  `crates/shakeits_verify/src/strings.rs`; JS-exact results are checked against
  Node in `tests/js_strings.tsv`. Index arguments must be *integers* (an
  obligation; JS would truncate fractions and read `NaN` as 0). Where a method
  needs unknowns, they are fresh solver constants that are *functionally*
  defined (one value for every input), so a path never becomes vacuous.
  - `slice(a, b)`: each index is `a < 0 ? max(len + a, 0) : min(a, len)`, result
    `str.substr s from (to - from)` (empty when `from >= to`). `substring`
    clamps to `[0, len]` (negatives are 0) and swaps so `from <= to`.
  - `at(i)`: `k = i < 0 ? len + i : i`; `0 <= k < len` is an obligation (JS gives
    `undefined` otherwise; unions are not modelled).
  - `lastIndexOf(t)`: a fresh `r` with `r = -1` if `t` is absent, else the
    largest `r <= len - |t|` with `s[r..r+|t|) = t` (so `""` gives `len`).
  - `repeat(n)`: only an integer literal `0..=256`, unrolled; a symbolic count
    makes `len * n` nonlinear. `padStart`/`padEnd(n, pad)`: only a literal non-empty
    `pad` (default `" "`); the fill is a fresh string of length `max(n - len, 0)` in
    `pad* . (proper prefix of pad)`, which fixes it uniquely.
  - `trim*`: `s = p ++ r ++ q` (`trimStart` drops `q`, `trimEnd` drops `p`) with
    fresh strings, `p, q` in `WS*`, and `r` empty, or starting and/or ending with a
    non-WS unit (`re.comp`). `r` is unique and a decomposition always exists.
    `WS` is ECMAScript WhiteSpace plus LineTerminator: U+0009-000D, U+0020, U+00A0,
    U+1680, U+2000-200A, U+2028, U+2029, U+202F, U+205F, U+3000, U+FEFF (not
    U+0085, U+180E or U+200B).
  - `toUpperCase`/`toLowerCase`: only for ASCII. There is an obligation
    `s in [\x00-\x7f]*` (state `isAscii(s)`, a contract predicate), and the
    result is 26 nested `str.replace_all`. A per-index quantifier encoding was
    tried and timed out on idempotence, which the chain proves quickly; reasoning
    about individual characters of the result may still time out.
  - `replace(a, b)`: `str.replace` (first match; an empty `a` prepends, as in JS).
    `replaceAll(a, b)`: `str.replace_all`, which leaves the string alone for an
    empty pattern where JS inserts `b` everywhere, so a non-empty pattern is an
    obligation (free for a non-empty literal). A `$` in `b` triggers JS
    replacement patterns (`$&`, `$1`, `$$`): a literal `b` with `$` is rejected,
    any other `b` carries the obligation `!b.includes("$")`.
  - `String(x)` and `${x}`: strings are themselves, booleans `"true"`/`"false"`,
    numbers must be integers with `|n| <= 2^53` (obligations; beyond that JS
    prints rounded digits or exponents) and give `str.from_int` of `|n|` with a
    `-` prefix for negatives (`-0` prints `"0"`, as in JS). The digit count is
    stated explicitly in the path because Z3 reasons poorly about `str.from_int`.
    Floating point (fractions, `NaN`, `Infinity`) is rejected.
  - `split` is modelled in A28. Regular expressions,
    `localeCompare`, `normalize` and non-ASCII case mapping are not modelled.
  - Lean export supports the list operations in A19, including obligations
    where `repeat` has been unrolled to concatenation. Unsupported operators
    in a hypothesis or goal prevent export of the whole obligation. These
    include replacements, integer-to-string conversion, string ordering,
    and regexes other than a repeated code-unit range.
- **A28. `xs.slice(a, b)` and `s.split(sep)`.** Both live in
  `crates/shakeits_verify/src/strings.rs` and return a *fresh* array (so the
  result may be mutated and returned, A22); the source is never touched.
  - `xs.slice(a, b?)` on arrays: indices are integers (an obligation) resolved
    as in A27 (`a < 0 ? max(len + a, 0) : min(a, len)`; `b` defaults to `len`),
    `n = max(to - from, 0)`. The result is a fresh column set `r` with the path
    fact `forall k. 0 <= k < n => r[k] = xs[from + k]` (per column for objects)
    and length `n`; elements at `k >= n` are unconstrained and unobservable.
    `xs.slice()` still returns the array itself. Nested arrays do not exist (A22).
  - `s.split(sep)`: `sep` must be a string term (regular expressions,
    `undefined` and the `limit` argument are rejected with an error); `s.split()`
    is `[s]`. Otherwise a fresh string array `p`, an auxiliary `Array Int Int`
    `e` and length `n` are *uniquely* determined by: for a non-empty `sep`,
    `n >= 1`, `e[0] = 0`, and for `k < n - 1` with `i = indexof(s, sep, e[k])`:
    `i >= 0`, `p[k] = substr(s, e[k], i - e[k])`, `e[k+1] = i + |sep|`; then
    `indexof(s, sep, e[n-1]) = -1` and `p[n-1] = s[e[n-1]..]`. This is JS's
    left-to-right, non-overlapping scan (`"aaa".split("aa")` is `["", "a"]`,
    `"".split(",")` is `[""]`). For `sep = ""` (decided by an `ite` unless `sep`
    is a literal) `n = |s|` and `p[k] = s[k]`, so `"".split("")` is `[]`. The
    solver sees one universally quantified fact, so proofs about `.length`,
    `result[i]` and `forall` over the pieces usually succeed, but *refuting* a
    symbolic claim (finding a counterexample) can time out; that is reported as
    unknown, never as proved. Pieces are substrings of `s`, hence BMP-only (A16).
  - Not modelled and rejected: `split(sep, limit)`, a regular-expression or
    non-string separator, `slice` with more than two arguments or with
    fractional / `NaN` indices (the integer obligation fails, as in A27), and
    `concat`, `splice`, `join` and the other array methods. Lean export treats
    string columns as `ℤ → List ℕ` and split offsets as `ℤ → ℤ` (A19, A22).

- **A29. Class methods are functions over an immutable `this` object.**
  A method of a `class` declaration (also `export class`) is verified like a
  top-level function named `Class.method`. An instance method gets an extra
  parameter `this`, an object (A18, flattened) whose fields are the class's
  instance properties in declaration order, typed by their annotations (`.js`:
  `/** @type {T} */`; no annotation is an error); `this.f` in contracts and
  code is a field read. A static method has no `this` (using it is an error).
  Fields are immutable as in A18, so assigning `this.f` outside the
  constructor is rejected, and the state seen on exit equals the state on
  entry. Whether a class is touched at all follows functions: a class with no
  contract on any method and no `@invariant` is ignored (it may use any
  TypeScript); otherwise every problem in it is an error and a contracted
  method is never skipped silently.
  - *Class invariant.* `@invariant e` on the class (written over `this`) is
    appended to every instance method as a precondition and a postcondition,
    and to the constructor as a postcondition. The only variables in the
    invariant are `this` and locally bound quantifier indices. Constructor
    and method parameters are out of scope even if they share a name.
    Because an unverified method
    could break it, a class with an invariant verifies every instance method,
    contract or not, requires an explicit constructor, and rejects property
    initialisers and getters/setters.
  - *Constructor.* Lowered to a function returning the object: its body may
    only hold `const`/`let` declarations and `this.f = e;`, once per declared
    field, and `this` is not readable in it. `this` in its `@ensures` and in the
    invariant means the constructed object (`result`). Each assignment saves
    its value immediately, so a later `const last = xs.pop()` cannot change a
    length already stored in a field. Array fields require fresh values such
    as `xs.slice()` to prevent aliasing. Parameter properties
    (`constructor(public x: number)`) are rejected.
  - *Rejected:* calls between methods (`this.m()`, `C.m()`), since a call would
    need the callee's contract with `this` threaded through; `extends` and
    generic classes (subclasses may add fields and override methods); private
    `#x` fields; `accessor` fields; computed method names. Static properties
    are not modelled and cannot be named in contracts. `@context` blocks on
    methods are not tracked.
  - *Trusted:* objects of a class type cannot be a parameter, so nothing in
    verified code can mutate an instance behind a verified method's back.
    Unverified code outside the verified subset can, and the invariant says
    nothing about it.

- **A30. Compiler types belong to the checked input.** In `--typed` mode the
  CLI, editor and MCP send the original text to a fresh tsc-rs process
  (A6 preserves byte offsets for native files). For signatures we match
  the absolute path, input length, change detector, identifier names and
  byte spans. Only the first, uninstrumented program can supply types.
  Project inputs share a program, including unsaved buffers. A second
  in-memory compilation inserts contract checks and a required diagnostic
  at a known position in each instrumented module. Each global script
  gets a separate predicate check to isolate its synthetic declarations.
  Errors in the original program, its
  imports or its predicates block verification. Only unused declarations
  generated by the instrumentation can ignore TS6133. See the [compiler
  protocol](typed-frontend.md). The compiler executable and the file
  system holding its dependencies are trusted throughout all passes.

- **A31. Built-ins require their original binding.** The syntax pass tracks
  local and imported bindings, including hoisted variables, in source scopes.
  A locally defined `Math.abs` or `String` cannot be given the built-in's
  semantics. The same rule applies to contract helpers and type references
  such as `Array<T>`. A quantifier cannot rebind a proof name such as
  `result`. Checks on predicates refer to the scope of the original contract.
  We still assume standard library objects have their ordinary behavior at
  runtime. Replacing globals or modifying prototypes is outside the model.

- **A32. Block-local values expire at the end of their scope.** Lowering
  inserts a scope exit for lexical declarations in a block, a switch arm
  or a `for` initializer. A normal exit removes just those bindings and
  their array ownership. A `break` or `continue` leaves the body before
  the loop update, invariant checks or continuation, keeping only bindings
  that were visible at the loop head. Mutations of outer values survive.
  A name declared at module level must never inherit a block's value.

- **A33. Check both ends of a value reference.** In typed bodies the
  compiler resolves a variable use to a declaration. Match each spelling
  and both token spans against the original syntax and the innermost
  binding. A module value also needs a matching primitive literal in an
  earlier top-level `const` statement. Never infer its value from a type,
  an import, a cast or an independently parsed contract. Proofs assume the
  module has finished initializing before the verified call. In particular,
  execution through cyclic imports during initialization is outside the
  model.

- **A34. Both parsers must agree on typed bodies.** The compiler and the
  proof parser independently project the implementation into a [shared
  sequence of operations](../crates/shakeits_body/src/lib.rs). Compare
  every node, including the start position, values, operator and child
  counts. The projection omits types, which the compiler checks separately.
  A second comparison covers the proof instructions, including variable
  lifetimes, inserted checks, source lines and the exact bits of numerical
  literals. Only matching compiler-derived instructions enter verification.
  Both translations share the source contracts, checked bindings and type
  model. Agreement cannot detect an error shared by both paths.

## Open questions

- Lean 4, Z3, or both in layers? Current answer: Z3 first, and obligations it
  cannot close are exported to Lean 4 and the finished proofs are checked back (A19).
- Compete or collaborate with [LemmaScript](https://github.com/midspiral/LemmaScript)?
- How far should the pinned compiler take over lowering? The current
  [tsc-rs integration](tsc-rs.md) uses the binder and checker without a fork.
- Integers: a branded `int` type, or always `Number.isInteger` in contracts?
- Should `shakeits build` call an LLM itself to refresh stale contexts, or
  leave that to an agent through the MCP server?
