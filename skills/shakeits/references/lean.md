# Proving hard obligations in Lean 4

Use this when `shakeits check` prints `?` (Z3 timed out or said `unknown`) and
simplifying the contract or adding `@invariant`s did not help (see
`errors.md` first: most `?` are fixed by an integer invariant or a simpler
contract). Never use Lean for a `✗`: that obligation is false.

## Export

```sh
shakeits check --emit-lean lean/ path/to/file.sts
```

Only obligations Z3 did not prove are written (`--lean-all` writes all). `lean/`
is a Lake project: `lakefile.lean`, `lean-toolchain`, `README.md` and
`Obligations/<function>_<n>.lean`. Through MCP, call `shakeits_check` with
`lean: true`; the theorems come back in `structuredContent.lean`.

One-time setup in a trusted `lean/` project (Lake and Lean execute project
code). New projects pin both Lean and Mathlib to `v4.24.0`.

```sh
lake update
lake exe cache get
```

## Trying automatic proofs first

From the source directory, run `shakeits lean prove --json lean/ path/to/file.sts`.
The MCP equivalent is `shakeits_lean_prove` with `dir` and `path` or `source`
after you save the exported theorems under `Obligations/`. The command tries
arithmetic tactics including `omega`, `linarith` and `nlinarith`. Only untouched
exports with checked proofs are rewritten. A rerun rechecks these proofs.
Hand-written proofs are preserved for `lean check`. Refuted goals are rejected.
If no automatic proof passes or any attempt fails, exit status is 1. Read
each status, finish open goals by hand and check the whole file below.

## Reading a theorem

```lean
theorem max_8
    (p_xs : ℤ → ℝ) (p_xs__len : ℤ) (v3_m : ℝ) (v4_i : ℤ)   -- inputs and loop variables
    (h1 : (p_xs__len ≥ 0))                                   -- assumed facts
    (h6 : (v4_i < p_xs__len))
    : ((0 ≤ v4_i) ∧ (v4_i < p_xs__len)) := by                -- the claim
  sorry
```

- `p_x` is parameter `x`; `p_xs__len` is `xs.length`; `vN_x` a variable at some
  point of the loop; `qN_x` an unused quantifier witness.
- Array columns are functions of an integer index. Numeric columns use
  `ℤ → ℝ`, UTF-16 strings use `ℤ → List ℕ` and split offsets use `ℤ → ℤ`.
  A read such as `xs[i]` becomes `p_xs i`.
- Strings are `List ℕ` of UTF-16 code units. For example, `"😀"` becomes
  `[55357, 56832]`, and its first unit is `[55357]`. The range hypothesis
  `∀ c ∈ p_s, 0 ≤ c ∧ c ≤ 65535` lets the list contain lone surrogates.
  Length uses `Int.ofNat`. Substrings use `List.drop` and `List.take`, and
  first-match search uses `List.find?` on all candidate indices. Try
  `rfl` or `simp` for concrete lists. See `examples/lean_strings.sts` for
  five small obligations to export with `--lean-all`.
- `h1 ...` are the preconditions, path conditions and invariants; the goal is
  the claim. The doc comment names the function, source line and what is
  proved.
- Refuted files say `REFUTED` in the doc comment. Stop: fix the code or the
  contract and re-export.

## Writing the proof

1. Start with `intro` for `∀`/`→` goals, `obtain ⟨k, hk⟩ := h` for `∃`
   hypotheses, `refine ⟨?_, ?_⟩` or `constructor` for `∧`.
2. Pick the tactic by arithmetic: `omega` (integers, linear), `linarith` /
   `nlinarith [sq_nonneg (x - y), ...]` (reals), `positivity`, `field_simp`
   then `ring` (division), `simp` / `norm_num`, `exact?` to search.
3. `if` in a statement: `split_ifs`. Floors: `Int.floor_le`, `Int.lt_floor_add_one`.
4. Check often: `lake env lean Obligations/<name>.lean`, or let ShakeITS do it
   (below).

## Rules

- Do not change the statement (binders, hypotheses or goal). The proof must be
  of the exported theorem; a proof of a modified theorem proves nothing about
  the code. Do not add `axiom`s or leave `sorry`.
- Do not weaken a hypothesis away or assume extra ones. If the claim needs a
  fact that is missing, the contract (`@requires` / `@invariant`) is missing
  it: add it to the source, run `shakeits check` and export again.
- Re-exporting keeps proofs whose statement is unchanged. A changed statement
  overwrites the file. When upgrading, back up proofs or export to a fresh
  directory first, especially for decimals or integer subtraction.
- Done means: `lake build` succeeds with no `declaration uses 'sorry'` warning
  and `grep -rn sorry Obligations/` is empty.

## Checking back with ShakeITS

```sh
shakeits lean check lean/ path/to/file.sts     # per obligation, same files as the export
shakeits check --lean-proofs lean/ path/to/file.sts
```

`lean check` regenerates each statement and requires your file to state exactly
it, rejects `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/`implemented_by`,
and runs Lean (needs `lake` on PATH; `--require-lean` fails without it) allowing
only the axioms `propext`, `Classical.choice`, `Quot.sound`. Statuses: proved,
sorry, statement-mismatch, forbidden, lean-error, missing. A mismatch means you
changed the statement: restore it. `check --lean-proofs` counts a passing proof
as proved (`"proved_by": "lean"` in JSON). Through MCP: `shakeits_lean_check`
with `path` or `source` and `dir`.

## What ShakeITS does and does not guarantee

The Lean proof is checked back against the regenerated statement, but the
SMT-to-Lean translation is trusted (DESIGN.md, A19). Equality, concatenation,
length, indexing, substring, prefix, suffix, containment, first-match search
and repeated character ranges are supported. Unsupported operations such as
replacement, integer-to-string conversion or general regular expressions
cause an export warning even if they occur only in a hypothesis. Say in your
report which theorems `shakeits lean check` marks proved.
