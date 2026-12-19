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

One-time setup in `lean/`:

```sh
lake update
cp .lake/packages/mathlib/lean-toolchain .
lake exe cache get
```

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
- Arrays are functions `ℤ → ℝ`: `xs[i]` is `p_xs i`.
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
- Re-exporting keeps a file whose statement is unchanged, so finished proofs
  survive; a changed statement overwrites the file.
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
SMT-to-Lean translation is trusted (DESIGN.md, A19). Obligations with strings
are not exported. Say in your report which theorems `shakeits lean check`
marks proved.
