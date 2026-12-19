import Mathlib

open Classical

set_option linter.unusedVariables false

/-- `max` (line 20): array index is within bounds.

Z3 could not decide this obligation.
-/
theorem max_8
    (p_xs : ℤ → ℝ)
    (p_xs__len : ℤ)
    (q1_k : ℤ)
    (q2_k : ℤ)
    (v3_m : ℝ)
    (v4_i : ℤ)
    (q5_k : ℤ)
    (q6_k : ℤ)
    (h1 : (p_xs__len ≥ 0))
    (h2 : (p_xs__len > 0))
    (h3 : ((True ∧ (1 ≤ v4_i)) ∧ (v4_i ≤ p_xs__len)))
    (h4 : (∀ (b5_k : ℤ), (((0 ≤ b5_k) ∧ (b5_k < v4_i)) → ((p_xs b5_k) ≤ v3_m))))
    (h5 : (∃ (b6_k : ℤ), (((0 ≤ b6_k) ∧ (b6_k < v4_i)) ∧ ((p_xs b6_k) = v3_m))))
    (h6 : (v4_i < p_xs__len))
    (h7 : ((p_xs v4_i) > v3_m))
    : ((0 ≤ v4_i) ∧ (v4_i < p_xs__len)) := by
  sorry
