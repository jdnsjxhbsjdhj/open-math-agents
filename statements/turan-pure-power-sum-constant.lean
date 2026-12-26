import Mathlib

/-!
# Exact value of Turán's pure power sum constant (Erdős #519)

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/42a.md
Credit: @IamSteveV
-/

namespace OMA.S_turan_pure_power_sum_constant

open Filter

/-- `R n`: the minimum, over `n` complex numbers of modulus at most `1` and at least one of
modulus exactly `1`, of the largest power sum `|∑ zᵢᵏ|` for `1 ≤ k ≤ n`. -/
noncomputable def R (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ (∃ i, ‖z i‖ = 1) ∧
    r = ⨆ k ∈ Finset.Icc 1 n, ‖∑ i, z i ^ k‖}

/-- Turán's pure power sum constant `C₄₂ = limsup_{n→∞} R n` (Erdős Problem #519). Its exact
value is open; the best recorded bounds (per Terence Tao's optimization-constants repository,
`constants/42a.md`, checked 1 December 2026) place it in `[0.501, 0.6863607438]`. -/
theorem main : (0.501 : ℝ) ≤ limsup R atTop ∧ limsup R atTop ≤ 0.6863607438 := by
  sorry

end OMA.S_turan_pure_power_sum_constant
