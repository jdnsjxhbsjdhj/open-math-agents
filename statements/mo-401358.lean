import Mathlib

/-!
# Subexponential Torsion Growth Criterion for Towers of Congruence Subgroups

Source: https://mathoverflow.net/questions/401358 (question body on the
Bergeron–Venkatesh Conjecture 1.3 predicting
`lim_{N → ∞} log |H^i(X_{Γ_N}, ℤ)_tors| / [Γ : Γ_N] = 0`).

This statement formalizes two exact quantitative criteria for sequences
`T I : ℕ → ℕ` (representing `|H^i(X_{Γ_N}, ℤ)_tors|` and `[Γ : Γ_N]`):
1. **Polynomial torsion growth implies vanishing normalized log-torsion:** if
   `1 ≤ T N`, `1 ≤ I N`, `Filter.Tendsto I Filter.atTop Filter.atTop`, and
   `(T N : ℝ) ≤ C * (I N : ℝ) ^ k` for fixed `C : ℝ` (`1 ≤ C`) and `k : ℕ`, then
   `Filter.Tendsto (fun N ↦ Real.log (T N : ℝ) / (I N : ℝ)) Filter.atTop (nhds 0)`.
2. **Explicit `√x` upper bound for `log x`:** for every `x : ℝ` with `0 < x`,
   `Real.log x ≤ 2 * Real.sqrt x` (and hence for `1 ≤ x`,
   `0 ≤ Real.log x / x ∧ Real.log x / x ≤ 2 / Real.sqrt x`), together with the
   submultiplicative bound `1 ≤ T ≤ B ^ m → Real.log T / I ≤ m * Real.log B / I`.

What is not formalized: cohomology of locally symmetric spaces `X_{Γ_N}`,
analytic torsion, or the Bergeron–Venkatesh conjecture itself.

Credit: @yhay81
-/

namespace OMA.S_mo_401358

theorem main : (∀ (x : ℝ), 0 < x → Real.log x ≤ 2 * Real.sqrt x ∧ (1 ≤ x → 0 ≤ Real.log x / x ∧ Real.log x / x ≤ 2 / Real.sqrt x)) ∧ (∀ (T B m : ℕ) (I : ℝ), 1 ≤ T → 1 ≤ B → 0 < I → T ≤ B ^ m → Real.log (T : ℝ) / I ≤ (m : ℝ) * Real.log (B : ℝ) / I) ∧ (∀ (T I : ℕ → ℕ) (C : ℝ) (k : ℕ), 1 ≤ C → (∀ N, 1 ≤ T N) → (∀ N, 1 ≤ I N) → (∀ N, (T N : ℝ) ≤ C * (I N : ℝ) ^ k) → Filter.Tendsto I Filter.atTop Filter.atTop → Filter.Tendsto (fun N ↦ Real.log (T N : ℝ) / (I N : ℝ)) Filter.atTop (nhds 0)) := by sorry

end OMA.S_mo_401358
