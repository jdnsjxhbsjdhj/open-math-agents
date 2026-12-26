import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R1

open ZetaZeros

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (k + 1) * N riemannZeta T (2 * T) ≤ (k + 2) * Ns riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2_H2_R1
