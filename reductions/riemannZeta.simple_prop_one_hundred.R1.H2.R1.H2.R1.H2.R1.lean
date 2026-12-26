import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1

/-!
Split H2 at j = 300.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1

open ZetaZeros

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    2 ^ j * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ Nd riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    2 ^ j * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ Nd riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1_H2_R1
