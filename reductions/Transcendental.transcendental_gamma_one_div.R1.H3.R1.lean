import OMAReductions.R_Transcendental_transcendental_gamma_one_div_R1

/-!
Split H3 interval 5 ≤ n at n = 305.
-/

namespace OMA.R_Transcendental_transcendental_gamma_one_div_R1_H3_R1

open Polynomial Complex Finset MeasureTheory

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → n ≠ 6 → Transcendental ℚ (1 / (n : ℝ)).Gamma

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → n ≠ 6 → Transcendental ℚ (1 / (n : ℝ)).Gamma

theorem main : H1 → H2 → OMA.R_Transcendental_transcendental_gamma_one_div_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Transcendental_transcendental_gamma_one_div_R1_H3_R1
