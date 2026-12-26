import OMAReductions.R_oeis_a131658_R1

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a131658_R1_H1_R1

open PowerSeries OMA.S_oeis_a131658
open OMA.S_oeis_a131658 MirrorPrimeExtensions

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∃ u : ℕ, 0<u ∧
    (u : ℚ) = (n.factorial : ℚ)*omegaFactor n ∧ integralCoefficients n u

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ u : ℕ, 0<u ∧
    (u : ℚ) = (n.factorial : ℚ)*omegaFactor n ∧ integralCoefficients n u

theorem main : H1 → H2 → OMA.R_oeis_a131658_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a131658_R1_H1_R1
