import OMAReductions.R_oeis_a014015_R1_H1_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a014015_R1_H1_R2_H2_R1

open OMA.S_oeis_a014015
open scoped BigOperators
open OMA.S_oeis_a014015 A014015.WeightedTail
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ∑ i ∈ Finset.range m, (-Real.log (1 / r (20 + i) - (a (20 + i) : ℝ)) / (2 : ℝ) ^ (20 + i + 1)) ≤ (0.00003 : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∑ i ∈ Finset.range m, (-Real.log (1 / r (20 + i) - (a (20 + i) : ℝ)) / (2 : ℝ) ^ (20 + i + 1)) ≤ (0.00003 : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a014015_R1_H1_R2.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a014015_R1_H1_R2_H2_R1
