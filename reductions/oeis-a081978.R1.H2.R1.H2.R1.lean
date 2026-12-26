import OMAReductions.R_oeis_a081978_R1_H2_R1

/-!
Split tail 50 < j at j = 350.
-/

namespace OMA.R_oeis_a081978_R1_H2_R1_H2_R1

open OMA.S_oeis_a081978

def H1 : Prop :=
  ∀ j : ℕ, 50 < j → j ≤ 350 → ¬ j.Prime → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (2*u = v+1 ∨ v = 2*u+1) ∧ u.divisors.card * v.divisors.card = 2*j

def H2 : Prop :=
  ∀ j : ℕ, 350 < j → ¬ j.Prime → ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (2*u = v+1 ∨ v = 2*u+1) ∧ u.divisors.card * v.divisors.card = 2*j

theorem main : H1 → H2 → OMA.R_oeis_a081978_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 350
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a081978_R1_H2_R1_H2_R1
