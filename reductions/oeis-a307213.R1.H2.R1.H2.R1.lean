import OMAReductions.R_oeis_a307213_R1_H2_R1

/-!
Split tail 16248076806 < j at j = 16248077806.
-/

namespace OMA.R_oeis_a307213_R1_H2_R1_H2_R1

open OMA.S_oeis_a307213 (start)

def H1 : Prop :=
  ∀ j : ℕ, 16248076806 < j → j ≤ 16248077806 → ∃ p : ℕ, p.Prime ∧ start j ≤ p ∧ p < start j + (j + 3)

def H2 : Prop :=
  ∀ j : ℕ, 16248077806 < j → ∃ p : ℕ, p.Prime ∧ start j ≤ p ∧ p < start j + (j + 3)

theorem main : H1 → H2 → OMA.R_oeis_a307213_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 16248077806
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a307213_R1_H2_R1_H2_R1
