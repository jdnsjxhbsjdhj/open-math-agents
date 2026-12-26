import OMAReductions.R_oeis_a091508_R1_H2_R1_H2_R1

/-!
Split H1 interval 149 ≤ m at m = 449.
-/

namespace OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a091508

def H1 : Prop :=
  ∀ m : ℕ, 149 ≤ m → m ≤ 449 → (m % 6 = 3 ∨ m % 6 = 5) → ∃ j, b m j = 1

def H2 : Prop :=
  ∀ m : ℕ, 449 < m → (m % 6 = 3 ∨ m % 6 = 5) → ∃ j, b m j = 1

theorem main : H1 → H2 → OMA.R_oeis_a091508_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 449
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a091508_R1_H2_R1_H2_R1_H1_R1
