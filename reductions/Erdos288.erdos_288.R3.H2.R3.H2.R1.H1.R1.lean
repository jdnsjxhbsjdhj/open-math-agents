import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1

/-!
Split H1 interval 65789 ≤ b at b = 66789.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ b : ℕ, 65789 ≤ b → b ≤ 66789 → ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p

def H2 : Prop :=
  ∀ b : ℕ, 66789 < b → ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H1 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 66789
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H1_R1
