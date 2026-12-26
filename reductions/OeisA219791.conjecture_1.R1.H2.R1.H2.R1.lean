import OMAReductions.R_OeisA219791_conjecture_1_R1_H2_R1

/-!
Split H2 interval 2500000 ≤ m at m = 2501000.
-/

namespace OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 2500000 ≤ m → m ≤ 2501000 → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m * (m + 1) - d * (d + 1)) ^ 2 + 1)

def H2 : Prop :=
  ∀ m : ℕ, 2501000 < m → ∃ d : ℕ, d < m ∧ Nat.Prime (16 * (m * (m + 1) - d * (d + 1)) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_OeisA219791_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 2501000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA219791_conjecture_1_R1_H2_R1_H2_R1
