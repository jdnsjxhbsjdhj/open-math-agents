import OMAReductions.R_OeisA228425_conjecture_1_R1_H2_R1

/-!
Split H1 interval 100 ≤ m at m = 400.
-/

namespace OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 100 ≤ m → m ≤ 400 → ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2))

def H2 : Prop :=
  ∀ m : ℕ, 400 < m → ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2))

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 400
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1
