import OMAReductions.R_OeisA119591_conjecture_R1_H2_R1

/-!
Split H1 interval 5 ≤ a at a = 305.
-/

namespace OMA.R_OeisA119591_conjecture_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a : ℕ, 5 ≤ a → a ≤ 305 → ∃ e : ℕ, e.Prime ∧ e % a = 1 ∧ (2 ^ e - 1).Prime

def H2 : Prop :=
  ∀ a : ℕ, 305 < a → ∃ e : ℕ, e.Prime ∧ e % a = 1 ∧ (2 ^ e - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA119591_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 a hlo
  by_cases hle : a ≤ 305
  · exact h1 a hlo hle
  · exact h2 a (by omega)

end OMA.R_OeisA119591_conjecture_R1_H2_R1_H1_R1
