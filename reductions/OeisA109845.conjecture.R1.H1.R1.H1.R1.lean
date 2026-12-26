import OMAReductions.R_OeisA109845_conjecture_R1_H1_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1

open OeisA109845

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → ∃ n > b, 1 < a n ∧ (2 : ZMod (a n)) ^ (a n - 1) = 1

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∃ n > b, 1 < a n ∧ (2 : ZMod (a n)) ^ (a n - 1) = 1

theorem main : H1 → H2 → OMA.R_OeisA109845_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_OeisA109845_conjecture_R1_H1_R1_H1_R1
