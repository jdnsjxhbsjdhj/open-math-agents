import OMAReductions.R_OeisA104320_conjecture_R2

/-!
Split H1 interval 15 < n at n = 315.
-/

namespace OMA.R_OeisA104320_conjecture_R2_H1_R1

open OeisA104320

def H1 : Prop :=
  ∀ n : ℕ, 15 < n → n ≤ 315 → Even n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 315 < n → Even n → 0 < a n

theorem main : H1 → H2 → OMA.R_OeisA104320_conjecture_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 315
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA104320_conjecture_R2_H1_R1
