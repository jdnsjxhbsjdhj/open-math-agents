import OMAReductions.R_OeisA238902_conjecture_1_R3

/-!
Split H1 interval 0 < n at n = 32768.
-/

namespace OMA.R_OeisA238902_conjecture_1_R3_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 32768 → n < 65536 → 0 < OeisA238902.a n

def H2 : Prop :=
  ∀ n : ℕ, 32768 < n → n < 65536 → 0 < OeisA238902.a n

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_1_R3.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 32768
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA238902_conjecture_1_R3_H1_R1
