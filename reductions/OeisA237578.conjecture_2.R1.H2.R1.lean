import OMAReductions.R_OeisA237578_conjecture_2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA237578_conjecture_2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → OeisA237578.a n = 1 → n = 5 ∨ n = 8 ∨ n = 13

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → OeisA237578.a n = 1 → n = 5 ∨ n = 8 ∨ n = 13

theorem main : H1 → H2 → OMA.R_OeisA237578_conjecture_2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA237578_conjecture_2_R1_H2_R1
