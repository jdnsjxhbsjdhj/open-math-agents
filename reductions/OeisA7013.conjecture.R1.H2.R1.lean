import OMAReductions.R_OeisA7013_conjecture_R1
import Mathlib
namespace OMA.R_OeisA7013_conjecture_R1_H2_R1
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n = 5 → (OeisA7013.a n).Prime
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≠ 5 → (OeisA7013.a n).Prime
theorem main : H1 → H2 → OMA.R_OeisA7013_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 5
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA7013_conjecture_R1_H2_R1
