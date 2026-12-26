import OMAReductions.R_OeisA218585_conjecture_1_R2
import Mathlib
namespace OMA.R_OeisA218585_conjecture_1_R2_H2_R1
def H1 : Prop := ∀ n : ℕ, 100 < n → n = 101 → 0 < OeisA218585.a n
def H2 : Prop := ∀ n : ℕ, 100 < n → n ≠ 101 → 0 < OeisA218585.a n
theorem main : H1 → H2 → OMA.R_OeisA218585_conjecture_1_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 101
  · exact h1 n hn h
  · exact h2 n hn h
end OMA.R_OeisA218585_conjecture_1_R2_H2_R1
