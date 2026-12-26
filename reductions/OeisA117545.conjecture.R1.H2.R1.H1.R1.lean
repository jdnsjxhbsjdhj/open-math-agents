import OMAReductions.R_OeisA117545_conjecture_R1_H2_R1
import Mathlib

open Polynomial

/-! Split at the least admissible value. -/

namespace OMA.R_OeisA117545_conjecture_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → ¬ IsSquare n → ¬ (n - 1).Prime → ¬ (n + 1).Prime → n = 301 → ∃ k : ℕ, 2 < k ∧ ((cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime
def H2 : Prop := ∀ n : ℕ, 300 < n → ¬ IsSquare n → ¬ (n - 1).Prime → ¬ (n + 1).Prime → n ≠ 301 → ∃ k : ℕ, 2 < k ∧ ((cyclotomic k ℤ).eval (n : ℤ)).natAbs.Prime
theorem main : H1 → H2 → OMA.R_OeisA117545_conjecture_R1_H2_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  intro h4
  by_cases h : n = 301
  · exact hA n h1 h2 h3 h4 h
  · exact hB n h1 h2 h3 h4 h
end OMA.R_OeisA117545_conjecture_R1_H2_R1_H1_R1
