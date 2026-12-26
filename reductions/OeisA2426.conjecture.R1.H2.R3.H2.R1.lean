import OMAReductions.R_OeisA2426_conjecture_R1_H2_R3
import Mathlib

open Polynomial Finset OeisA2426

/-! Split at the least admissible value. -/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R3_H2_R1

def H1 : Prop := ∀ n : ℕ, 3 < n → ¬ n.Prime → ¬ 3 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) → n = 4 → ¬ a n ≡ 1 [MOD n^2]
def H2 : Prop := ∀ n : ℕ, 3 < n → ¬ n.Prime → ¬ 3 ∣ n → (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) → n ≠ 4 → ¬ a n ≡ 1 [MOD n^2]
theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1_H2_R3.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  intro h4
  by_cases h : n = 4
  · exact hA n h1 h2 h3 h4 h
  · exact hB n h1 h2 h3 h4 h
end OMA.R_OeisA2426_conjecture_R1_H2_R3_H2_R1
