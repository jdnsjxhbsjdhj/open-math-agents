import OMAReductions.R_mo_300962_R1
import Mathlib

open OMA.S_mo_300962

/-! Split at the least admissible value. -/

namespace OMA.R_mo_300962_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1<n → ((4*n+1)%5=2 ∨ (4*n+1)%5=3) → (∀ j x y : ℕ,4*n+1≠4*(1+5^j)+x^2+y^2) → n = 2 → ∃ c d x y : ℕ,2*(4*n+1)=40*(5^c+5^d)+x^2+25*y^2
def H2 : Prop := ∀ n : ℕ, 1<n → ((4*n+1)%5=2 ∨ (4*n+1)%5=3) → (∀ j x y : ℕ,4*n+1≠4*(1+5^j)+x^2+y^2) → n ≠ 2 → ∃ c d x y : ℕ,2*(4*n+1)=40*(5^c+5^d)+x^2+25*y^2
theorem main : H1 → H2 → OMA.R_mo_300962_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 2
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_mo_300962_R1_H2_R1
