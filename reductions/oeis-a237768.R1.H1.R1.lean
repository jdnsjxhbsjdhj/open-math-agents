import OMAReductions.R_oeis_a237768_R1
import Mathlib

open OMA.S_oeis_a237768

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a237768_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 81 < n → n = 82 → 0 < a n
def H2 : Prop := ∀ n : ℕ, 81 < n → n ≠ 82 → 0 < a n
theorem main : H1 → H2 → OMA.R_oeis_a237768_R1.H1 := by
  intro hA hB n hc
  by_cases h : n = 82
  · exact hA n hc h
  · exact hB n hc h
end OMA.R_oeis_a237768_R1_H1_R1
