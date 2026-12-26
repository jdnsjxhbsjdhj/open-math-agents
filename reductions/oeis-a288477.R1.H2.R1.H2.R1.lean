import OMAReductions.R_oeis_a288477_R1_H2_R1
import Mathlib

open OMA.S_oeis_a288477

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a288477_R1_H2_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, m % 4 = 2 → 123685549479 ≤ m → m < 247371098958 → m = 123685549482 → ¬ Good m
def H2 : Prop := ∀ m : ℕ, m % 4 = 2 → 123685549479 ≤ m → m < 247371098958 → m ≠ 123685549482 → ¬ Good m
theorem main : H1 → H2 → OMA.R_oeis_a288477_R1_H2_R1.H2 := by
  intro hA hB m
  intro h1
  intro h2
  intro h3
  by_cases h : m = 123685549482
  · exact hA m h1 h2 h3 h
  · exact hB m h1 h2 h3 h
end OMA.R_oeis_a288477_R1_H2_R1_H2_R1
