import OMAReductions.R_oeis_a276464_R1_H1_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a276464_R1_H1_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 500000 ≤ k → k = 500000 → Nat.fib (2 * k) &&& (2 * Nat.fib (2 * k)) ≠ 0
def H2 : Prop := ∀ k : ℕ, 500000 ≤ k → k ≠ 500000 → Nat.fib (2 * k) &&& (2 * Nat.fib (2 * k)) ≠ 0
theorem main : H1 → H2 → OMA.R_oeis_a276464_R1_H1_R1.H2 := by
  intro hA hB k
  intro h1
  by_cases h : k = 500000
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_oeis_a276464_R1_H1_R1_H2_R1
