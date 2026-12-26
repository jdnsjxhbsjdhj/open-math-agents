import OMAReductions.R_oeis_a084562_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a084562_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, Even n → 20000 < n → n = 20002 → 3 ≤ OMA.S_oeis_a084562.numPartitions n
def H2 : Prop := ∀ n : ℕ, Even n → 20000 < n → n ≠ 20002 → 3 ≤ OMA.S_oeis_a084562.numPartitions n
theorem main : H1 → H2 → OMA.R_oeis_a084562_R1.H3 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 20002
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a084562_R1_H3_R1
