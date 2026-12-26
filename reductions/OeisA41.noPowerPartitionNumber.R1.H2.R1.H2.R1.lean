import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H2_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 5000 < k → k = 5001 → ¬ ∃ b : ℕ, 1 < b ∧ b ^ 3 = Nat.partitionNumber k
def H2 : Prop := ∀ k : ℕ, 5000 < k → k ≠ 5001 → ¬ ∃ b : ℕ, 1 < b ∧ b ^ 3 = Nat.partitionNumber k
theorem main : H1 → H2 → OMA.R_OeisA41_noPowerPartitionNumber_R1_H2_R1.H2 := by
  intro hA hB k
  intro h1
  by_cases h : k = 5001
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_OeisA41_noPowerPartitionNumber_R1_H2_R1_H2_R1
