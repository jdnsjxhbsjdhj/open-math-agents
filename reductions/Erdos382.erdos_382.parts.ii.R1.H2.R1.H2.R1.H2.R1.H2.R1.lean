import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1

/-!
Split tail 18 ≤ k at k = 50.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos382

def H1 : Prop :=
  ∀ k : ℕ, 18 ≤ k → k ≤ 50 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

def H2 : Prop :=
  ∀ k : ℕ, 50 < k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 50
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1
