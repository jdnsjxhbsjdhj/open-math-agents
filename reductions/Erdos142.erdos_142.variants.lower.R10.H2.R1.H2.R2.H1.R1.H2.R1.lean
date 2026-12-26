import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 → ∃ B : ℝ, 0 < B ∧
    ∀ (N r : ℕ) (c : ℕ → Fin r), 2 ≤ N →
      (∀ j, ({x : ℕ | x ∈ Finset.Icc 1 N ∧ c x = j}).IsAPOfLengthFree k) →
      log (N : ℝ) ^ 3 ≤ B * r

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 → ∃ B : ℝ, 0 < B ∧
    ∀ (N r : ℕ) (c : ℕ → Fin r), 2 ≤ N →
      (∀ j, ({x : ℕ | x ∈ Finset.Icc 1 N ∧ c x = j}).IsAPOfLengthFree k) →
      log (N : ℝ) ^ 3 ≤ B * r

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2_H1_R1_H2_R1
