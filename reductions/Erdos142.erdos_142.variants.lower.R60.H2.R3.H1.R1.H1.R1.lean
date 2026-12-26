import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k → ∀ t : ℝ, 1 ≤ t →
        ∑ n ∈ A.filter (fun n : ℕ => t ≤ log (n : ℝ)), (n : ℝ)⁻¹ ≤ B / t ^ d

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k → ∀ t : ℝ, 1 ≤ t →
        ∑ n ∈ A.filter (fun n : ℕ => t ≤ log (n : ℝ)), (n : ℝ)⁻¹ ≤ B / t ^ d

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R1_H1_R1
