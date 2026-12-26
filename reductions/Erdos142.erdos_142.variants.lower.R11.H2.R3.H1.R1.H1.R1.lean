import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ A : ℝ, 0 ≤ A ∧ ∀ S : Finset ℕ,
    (S : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
    ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) /
      (2 : ℝ) ^ j ≤ A * (((j : ℝ) + 1) ^ 2)⁻¹

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ A : ℝ, 0 ≤ A ∧ ∀ S : Finset ℕ,
    (S : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
    ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) /
      (2 : ℝ) ^ j ≤ A * (((j : ℝ) + 1) ^ 2)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1_H1_R1
