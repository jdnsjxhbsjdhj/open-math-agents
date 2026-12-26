import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 → ∃ C : ℝ, ∀ n : ℕ, ∀ S : Finset ℕ,
    S ⊆ Finset.Ico (2^n) (2^(n+1)) → (S : Set ℕ).IsAPOfLengthFree k →
    (S.card : ℝ) ≤ C * 2^n / ((n : ℝ) + 1)^2

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 → ∃ C : ℝ, ∀ n : ℕ, ∀ S : Finset ℕ,
    S ⊆ Finset.Ico (2^n) (2^(n+1)) → (S : Set ℕ).IsAPOfLengthFree k →
    (S.card : ℝ) ≤ C * 2^n / ((n : ℝ) + 1)^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R2_H1_R1_H1_R1
