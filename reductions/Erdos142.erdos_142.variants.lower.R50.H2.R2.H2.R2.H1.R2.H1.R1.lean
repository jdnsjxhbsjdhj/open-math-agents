import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ A p : ℝ, 0 < A ∧ 0 < p ∧
    ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Icc 1 N → S.Nonempty →
      exp (-A * (1 + log ((N : ℝ) / S.card)) ^ p) * (N : ℝ) ^ 2 ≤
        (((S ×ˢ Icc 0 N).filter (fun z => ∀ j < k, z.1 + j * z.2 ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ A p : ℝ, 0 < A ∧ 0 < p ∧
    ∀ N : ℕ, 0 < N → ∀ S : Finset ℕ, S ⊆ Icc 1 N → S.Nonempty →
      exp (-A * (1 + log ((N : ℝ) / S.card)) ^ p) * (N : ℝ) ^ 2 ≤
        (((S ×ˢ Icc 0 N).filter (fun z => ∀ j < k, z.1 + j * z.2 ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2_H1_R1
