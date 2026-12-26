import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (N : ℝ) ^ 2 * Real.exp (-C * (2 + Real.log (N / (S.card : ℝ))) ^ D) ≤
        ∑ a ∈ S, (((Finset.range (N + 1)).filter
          (fun d => ∀ i ∈ Finset.range k, a + i * d ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (N : ℝ) ^ 2 * Real.exp (-C * (2 + Real.log (N / (S.card : ℝ))) ^ D) ≤
        ∑ a ∈ S, (((Finset.range (N + 1)).filter
          (fun d => ∀ i ∈ Finset.range k, a + i * d ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1_H1_R1
