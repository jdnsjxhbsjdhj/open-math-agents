import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1

/-!
Split H1 interval 7 ≤ k at k = 307.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 307 → ∃ L : ℕ, ∀ N ≥ L,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-Real.log (Real.log (N : ℝ))) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 307 < k → ∃ L : ℕ, ∀ N ≥ L,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (N : ℝ) * Real.exp (-Real.log (Real.log (N : ℝ))) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 307
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H2_R1_H4_R1_H1_R1
