import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1

/-!
Split H1 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ B : ℕ, ∀ t : ℝ, 1 ≤ t →
    ∀ N : ℕ, Real.exp ((B : ℝ) * (1 + t) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (N : ℝ) * Real.exp (-t) < S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ B : ℕ, ∀ t : ℝ, 1 ≤ t →
    ∀ N : ℕ, Real.exp ((B : ℝ) * (1 + t) ^ B) ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (N : ℝ) * Real.exp (-t) < S.card →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2_H1_R1_H1_R1
