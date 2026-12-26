import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1

/-!
Split H2 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ B : ℕ, ∀ N m : ℕ,
    (B : ℝ) * (1 + log (m + 1 : ℝ)) ^ B ≤ log N →
    ∀ color : ℕ → Fin m, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ B : ℕ, ∀ N m : ℕ,
    (B : ℝ) * (1 + log (m + 1 : ℝ)) ^ B ≤ log N →
    ∀ color : ℕ → Fin m, ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ color (a + i * d) = color a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1_H2_R1
