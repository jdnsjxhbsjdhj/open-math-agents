import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ J : ℕ, ∀ j ≥ J, ∀ color : ℕ → Fin ((j + 1) ^ 4),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d < 4 ^ j ∧ color (a + i * d) = color a

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ J : ℕ, ∀ j ≥ J, ∀ color : ℕ → Fin ((j + 1) ^ 4),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d < 4 ^ j ∧ color (a + i * d) = color a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R1_H1_R1
