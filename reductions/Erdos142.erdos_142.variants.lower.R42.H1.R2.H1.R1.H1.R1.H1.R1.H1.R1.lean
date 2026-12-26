import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 → ∃ C : ℝ, ∀ j : ℕ,
    ∀ A : Finset (ZMod (2 * 2 ^ j)),
    C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < A.card →
    ∃ a d : ZMod (2 * 2 ^ j), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 → ∃ C : ℝ, ∀ j : ℕ,
    ∀ A : Finset (ZMod (2 * 2 ^ j)),
    C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2 < A.card →
    ∃ a d : ZMod (2 * 2 ^ j), d ≠ 0 ∧ ∀ i : Fin k, a + i.val • d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
