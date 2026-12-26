import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → k % 5 ≤ 1 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j : ℕ in atTop, ∀ T : Finset (Fin (4 * 2 ^ j)),
      η * (4 * (2 : ℝ) ^ j) < (j : ℝ) * T.card →
      ∃ P : Finset (Fin (4 * 2 ^ j) × Fin (4 * 2 ^ j)),
        4 * 2 ^ j < P.card ∧ ∀ p ∈ P, ∀ i : Fin k,
          (p.1 + i.val • p.2) ∈ T

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → k % 5 ≤ 1 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j : ℕ in atTop, ∀ T : Finset (Fin (4 * 2 ^ j)),
      η * (4 * (2 : ℝ) ^ j) < (j : ℝ) * T.card →
      ∃ P : Finset (Fin (4 * 2 ^ j) × Fin (4 * 2 ^ j)),
        4 * 2 ^ j < P.card ∧ ∀ p ∈ P, ∀ i : Fin k,
          (p.1 + i.val • p.2) ∈ T

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1_H1_R1
