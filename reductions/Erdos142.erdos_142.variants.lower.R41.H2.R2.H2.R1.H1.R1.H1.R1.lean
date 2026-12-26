import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1

/-!
Split H1 interval 11 ≤ k at k = 311.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1_H1_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → k ≤ 311 → ∀ᶠ N : ℕ in atTop,
    ∀ r : ℕ, (r : ℝ) ≤ 4 * (log (N : ℝ)) ^ 3 →
      ∀ c : ℕ → Fin r, ∃ i : Fin r,
        ¬ (↑((Finset.Icc 1 N).filter (fun n => c n = i)) : Set ℕ).IsAPOfLengthFree k

def H2 : Prop :=
  ∀ k : ℕ, 311 < k → ∀ᶠ N : ℕ in atTop,
    ∀ r : ℕ, (r : ℝ) ≤ 4 * (log (N : ℝ)) ^ 3 →
      ∀ c : ℕ → Fin r, ∃ i : Fin r,
        ¬ (↑((Finset.Icc 1 N).filter (fun n => c n = i)) : Set ℕ).IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 311
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1_H1_R1
