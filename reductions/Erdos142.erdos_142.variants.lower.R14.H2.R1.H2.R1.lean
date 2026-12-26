import OMAReductions.R_Erdos142_erdos_142_variants_lower_R14_H2_R1

/-!
Split H2 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R14_H2_R1_H2_R1
