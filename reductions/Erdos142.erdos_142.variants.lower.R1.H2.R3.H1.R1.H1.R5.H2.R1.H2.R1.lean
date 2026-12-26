import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧
    ∀ t : ℕ, 1 ≤ t → (Erdos142.r k (3 ^ (2 ^ t)) : ℝ) ≤
      C₀ * (3 : ℝ) ^ (2 ^ t : ℕ) * Real.exp (-c₀ * ((2 ^ t : ℕ) : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧
    ∀ t : ℕ, 1 ≤ t → (Erdos142.r k (3 ^ (2 ^ t)) : ℝ) ≤
      C₀ * (3 : ℝ) ^ (2 ^ t : ℕ) * Real.exp (-c₀ * ((2 ^ t : ℕ) : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R5_H2_R1_H2_R1
