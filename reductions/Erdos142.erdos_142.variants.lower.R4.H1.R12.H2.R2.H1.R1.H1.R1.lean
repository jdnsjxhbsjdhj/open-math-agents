import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) ≤
          ({p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ B : Set ℕ, B ⊆ Set.Icc 1 N → δ * N ≤ (B.ncard : ℝ) →
        (N : ℝ) ^ 2 / exp (C * (1 + log (1 / δ)) ^ D) ≤
          ({p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1_H1_R1
