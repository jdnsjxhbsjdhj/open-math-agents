import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∃ B : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
      ∃ P : Finset (ℕ × ℕ),
        (N : ℝ)^2 ≤ exp (B * (1 + log (r : ℝ))^B) * P.card ∧
        ∀ p ∈ P, p.1 ∈ S ∧ ∀ i < k, p.1 + i * p.2 ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∃ B : ℕ, ∀ N r : ℕ, 0 < N → 0 < r →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → N ≤ r * S.card →
      ∃ P : Finset (ℕ × ℕ),
        (N : ℝ)^2 ≤ exp (B * (1 + log (r : ℝ))^B) * P.card ∧
        ∀ p ∈ P, p.1 ∈ S ∧ ∀ i < k, p.1 + i * p.2 ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1_H1_R1
