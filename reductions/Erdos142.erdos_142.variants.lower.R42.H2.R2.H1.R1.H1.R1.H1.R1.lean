import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → k % 2 = 0 → ∃ B : ℝ, ∀ (j : ℕ) (S : Finset ℕ),
    S ⊆ Finset.range (2 ^ (j + 2)) →
    B * (2 : ℝ) ^ j < (S.card : ℝ) * ((j : ℝ) + 1) ^ 2 →
    2 * S.card ≤ ((S ×ˢ Finset.range (2 ^ (j + 2))).filter
      (fun p => ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (2 ^ (j + 2)) ∈ S)).card

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → k % 2 = 0 → ∃ B : ℝ, ∀ (j : ℕ) (S : Finset ℕ),
    S ⊆ Finset.range (2 ^ (j + 2)) →
    B * (2 : ℝ) ^ j < (S.card : ℝ) * ((j : ℝ) + 1) ^ 2 →
    2 * S.card ≤ ((S ×ˢ Finset.range (2 ^ (j + 2))).filter
      (fun p => ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (2 ^ (j + 2)) ∈ S)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1_H1_R1
