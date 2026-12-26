import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → k % 5 ≤ 1 → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4 * 4 ^ j) → 4 ^ j ≤ j ^ 3 * A.card →
      A.card < ((A ×ˢ Finset.range (4 * 4 ^ j)).filter (fun p =>
        ∀ i < k, (p.1 + i * p.2) % (4 * 4 ^ j) ∈ A)).card

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → k % 5 ≤ 1 → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (4 * 4 ^ j) → 4 ^ j ≤ j ^ 3 * A.card →
      A.card < ((A ×ˢ Finset.range (4 * 4 ^ j)).filter (fun p =>
        ∀ i < k, (p.1 + i * p.2) % (4 * 4 ^ j) ∈ A)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H1_R1_H1_R1
