import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1

/-!
Split tail 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1_H2_R1

open Filter Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) →
    (A : Set ℕ).IsAPOfLengthFree k →
    (2 ^ ((Nat.log2 (j + 1)) ^ 100)) ^ 2 *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤ (4 ^ j) ^ 3

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) →
    (A : Set ℕ).IsAPOfLengthFree k →
    (2 ^ ((Nat.log2 (j + 1)) ^ 100)) ^ 2 *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤ (4 ^ j) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H2_R1_H2_R1
