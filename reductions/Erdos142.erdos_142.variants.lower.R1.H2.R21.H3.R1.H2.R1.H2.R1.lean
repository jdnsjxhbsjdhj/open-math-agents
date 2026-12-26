import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ᶠ t : ℕ in atTop, ∀ f : ℕ → ℤ,
    ((Finset.Icc 1 (2 ^ t)).image f).card ≤ t ^ 7 →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 (2 ^ t) ∧ f (a + i * d) = f a

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ᶠ t : ℕ in atTop, ∀ f : ℕ → ℤ,
    ((Finset.Icc 1 (2 ^ t)).image f).card ≤ t ^ 7 →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 (2 ^ t) ∧ f (a + i * d) = f a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1_H2_R1
