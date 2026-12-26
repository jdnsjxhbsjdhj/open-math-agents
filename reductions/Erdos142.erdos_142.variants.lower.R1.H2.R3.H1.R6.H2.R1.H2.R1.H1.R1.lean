import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1

/-!
Split H1 interval 3 ≤ j at j = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1_H1_R1

open Finset Real Filter

def H1 : Prop :=
  ∀ j : ℕ, 3 ≤ j → j ≤ 303 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      (((B ×ˢ Icc 1 (2 ^ n)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ B).card : ℝ) ≤
          (2 : ℝ) ^ (2 * n) * exp (-(n : ℝ) ^ c)

def H2 : Prop :=
  ∀ j : ℕ, 303 < j → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      (((B ×ˢ Icc 1 (2 ^ n)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ B).card : ℝ) ≤
          (2 : ℝ) ^ (2 * n) * exp (-(n : ℝ) ^ c)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1.H1 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 303
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1_H1_R1
