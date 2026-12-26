import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → 4 ≤ k % 7 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (j r : ℕ) (f : ℕ → Fin r),
      (∀ i, {n : ℕ | n < 2 ^ j ∧ f n = i}.IsAPOfLengthFree k) →
      ((j : ℝ) + 1) ^ 4 ≤ B * r

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → 4 ≤ k % 7 → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (j r : ℕ) (f : ℕ → Fin r),
      (∀ i, {n : ℕ | n < 2 ^ j ∧ f n = i}.IsAPOfLengthFree k) →
      ((j : ℝ) + 1) ^ 4 ≤ B * r

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2_H1_R1_H2_R1
