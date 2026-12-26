import OMAReductions.R_oeis_a243956_R1_H2_R1_H2_R1

/-!
Split tail 701 < n at n = 1001.
-/

namespace OMA.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 701 < n → n ≤ 1001 → 1863 < n →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1001 < n → 1863 < n →
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧ (6 * j - 1).Prime ∧ (6 * j + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a243956_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1001
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a243956_R1_H2_R1_H2_R1_H2_R1
