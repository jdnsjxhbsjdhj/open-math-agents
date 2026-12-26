import OMAReductions.R_oeis_a246779_R1_H2_R1

/-!
Split H1 interval 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a246779_R1_H2_R1_H1_R1

open OMA.S_oeis_a246779

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → prime (k + 1) = prime k + 2 →
    42 < ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) →
    ∃ j : ℕ, 2 ≤ j ∧ j < k ∧ prime (j + 1) = prime j + 2 ∧
      ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) ≤
      (⌊((prime j : ℝ) ^ ((1 : ℝ) + 1 / (j : ℝ)))⌋ - (prime j : ℤ)) + 1

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → prime (k + 1) = prime k + 2 →
    42 < ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) →
    ∃ j : ℕ, 2 ≤ j ∧ j < k ∧ prime (j + 1) = prime j + 2 ∧
      ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) ≤
      (⌊((prime j : ℝ) ^ ((1 : ℝ) + 1 / (j : ℝ)))⌋ - (prime j : ℤ)) + 1

theorem main : H1 → H2 → OMA.R_oeis_a246779_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a246779_R1_H2_R1_H1_R1
