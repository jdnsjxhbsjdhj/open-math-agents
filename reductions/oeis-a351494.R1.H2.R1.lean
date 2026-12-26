import OMAReductions.R_oeis_a351494_R1

namespace OMA.R_oeis_a351494_R1_H2_R1

/-- Initial range `1 ≤ n ≤ 30`, certified via explicit rational roots when `n + 1` is square and simultaneous prime witnesses otherwise. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 30 →
    (∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) →
    (∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧
      ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) →
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime

/-- Remaining open range `30 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n →
    (∀ x : ℚ, (n : ℚ) * x ^ 2 + 2 * x - 1 ≠ 0) →
    (∀ d : ℕ, d.Prime → ∃ k : ℕ, 0 < k ∧
      ¬ d ∣ n * k + 1 ∧ ¬ d ∣ n * k ^ 2 + 2 * k - 1) →
    ∃ k : ℕ, 0 < k ∧ (n * k + 1).Prime ∧ (n * k ^ 2 + 2 * k - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a351494_R1.H2 := by
  intro h1 h2 n hn1 hroot hadm
  by_cases hle : n ≤ 30
  · exact h1 n hn1 hle hroot hadm
  · exact h2 n (by omega) hroot hadm

end OMA.R_oeis_a351494_R1_H2_R1
