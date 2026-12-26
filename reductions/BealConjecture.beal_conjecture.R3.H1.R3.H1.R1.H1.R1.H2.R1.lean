import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1

/-!
Split H2 at s = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → ∀ k Y₂ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    (k % 3 = 1 ∨ k % 3 = 2) →
    -397 * (s : ℤ) ^ 2 < 3483 * k → (k < 0 → 5 ≤ s) →
    (5 ∣ s → k % 5 = 1 ∨ k % 5 = 4) →
    Odd Y₂ → ((3 : ℤ) ∣ Y₂ ↔ k % 3 = 2) →
    (5 ∣ s ↔ (5 : ℤ) ∣ Y₂) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₂) →
    Y₂ ^ 2 ≠ 89 * (s : ℤ) ^ 10 + 800 * k * (s : ℤ) ^ 8 +
      27840 * ((s : ℤ) ^ 2 + 9 * k) ^ 2 * (s : ℤ) ^ 6 +
      4147200 * ((s : ℤ) ^ 2 + 9 * k) ^ 3 * (s : ℤ) ^ 4 +
      279936000 * ((s : ℤ) ^ 2 + 9 * k) ^ 4 * (s : ℤ) ^ 2 +
      6046617600 * ((s : ℤ) ^ 2 + 9 * k) ^ 5

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → ∀ k Y₂ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    (k % 3 = 1 ∨ k % 3 = 2) →
    -397 * (s : ℤ) ^ 2 < 3483 * k → (k < 0 → 5 ≤ s) →
    (5 ∣ s → k % 5 = 1 ∨ k % 5 = 4) →
    Odd Y₂ → ((3 : ℤ) ∣ Y₂ ↔ k % 3 = 2) →
    (5 ∣ s ↔ (5 : ℤ) ∣ Y₂) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₂) →
    Y₂ ^ 2 ≠ 89 * (s : ℤ) ^ 10 + 800 * k * (s : ℤ) ^ 8 +
      27840 * ((s : ℤ) ^ 2 + 9 * k) ^ 2 * (s : ℤ) ^ 6 +
      4147200 * ((s : ℤ) ^ 2 + 9 * k) ^ 3 * (s : ℤ) ^ 4 +
      279936000 * ((s : ℤ) ^ 2 + 9 * k) ^ 4 * (s : ℤ) ^ 2 +
      6046617600 * ((s : ℤ) ^ 2 + 9 * k) ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H2_R1
