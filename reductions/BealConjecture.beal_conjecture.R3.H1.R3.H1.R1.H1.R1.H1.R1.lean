import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1

/-!
Split H1 at s = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → ∀ k Y₁ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    -10 * (s : ℤ) ^ 2 < 1161 * k → (k < 0 → 11 ≤ s) →
    (5 ∣ s → k % 5 = 2 ∨ k % 5 = 3) →
    Odd Y₁ → ¬ (3 : ℤ) ∣ Y₁ → (5 ∣ s ↔ (5 : ℤ) ∣ Y₁) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₁) →
    ((2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ 3 * Y₁ + 3 * (s : ℤ) ^ 5) →
    (¬ (2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ 3 * Y₁ + (3 * (s : ℤ) ^ 5 + 16)) →
    Y₁ ^ 2 ≠ (s : ℤ) ^ 10 + 2400 * k * (s : ℤ) ^ 8 + 2255040 * k ^ 2 * (s : ℤ) ^ 6 +
      1007769600 * k ^ 3 * (s : ℤ) ^ 4 + 204073344000 * k ^ 4 * (s : ℤ) ^ 2 +
      13223952691200 * k ^ 5

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → ∀ k Y₁ : ℤ,
    0 < s → Odd s → ¬ 3 ∣ s → k ≠ 0 → IsCoprime k (s : ℤ) →
    -10 * (s : ℤ) ^ 2 < 1161 * k → (k < 0 → 11 ≤ s) →
    (5 ∣ s → k % 5 = 2 ∨ k % 5 = 3) →
    Odd Y₁ → ¬ (3 : ℤ) ∣ Y₁ → (5 ∣ s ↔ (5 : ℤ) ∣ Y₁) → (5 ∣ s → ¬ (25 : ℤ) ∣ Y₁) →
    ((2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - 3 * (s : ℤ) ^ 5 ∨ (32 : ℤ) ∣ 3 * Y₁ + 3 * (s : ℤ) ^ 5) →
    (¬ (2 : ℤ) ∣ k → (32 : ℤ) ∣ 3 * Y₁ - (3 * (s : ℤ) ^ 5 + 16) ∨
      (32 : ℤ) ∣ 3 * Y₁ + (3 * (s : ℤ) ^ 5 + 16)) →
    Y₁ ^ 2 ≠ (s : ℤ) ^ 10 + 2400 * k * (s : ℤ) ^ 8 + 2255040 * k ^ 2 * (s : ℤ) ^ 6 +
      1007769600 * k ^ 3 * (s : ℤ) ^ 4 + 204073344000 * k ^ 4 * (s : ℤ) ^ 2 +
      13223952691200 * k ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H1_R1_H1_R1_H1_R1
