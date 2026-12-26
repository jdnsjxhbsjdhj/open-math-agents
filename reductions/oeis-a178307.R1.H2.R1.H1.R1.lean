import OMAReductions.R_oeis_a178307_R1_H2_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_oeis_a178307_R1_H2_R1_H1_R1

open OMA.S_oeis_a178307 OMA.R_oeis_a178307_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 3 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1) →
    (¬ ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)) →
    (∃ k c : ℕ, 3 ≤ k ∧ Odd c ∧ c < 2 ^ (k - 1) ∧ c ^ 2 < 2 ^ (k + 1) ∧
      b = 2 ^ k - c ∧ Odd (Nat.digits 2 (c ^ 2)).sum) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → Odd b → Odd (Nat.digits 2 b).sum → 5 ≤ (Nat.digits 2 b).sum →
    (Nat.digits 2 b).sum % 4 = 3 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ b = 2 ^ k - 1) →
    (¬ ∃ a k : ℕ, 1 ≤ a ∧ 2 * a ≤ k ∧ Even k ∧ b = 2 ^ k - (2 ^ a - 1)) →
    (∃ k c : ℕ, 3 ≤ k ∧ Odd c ∧ c < 2 ^ (k - 1) ∧ c ^ 2 < 2 ^ (k + 1) ∧
      b = 2 ^ k - c ∧ Odd (Nat.digits 2 (c ^ 2)).sum) →
    ∃ m : ℕ, 1 ≤ m ∧ Even (Nat.digits 2 (b ^ m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178307_R1_H2_R1.H1 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_oeis_a178307_R1_H2_R1_H1_R1
