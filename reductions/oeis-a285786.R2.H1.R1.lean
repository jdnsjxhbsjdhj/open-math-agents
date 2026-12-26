import OMAReductions.R_oeis_a285786_R2

/-!
Split H1 interval 250 < n at n = 550.
-/

namespace OMA.R_oeis_a285786_R2_H1_R1

open OMA.S_oeis_a285786

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 550 → Even n →
    (∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m + 1 ≤ k ∧ k ≤ m + m / 2 + 1 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (k - 1) ^ 2 < p ∧ p ≤ 2 * k ^ 2) →
    (∃ q : ℕ, q.Prime ∧ q ≤ 2 * (n - 1) ^ 2 ∧
      ∀ r : ℕ, r.Prime → q < r → 2 * (n - 1) ^ 2 < r) →
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ∣ Nat.choose (2 * n ^ 2) (n ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → Even n →
    (∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m + 1 ≤ k ∧ k ≤ m + m / 2 + 1 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 2 * (k - 1) ^ 2 < p ∧ p ≤ 2 * k ^ 2) →
    (∃ q : ℕ, q.Prime ∧ q ≤ 2 * (n - 1) ^ 2 ∧
      ∀ r : ℕ, r.Prime → q < r → 2 * (n - 1) ^ 2 < r) →
    ∃ p : ℕ, Nat.Prime p ∧ 2 * (n - 1) ^ 2 < p ∧ p ∣ Nat.choose (2 * n ^ 2) (n ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a285786_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 550
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a285786_R2_H1_R1
