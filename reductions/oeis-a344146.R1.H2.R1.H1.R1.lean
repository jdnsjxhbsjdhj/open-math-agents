import OMAReductions.R_oeis_a344146_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a344146_R1_H2_R1_H1_R1

open Polynomial OMA.R_oeis_a344146_R1.InfFam
open Polynomial OMA.R_oeis_a344146_R1.InfFam

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (5000 < n ∧
  (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) ∧
  (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) ∧
  (¬ ∃ k : ℕ, n = 4 * 5 ^ k) ∧
  (¬ ∃ k : ℕ, n = 5 * 31 ^ k) ∧
  (¬ ∃ k : ℕ, n = 7 * 127 ^ k) ∧
  (¬ ∃ k : ℕ, n = 13 * 8191 ^ k) ∧
  (¬ ∃ k : ℕ, n = 17 * 131071 ^ k) ∧
  (¬ ∃ k : ℕ, n = 19 * 524287 ^ k)) →
    (¬ ∃ d t e m : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (5000 < n ∧
  (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) ∧
  (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) ∧
  (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) ∧
  (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) ∧
  (¬ ∃ k : ℕ, n = 4 * 5 ^ k) ∧
  (¬ ∃ k : ℕ, n = 5 * 31 ^ k) ∧
  (¬ ∃ k : ℕ, n = 7 * 127 ^ k) ∧
  (¬ ∃ k : ℕ, n = 13 * 8191 ^ k) ∧
  (¬ ∃ k : ℕ, n = 17 * 131071 ^ k) ∧
  (¬ ∃ k : ℕ, n = 19 * 524287 ^ k)) →
    (¬ ∃ d t e m : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d * t ∧ 2 ^ d = 1 + e * m ∧
  orderOf (2 : ZMod e) = d ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
    Irreducible (X ^ n + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X])

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a344146_R1_H2_R1_H1_R1
