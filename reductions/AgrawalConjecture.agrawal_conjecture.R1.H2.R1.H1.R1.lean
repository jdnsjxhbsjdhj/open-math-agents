import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 1 < n → ¬ n.Prime → Odd n → 3 ≤ k →
    2 ^ k ∣ n ^ 2 - 1 →
    (2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1) →
    ((X : Polynomial (ZMod n)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    2 ^ (k + 1) ∣ n ^ 2 - 1

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 1 < n → ¬ n.Prime → Odd n → 3 ≤ k →
    2 ^ k ∣ n ^ 2 - 1 →
    (2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1) →
    ((X : Polynomial (ZMod n)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      ((X : Polynomial (ZMod q)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
        ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →
    2 ^ (k + 1) ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1
