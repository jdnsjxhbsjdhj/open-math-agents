import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1

open Polynomial
open Polynomial

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → 1 < n → ¬ n.Prime → Odd n → p.Prime → 5 ≤ p → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p % 4 = 3 →
    (IsSquare (n : ZMod p) → (-(p : ZMod n)) ^ ((n - 1) / 2) = 1) →
    (¬ IsSquare (n : ZMod p) → (-(p : ZMod n)) ^ ((n - 1) / 2) = -1) →
    p ∣ n ^ 2 - 1

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → 1 < n → ¬ n.Prime → Odd n → p.Prime → 5 ≤ p → Nat.Coprime n p →
    (p + 1) * n.minFac ≤ n →
    (Odd n → (p + 2) * n.minFac ≤ n) →
    (IsPrimePow n → p < n.minFac) →
    p ^ (n - 1) ≡ 1 [MOD n] →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → p ^ (q - 1) ≡ 1 [MOD q ^ 2]) →
    ((X : (ZMod n)[X]) ^ p - 1) ^ n.minFac ∣ (X - 1) ^ n - (X ^ n - 1) →
    p % 4 = 3 →
    (IsSquare (n : ZMod p) → (-(p : ZMod n)) ^ ((n - 1) / 2) = 1) →
    (¬ IsSquare (n : ZMod p) → (-(p : ZMod n)) ^ ((n - 1) / 2) = -1) →
    p ∣ n ^ 2 - 1

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R2.H2 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R2_H2_R1
