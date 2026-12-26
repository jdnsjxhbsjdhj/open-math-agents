import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3

/-!
Split H4 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3_H4_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3.H4 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R1_H2_R3_H4_R1
