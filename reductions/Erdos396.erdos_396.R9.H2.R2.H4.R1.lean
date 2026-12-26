import OMAReductions.R_Erdos396_erdos_396_R9_H2_R2

/-!
Split H4 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R9_H2_R2_H4_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, k < n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → 2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, k < n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → 2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R9_H2_R2.H4 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R9_H2_R2_H4_R1
