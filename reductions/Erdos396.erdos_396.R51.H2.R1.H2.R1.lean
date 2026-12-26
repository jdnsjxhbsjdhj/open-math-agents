import OMAReductions.R_Erdos396_erdos_396_R51_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R51_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 0 < j ∧ p < 2 * (n / p ^ j % p)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    ∀ i : ℕ, i ≤ k → ∀ p : ℕ, p.Prime → k + 1 < p → p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 0 < j ∧ p < 2 * (n / p ^ j % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R51_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R51_H2_R1_H2_R1
