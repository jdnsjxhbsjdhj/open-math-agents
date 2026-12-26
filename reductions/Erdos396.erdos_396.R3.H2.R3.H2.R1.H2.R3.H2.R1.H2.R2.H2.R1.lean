import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime → (∃ i ≤ k, p ∣ n - i) →
    (Nat.descFactorial n (k + 1)).factorization p ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime → (∃ i ≤ k, p ∣ n - i) →
    (Nat.descFactorial n (k + 1)).factorization p ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R2_H2_R1
