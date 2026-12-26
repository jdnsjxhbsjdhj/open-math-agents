import OMAReductions.R_Erdos396_erdos_396_R37_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R37_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n →
      k < n % (p ^ (((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card + 1))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n →
      k < n % (p ^ (((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card + 1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R37_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R37_H2_R1_H2_R1
