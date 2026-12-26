import OMAReductions.R_Erdos396_erdos_396_R42_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R42_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k →
      ∃ a : ℕ, k + 1 < p ^ a ∧
        n % p ^ (a + ((k + 1).factorial).factorization p) =
          (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) ∧
    ∀ p e : ℕ, p.Prime → k < p → 0 < e → p ^ e ≤ n → n % p ^ e ≤ k →
      ∃ b : ℕ, e ≤ ((Ico 1 b).filter fun j : ℕ =>
        p ^ j ≤ 2 * ((n / p ^ e) % p ^ j)).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k →
      ∃ a : ℕ, k + 1 < p ^ a ∧
        n % p ^ (a + ((k + 1).factorial).factorization p) =
          (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) ∧
    ∀ p e : ℕ, p.Prime → k < p → 0 < e → p ^ e ≤ n → n % p ^ e ≤ k →
      ∃ b : ℕ, e ≤ ((Ico 1 b).filter fun j : ℕ =>
        p ^ j ≤ 2 * ((n / p ^ e) % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R42_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R42_H2_R1_H2_R1
