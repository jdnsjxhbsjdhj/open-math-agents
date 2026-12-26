import OMAReductions.R_oeis_a366021_R1_H2_R1

/-!
Split H3 interval 10 < p at p = 310.
-/

namespace OMA.R_oeis_a366021_R1_H2_R1_H3_R1

open OMA.S_oeis_a366021

def H1 : Prop :=
  ∀ p : ℕ, 10 < p → p ≤ 310 → Nat.Prime p → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ((∃ i : ℕ, i < n ∧ a i = p) ∨
      (p ∉ pre n ∧ 1 < Nat.gcd p ((pre n).getLastD 0) ∧
        1 < Nat.gcd p ((pre n).getD ((pre n).length - p) 0) ∧
        ∀ q : ℕ, q < p → Nat.Prime q → q ∉ pre n →
          ¬ (1 < Nat.gcd q ((pre n).getLastD 0) ∧
            1 < Nat.gcd q ((pre n).getD ((pre n).length - q) 0))))

def H2 : Prop :=
  ∀ p : ℕ, 310 < p → Nat.Prime p → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ((∃ i : ℕ, i < n ∧ a i = p) ∨
      (p ∉ pre n ∧ 1 < Nat.gcd p ((pre n).getLastD 0) ∧
        1 < Nat.gcd p ((pre n).getD ((pre n).length - p) 0) ∧
        ∀ q : ℕ, q < p → Nat.Prime q → q ∉ pre n →
          ¬ (1 < Nat.gcd q ((pre n).getLastD 0) ∧
            1 < Nat.gcd q ((pre n).getD ((pre n).length - q) 0))))

theorem main : H1 → H2 → OMA.R_oeis_a366021_R1_H2_R1.H3 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 310
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a366021_R1_H2_R1_H3_R1
