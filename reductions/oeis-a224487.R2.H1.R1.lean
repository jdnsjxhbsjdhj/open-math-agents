import OMAReductions.R_oeis_a224487_R2

/-!
Split H1 interval 1 < n at n = 301.
-/

namespace OMA.R_oeis_a224487_R2_H1_R1

open OMA.S_oeis_a224487

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → Even n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Even n →
    (∃ b : ℕ, Nat.fib n < b ∧ b < Nat.fib (n + 4) ∧ (S n b).Prime) ∧
      {b : ℕ | Nat.fib n < b ∧ (S n b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a224487_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a224487_R2_H1_R1
