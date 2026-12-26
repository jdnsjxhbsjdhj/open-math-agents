import OMAReductions.R_oeis_a304331_R1_H2_R2_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a304331_R1_H2_R2_H1_R1_H1_R1

open OMA.R_oeis_a304331_R1_H2_R2 hiding H1 H2 main
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ m s : ℕ, m ≤ 300 → 154 ≤ m → m^(12*s) ≤ Nat.fib (m+1) →
    ∀ (P : Finset ℕ) (n : ℕ), P.card = s+1 → n < (∏ p ∈ P,p*p) →
      (∀ p ∈ P, Nat.Prime p ∧ ∃ i ∈ Icc 2 m, ∃ j ∈ Icc 2 m, i < j ∧
        n ≡ Nat.fib i [MOD p*p] ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) →
      Nat.fib m < n → n ≤ Nat.fib (m+1) →
      ∃ k ∈ Icc 2 m, ∀ l ∈ Icc 2 m, l ≠ k →
        Squarefree (Nat.gcd (n - Nat.fib k) (n - Nat.fib l))

def H2 : Prop :=
  ∀ m s : ℕ, 300 < m → 154 ≤ m → m^(12*s) ≤ Nat.fib (m+1) →
    ∀ (P : Finset ℕ) (n : ℕ), P.card = s+1 → n < (∏ p ∈ P,p*p) →
      (∀ p ∈ P, Nat.Prime p ∧ ∃ i ∈ Icc 2 m, ∃ j ∈ Icc 2 m, i < j ∧
        n ≡ Nat.fib i [MOD p*p] ∧ Nat.fib j ≡ Nat.fib i [MOD p*p]) →
      Nat.fib m < n → n ≤ Nat.fib (m+1) →
      ∃ k ∈ Icc 2 m, ∀ l ∈ Icc 2 m, l ≠ k →
        Squarefree (Nat.gcd (n - Nat.fib k) (n - Nat.fib l))

theorem main : H1 → H2 → OMA.R_oeis_a304331_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 m s
  by_cases hle : m ≤ 300
  · exact h1 m s hle
  · exact h2 m s (by omega)

end OMA.R_oeis_a304331_R1_H2_R2_H1_R1_H1_R1
