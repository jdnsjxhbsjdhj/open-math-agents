import OMAReductions.R_mo_516513_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_mo_516513_R3_H1_R1

open Finset Nat ArithmeticFunction
open OddAbundantHalf ArithmeticFunction Finset OMA.S_mo_516513

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    (∃ d ∈ n.properDivisors, sigma 1 d = 2 * d) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    (∃ d ∈ n.properDivisors, sigma 1 d = 2 * d) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → OMA.R_mo_516513_R3.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_516513_R3_H1_R1
