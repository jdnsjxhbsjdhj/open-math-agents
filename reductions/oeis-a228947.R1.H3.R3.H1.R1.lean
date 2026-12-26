import OMAReductions.R_oeis_a228947_R1_H3_R3

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a228947_R1_H3_R3_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → 4 ≤ m.primeFactors.card →
    (¬ ∃ l : ℕ, l.Prime ∧ Odd l ∧ ∀ q ∈ m.primeFactors,
      ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a) →
    (∀ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, q ≠ p ∧
      ((p ∣ q-1 ∧ p ∣ 2*m.factorization q+1) ∨
       (¬ p ∣ q-1 ∧ 1 < Nat.gcd (p-1) (2*m.factorization q+1)))) →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → 4 ≤ m.primeFactors.card →
    (¬ ∃ l : ℕ, l.Prime ∧ Odd l ∧ ∀ q ∈ m.primeFactors,
      ∃ a : ℕ, 0 < a ∧ 2*m.factorization q+1 = l^a) →
    (∀ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors, q ≠ p ∧
      ((p ∣ q-1 ∧ p ∣ 2*m.factorization q+1) ∨
       (¬ p ∣ q-1 ∧ 1 < Nat.gcd (p-1) (2*m.factorization q+1)))) →
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R3.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a228947_R1_H3_R3_H1_R1
