import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 300 → 1 ≤ k → Odd m → 1 < m → 3 ≤ m.primeFactors.card →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

def H2 : Prop :=
  ∀ k m : ℕ, 300 < k → 1 ≤ k → Odd m → 1 < m → 3 ≤ m.primeFactors.card →
    m.primeFactors.card ≤ (∑ p ∈ m.primeFactors, padicValNat 2 (m.factorization p+2)) →
    (¬ ∃ p b : ℕ, p.Prime ∧ Odd p ∧ p.Coprime b ∧ 2^k*m = p*b) →
    OeisA245212.a (2^k*m) ≠ (σ 1 (2^k*m) : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 k m
  by_cases hle : k ≤ 300
  · exact h1 k m hle
  · exact h2 k m (by omega)

end OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R2_H2_R1
