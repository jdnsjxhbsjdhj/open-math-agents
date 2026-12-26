import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1

/-!
Split H2 at u = 300.
-/

namespace OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1

open OeisA56777 ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ u : ℕ, u ≤ 300 → Odd u → 1 < u →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    2 ≤ u.primeFactorsList.length →
    2 ≤ (u + 6).primeFactorsList.length →
    (¬ Squarefree u ∨ ¬ Squarefree (u + 6)) →
    1 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (u.primeFactors.filter fun p => Odd (u.factorization p)).card ≤ 2 →
    1 ≤ ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card →
    (u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2) →
    False

def H2 : Prop :=
  ∀ u : ℕ, 300 < u → Odd u → 1 < u →
    (u + 6).totient = u.totient + 12 →
    σ 1 (u + 6) = σ 1 u + 4 →
    2 ≤ u.primeFactorsList.length →
    2 ≤ (u + 6).primeFactorsList.length →
    (¬ Squarefree u ∨ ¬ Squarefree (u + 6)) →
    1 ≤ (u.primeFactors.filter fun p => Odd (u.factorization p)).card →
    (u.primeFactors.filter fun p => Odd (u.factorization p)).card ≤ 2 →
    1 ≤ ((u + 6).primeFactors.filter fun p => Odd ((u + 6).factorization p)).card →
    (u.primeFactors.card ≤ 2 ∨ (u + 6).primeFactors.card ≤ 2) →
    False

theorem main : H1 → H2 → OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1.H2 := by
  intro h1 h2 u
  by_cases hle : u ≤ 300
  · exact h1 u hle
  · exact h2 u (by omega)

end OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H2_R1
