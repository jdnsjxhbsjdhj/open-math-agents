import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    Squarefree ((q^p-1)/(q-1)) →
    ∃ r : ℕ, r.Prime ∧ r ∣ (q^p-1)/(q-1) ∧ orderOf (p : ZMod r) ≠ q

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → p < q → q % p ≠ 1 → ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    Squarefree ((q^p-1)/(q-1)) →
    ∃ r : ℕ, r.Prime ∧ r ∣ (q^p-1)/(q-1) ∧ orderOf (p : ZMod r) ≠ q

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R2_H1_R1
