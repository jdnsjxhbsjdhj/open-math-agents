import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1

/-!
Split H3 at E = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1_H3_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_pow_mul_pow_of_odd_primes_eq)

def H1 : Prop :=
  ∀ E : ℕ, E ≤ 300 → ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧
      ∃y∈n.primeFactors, y%3=1 ∧ p∣y+1 ∧ ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1)).card≤M

def H2 : Prop :=
  ∀ E : ℕ, 300 < E → ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => 3^E+1<p ∧ p%3=1 ∧ (∃j : ℕ,p+1=2^j) ∧
      ∃y∈n.primeFactors, y%3=1 ∧ p∣y+1 ∧ ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1)).card≤M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1.H3 := by
  intro h1 h2 E
  by_cases hle : E ≤ 300
  · exact h1 E hle
  · exact h2 E (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1_H3_R1
