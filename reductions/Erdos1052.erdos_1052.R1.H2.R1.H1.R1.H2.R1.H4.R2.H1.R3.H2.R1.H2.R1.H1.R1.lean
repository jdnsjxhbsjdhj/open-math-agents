import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1

/-!
Split H1 at E = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open Finset
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius
open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.zeta
open Finset ArithmeticFunction
open Finset ArithmeticFunction
open Finset ArithmeticFunction
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open Finset ArithmeticFunction UniqueFactorizationMonoid
open Finset ArithmeticFunction
open Finset CyclotomicBudget

def H1 : Prop :=
  ∀ E k : ℕ, E ≤ 300 → ∃ B : ℕ, ∀ n p : ℕ, 0 < k → k ≤ 2*E → (
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)) →
    p.Prime → p≠2 → p≠3 → padicValNat 2 n/8=p^k → p ≤ B

def H2 : Prop :=
  ∀ E k : ℕ, 300 < E → ∃ B : ℕ, ∀ n p : ℕ, 0 < k → k ≤ 2*E → (
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧
  padicValNat 2 n%16=8 ∧ Even (n.factorization 257) ∧ n.factorization 257 ≤ E ∧
  524288∣n.factorization 257 ∧ padicValNat 2 (n.factorization 257)∉({20,21,24,28,36}:Finset ℕ)) →
    p.Prime → p≠2 → p≠3 → padicValNat 2 n/8=p^k → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 E k
  by_cases hle : E ≤ 300
  · exact h1 E k hle
  · exact h2 E k (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H2_R1_H1_R1
