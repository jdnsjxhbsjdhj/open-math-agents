import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

open Polynomial Finset
open Polynomial
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src dvd_of_dvd_two_mul)
open ThreeOutputs
open Finset

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 → ¬ 5 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 7 * u ∧ (u = 1 ∨ 7 ≤ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u) →
    547 ∣ n → (n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card ≤ B → ∀ p ∈ (n.factorization 3).primeFactors, p ≤ L

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 → ¬ 5 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 7 * u ∧ (u = 1 ∨ 7 ≤ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u) →
    547 ∣ n → (n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card ≤ B → ∀ p ∈ (n.factorization 3).primeFactors, p ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
