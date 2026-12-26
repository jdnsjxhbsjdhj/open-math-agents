import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2

/-!
Split H2 at L0 = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2_H2_R1

open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators

def H1 : Prop :=
  ∀ L0 : ℕ, L0 ≤ 300 → ∃ K0 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 8 ∣ n.factorization 5) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    (((n.primeFactors.erase 2).erase 5).filter (fun p =>
      ((p+1).primeFactors.erase 2).erase 5 = ∅)).card ≤ L0 →
    (((n.primeFactors.erase 2).erase 5).filter (fun p =>
      ((p+1).primeFactors.erase 2).erase 5 ≠ ∅ ∧
      2^((p+1).factorization 2)*5^((p+1).factorization 5) ≠ 2)).card ≤ K0

def H2 : Prop :=
  ∀ L0 : ℕ, 300 < L0 → ∃ K0 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → padicValNat 2 n % 6 ≠ 5 → padicValNat 2 n % 10 ≠ 5 →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 8 ∣ n.factorization 5) →
    (∀ l ∈ ({11497, 18013, 11071} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    (((n.primeFactors.erase 2).erase 5).filter (fun p =>
      ((p+1).primeFactors.erase 2).erase 5 = ∅)).card ≤ L0 →
    (((n.primeFactors.erase 2).erase 5).filter (fun p =>
      ((p+1).primeFactors.erase 2).erase 5 ≠ ∅ ∧
      2^((p+1).factorization 2)*5^((p+1).factorization 5) ≠ 2)).card ≤ K0

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2.H2 := by
  intro h1 h2 L0
  by_cases hle : L0 ≤ 300
  · exact h1 L0 hle
  · exact h2 L0 (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H2_R2_H2_R1
