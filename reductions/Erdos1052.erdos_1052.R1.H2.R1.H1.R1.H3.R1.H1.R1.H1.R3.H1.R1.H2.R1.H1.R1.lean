import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1_H1_R1

open Finset Polynomial
open Classical

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors, p < r ∧
      ((n.factorization r % 2 = 1 ∧ p^2 ∣ r+1) ∨
       (n.factorization r % 4 = 2 ∧ 4 ∣ p-1 ∧ p^2 ∣ r^2+1) ∨
       (n.factorization r % 6 = 3 ∧ 6 ∣ p-1 ∧ p^2 ∣ r^2-r+1)))).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ ∃ r ∈ n.primeFactors, p < r ∧
      ((n.factorization r % 2 = 1 ∧ p^2 ∣ r+1) ∨
       (n.factorization r % 4 = 2 ∧ 4 ∣ p-1 ∧ p^2 ∣ r^2+1) ∨
       (n.factorization r % 6 = 3 ∧ 6 ∣ p-1 ∧ p^2 ∣ r^2-r+1)))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R1_H1_R1
