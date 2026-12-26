import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2

/-!
Split H2 at E = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ E : ℕ, E ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      (∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67} : Finset ℕ), q ∣ r - 1) →
      (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1) →
      (∀ q, q.Prime → q ≠ 2 → q ∣ r + 1 → 3^E + 1 < q) →
      ∃ j ≤ B, 2^j * (r-1) + 1 ∉ n.primeFactors

def H2 : Prop :=
  ∀ E : ℕ, 300 < E → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      (∀ q ∈ ({5, 11, 13, 19, 29, 37, 53, 59, 61, 67} : Finset ℕ), q ∣ r - 1) →
      (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ r + 1) →
      (∀ q, q.Prime → q ≠ 2 → q ∣ r + 1 → 3^E + 1 < q) →
      ∃ j ≤ B, 2^j * (r-1) + 1 ∉ n.primeFactors

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 E
  by_cases hle : E ≤ 300
  · exact h1 E hle
  · exact h2 E (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R2_H2_R1
