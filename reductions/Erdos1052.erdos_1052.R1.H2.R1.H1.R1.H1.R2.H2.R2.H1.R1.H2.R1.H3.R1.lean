import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1

/-!
Split H3 at E = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1_H3_R1

open scoped Classical

def H1 : Prop :=
  ∀ E : ℕ, E ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ (k : ℕ) (x : ℕ → ℕ),
      (∀ i ≤ k, x i ∈ n.primeFactors ∧ 3^E+1<x i ∧ x i%3=1 ∧ x i%5=3) →
      (∀ i < k, ∃ j : ℕ, 3≤j ∧ j%4=3 ∧ x i+1=2^j*x (i+1)) → k ≤ B

def H2 : Prop :=
  ∀ E : ℕ, 300 < E → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ (k : ℕ) (x : ℕ → ℕ),
      (∀ i ≤ k, x i ∈ n.primeFactors ∧ 3^E+1<x i ∧ x i%3=1 ∧ x i%5=3) →
      (∀ i < k, ∃ j : ℕ, 3≤j ∧ j%4=3 ∧ x i+1=2^j*x (i+1)) → k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1.H3 := by
  intro h1 h2 E
  by_cases hle : E ≤ 300
  · exact h1 E hle
  · exact h2 E (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1_H3_R1
