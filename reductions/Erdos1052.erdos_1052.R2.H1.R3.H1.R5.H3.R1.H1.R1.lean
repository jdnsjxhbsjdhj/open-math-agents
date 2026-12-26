import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1

/-!
Split H1 at s = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H1_R1

open Finset Polynomial
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5 (root_of_factor double_cyclo_dvd cyclo_order indexedSupport)

def H1 : Prop :=
  ∀ s : ℕ, s ≤ 300 → ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ e : ℕ, (∃ q ∈ e.primeFactors, M + 2 < q) →
    ∀ T W : Finset ℕ, T.card ≤ s →
    (∀ p ∈ W, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = e ∧
      (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆ T) →
    W.card ≤ B

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ e : ℕ, (∃ q ∈ e.primeFactors, M + 2 < q) →
    ∀ T W : Finset ℕ, T.card ≤ s →
    (∀ p ∈ W, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = e ∧
      (eval (p : ℤ) (cyclotomic (2*e) ℤ)).natAbs.primeFactors ⊆ T) →
    W.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1.H1 := by
  intro h1 h2 s
  by_cases hle : s ≤ 300
  · exact h1 s hle
  · exact h2 s (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H1_R1
