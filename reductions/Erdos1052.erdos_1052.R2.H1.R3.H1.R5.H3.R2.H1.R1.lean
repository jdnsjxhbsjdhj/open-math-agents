import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2

/-!
Split H1 at J = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2_H1_R1

open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5 (cyclo_order double_cyclo_dvd)

def H1 : Prop :=
  ∀ J : ℕ, J ≤ 300 → ∃ a M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → (n.factorization p) ^ a < r) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

def H2 : Prop :=
  ∀ J : ℕ, 300 < J → ∃ a M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E P : Finset ℕ, E.card ≤ J →
    (∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 ∧
      (∃ l ∈ (n.factorization p).primeFactors, M + 2 < l) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → (n.factorization p) ^ a < r) ∧
      (∀ r : ℕ, r ∈ n.primeFactors → r ≠ 2 → r ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod r) = 2 * n.factorization p → r ∈ E)) → P.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2.H1 := by
  intro h1 h2 J
  by_cases hle : J ≤ 300
  · exact h1 J hle
  · exact h2 J (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R2_H1_R1
