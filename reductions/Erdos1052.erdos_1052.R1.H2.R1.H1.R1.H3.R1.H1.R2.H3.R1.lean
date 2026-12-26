import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-!
Split H3 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ B C : ℕ, B ≤ 300 → ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (n.primeFactors.filter (fun u => 3 ∣ 1+u^n.factorization u)).card ≤ B →
    (∑ q ∈ n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q), n.factorization q) ≤ C →
    (n.primeFactors.filter (fun u => ¬3 ∣ 1+u^n.factorization u ∧
      ((1+u^n.factorization u).primeFactors.filter (fun q => q≠2 ∧ q%3=2)) = ∅)).card ≤ J

def H2 : Prop :=
  ∀ B C : ℕ, 300 < B → ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (n.primeFactors.filter (fun u => 3 ∣ 1+u^n.factorization u)).card ≤ B →
    (∑ q ∈ n.primeFactors.filter (fun q => q≠2 ∧ q%3=2 ∧ 2≤n.factorization q), n.factorization q) ≤ C →
    (n.primeFactors.filter (fun u => ¬3 ∣ 1+u^n.factorization u ∧
      ((1+u^n.factorization u).primeFactors.filter (fun q => q≠2 ∧ q%3=2)) = ∅)).card ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2.H3 := by
  intro h1 h2 B C
  by_cases hle : B ≤ 300
  · exact h1 B C hle
  · exact h2 B C (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H3_R1
