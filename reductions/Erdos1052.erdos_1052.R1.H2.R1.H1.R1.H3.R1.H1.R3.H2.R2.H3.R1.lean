import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2

/-!
Split H3 at E = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2_H3_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∀ E R : ℕ, E ≤ 300 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
      ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ C

-- The argument is Graham's ternary valuation count, following @Carson1903
-- in the merged Erdos1052.erdos_1052.R6.H2.R2 reduction.

def H2 : Prop :=
  ∀ E R : ℕ, 300 < E → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    n.factorization 3 ≤ E →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ 2 ≤ n.factorization p ∧
      ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ C

-- The argument is Graham's ternary valuation count, following @Carson1903
-- in the merged Erdos1052.erdos_1052.R6.H2.R2 reduction.

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2.H3 := by
  intro h1 h2 E R
  by_cases hle : E ≤ 300
  · exact h1 E R hle
  · exact h2 E R (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R2_H3_R1
