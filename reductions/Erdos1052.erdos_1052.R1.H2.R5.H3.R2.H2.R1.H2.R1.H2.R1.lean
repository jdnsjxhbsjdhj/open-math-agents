import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → Set.Finite {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    5 ∈ n.primeFactors ∧ ¬ 3 ∣ n ∧ 4 ≤ padicValNat 2 n ∧
    p ∈ n.primeFactors ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧
    (3 / 2 : ℚ) < (∏ q ∈ n.primeFactors.filter
      (fun q => q % 3 = 1 ∧ n.factorization q = 1), (1 + 1 / (q : ℚ)))}

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → Set.Finite {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    5 ∈ n.primeFactors ∧ ¬ 3 ∣ n ∧ 4 ≤ padicValNat 2 n ∧
    p ∈ n.primeFactors ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧
    (3 / 2 : ℚ) < (∏ q ∈ n.primeFactors.filter
      (fun q => q % 3 = 1 ∧ n.factorization q = 1), (1 + 1 / (q : ℚ)))}

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R1_H2_R1
