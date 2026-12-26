import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 13 →
    n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
      ∃ d ∈ ({13, 19, 31} : Finset ℕ), n.factorization d = 1 ∧
        n.primeFactors.filter (fun p => p ^ n.factorization p < d) = {3, 5, 7}

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Erdos1052.IsUnitaryPerfect n → n.primeFactors.card = 13 →
    n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧ n.factorization 7 = 1 ∧
      ∃ d ∈ ({13, 19, 31} : Finset ℕ), n.factorization d = 1 ∧
        n.primeFactors.filter (fun p => p ^ n.factorization p < d) = {3, 5, 7}

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
