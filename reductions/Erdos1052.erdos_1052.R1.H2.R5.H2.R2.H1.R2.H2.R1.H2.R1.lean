import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    2 ≤ padicValNat 2 n →
    (∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      q ^ n.factorization q) = d → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    2 ≤ padicValNat 2 n →
    (∏ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      q ^ n.factorization q) = d → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2_H2_R1_H2_R1
