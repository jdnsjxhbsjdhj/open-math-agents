import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    q ∈ n.primeFactors →
    (∃ p ∈ n.primeFactors, 9 ∣ 1 + p ∧ Odd (n.factorization p) ∧
      p ∣ 1 + q ^ n.factorization q) → n.factorization q ≤ E

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    q ∈ n.primeFactors →
    (∃ p ∈ n.primeFactors, 9 ∣ 1 + p ∧ Odd (n.factorization p) ∧
      p ∣ 1 + q ^ n.factorization q) → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1
