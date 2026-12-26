import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1

/-!
Split H1 at j = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ P ⊆ n.primeFactors, P.card ≤ A ∧
      ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
        Odd (n.factorization q) → (1 + q).factorization 2 = j →
        q ∣ ∏ p ∈ P, (1 + p ^ n.factorization p)

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ P ⊆ n.primeFactors, P.card ≤ A ∧
      ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
        Odd (n.factorization q) → (1 + q).factorization 2 = j →
        q ∣ ∏ p ∈ P, (1 + p ^ n.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1.H1 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H1_R1
