import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H1_R1

/-!
Split H1 at j = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ S : Finset ℕ, (∀ d ∈ S, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) ∧
      ∃ q ∈ (1 + p ^ d).primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        Odd (n.factorization q) ∧ (1 + q).factorization 2 = j ∧
        ∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e) →
    (∀ a ∈ S, ∀ b ∈ S, a < b → a ∣ b) → S.card ≤ C

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ S : Finset ℕ, (∀ d ∈ S, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) ∧
      ∃ q ∈ (1 + p ^ d).primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        Odd (n.factorization q) ∧ (1 + q).factorization 2 = j ∧
        ∀ e < d, (∃ t : ℕ, Odd t ∧ d = e * t) → ¬ q ∣ 1 + p ^ e) →
    (∀ a ∈ S, ∀ b ∈ S, a < b → a ∣ b) → S.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1
