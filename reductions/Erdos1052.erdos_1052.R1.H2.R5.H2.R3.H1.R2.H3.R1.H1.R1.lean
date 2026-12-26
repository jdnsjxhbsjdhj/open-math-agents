import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → ∃ D : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      ∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
      (r ^ (q - 1) - 1).factorization q ≤ D

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → ∃ D : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      ∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
      (r ^ (q - 1) - 1).factorization q ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1_H1_R1
