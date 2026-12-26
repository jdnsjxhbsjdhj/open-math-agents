import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1

/-!
Split H2 at j = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q : ℕ, Nat.Prime q → q ≠ 2 → ∃ r : ℕ,
      n.factorization q ≤ B +
        ∑ p ∈ n.primeFactors.filter (fun p =>
          padicValNat 2 (1 + p ^ n.factorization p) ≠ j ∨ p = r),
          (1 + p ^ n.factorization p).factorization q

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q : ℕ, Nat.Prime q → q ≠ 2 → ∃ r : ℕ,
      n.factorization q ≤ B +
        ∑ p ∈ n.primeFactors.filter (fun p =>
          padicValNat 2 (1 + p ^ n.factorization p) ≠ j ∨ p = r),
          (1 + p ^ n.factorization p).factorization q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1_H2_R1
