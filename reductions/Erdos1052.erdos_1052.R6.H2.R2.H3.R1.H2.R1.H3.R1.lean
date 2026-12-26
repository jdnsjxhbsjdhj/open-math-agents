import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1

/-!
Split H3 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ B D : ℕ, B ≤ 300 → ∃ L : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    q.Prime → 2 < q → q ∣ 1 + 3 ^ n.factorization 3 → n.factorization q ≤ D →
    (n.primeFactors.filter (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)) ∧
      ¬ q ∣ 1 + p ^ n.factorization p)).card ≤ L

def H2 : Prop :=
  ∀ B D : ℕ, 300 < B → ∃ L : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    q.Prime → 2 < q → q ∣ 1 + 3 ^ n.factorization 3 → n.factorization q ≤ D →
    (n.primeFactors.filter (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)) ∧
      ¬ q ∣ 1 + p ^ n.factorization p)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2 B D
  by_cases hle : B ≤ 300
  · exact h1 B D hle
  · exact h2 B D (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H3_R1_H2_R1_H3_R1
