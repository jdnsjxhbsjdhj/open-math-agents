import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    q.Prime → q ≠ 2 → q ∣ n → 2 ≤ n.factorization q →
    ∀ t u : ℕ, ¬ q ∣ u → n.factorization q = q ^ t * u → u ≤ U

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    q.Prime → q ≠ 2 → q ∣ n → 2 ≤ n.factorization q →
    ∀ t u : ℕ, ¬ q ∣ u → n.factorization q = q ^ t * u → u ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1_H2_R1
