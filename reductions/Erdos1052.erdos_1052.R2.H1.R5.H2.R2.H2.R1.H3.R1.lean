import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    (n.primeFactors.filter (fun q => n.factorization q ≠ 1 ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 →
    (n.primeFactors.filter (fun q => n.factorization q ≠ 1 ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1_H3_R1
