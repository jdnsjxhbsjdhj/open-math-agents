import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 → p % 4 = 1 →
    ∀ k : ℕ, p ^ k ∣ n →
    p ^ k ∣ ∏ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)),
      (1 + q ^ n.factorization q) → p ^ k ≤ b

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → ∃ b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    p ∈ n.primeFactors → p ≠ 2 → n.factorization p ≠ 1 → p % 4 = 1 →
    ∀ k : ℕ, p ^ k ∣ n →
    p ^ k ∣ ∏ q ∈ n.primeFactors.filter (fun q => Even (n.factorization q)),
      (1 + q ^ n.factorization q) → p ^ k ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H1_R1_H2_R1
