import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1

/-!
Split H3 interval 2 ≤ d at d = 302.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → ∃ R : ℕ, ∀ n P r k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → orderOf (r : ZMod P) = 2 * d →
    n.factorization r = d * (2 * k + 1) → r ≤ R

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → ∃ R : ℕ, ∀ n P r k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → orderOf (r : ZMod P) = 2 * d →
    n.factorization r = d * (2 * k + 1) → r ≤ R

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1.H3 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R1_H3_R1
