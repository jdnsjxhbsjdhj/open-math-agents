import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ M : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    ∀ r ∈ (padicValNat 2 n).primeFactors, r ≠ 2 → r ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ M : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 →
    (2 ^ padicValNat 2 n + 1).primeFactors.card ≤ k →
    ∀ r ∈ (padicValNat 2 n).primeFactors, r ≠ 2 → r ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H2_R2_H2_R1
