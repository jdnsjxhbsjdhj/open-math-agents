import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ, 2 ∈ S →
    (∀ q ∈ S, (1 + q ^ n.factorization q).primeFactors ⊆ S) →
    n.primeFactors ⊆ S

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ, 2 ∈ S →
    (∀ q ∈ S, (1 + q ^ n.factorization q).primeFactors ⊆ S) →
    n.primeFactors ⊆ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1
