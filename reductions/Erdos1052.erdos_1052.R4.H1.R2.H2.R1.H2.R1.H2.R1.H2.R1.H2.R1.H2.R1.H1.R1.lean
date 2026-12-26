import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Erdos1052.IsUnitaryPerfect n → 8 ≤ n.primeFactors.card →
    n.primeFactors.card ≤ 9 → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
