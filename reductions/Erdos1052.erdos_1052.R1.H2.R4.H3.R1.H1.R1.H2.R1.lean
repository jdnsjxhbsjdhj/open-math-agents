import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → ∃ b : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization p ≤ b

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p ≠ 2 → ∃ b : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization p ≤ b

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H1_R1_H2_R1
