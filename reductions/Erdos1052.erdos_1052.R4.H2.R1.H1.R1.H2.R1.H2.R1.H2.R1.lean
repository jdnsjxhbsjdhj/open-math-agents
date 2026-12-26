import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r.Prime → r ≠ 2 → ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization r ≤ B

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r.Prime → r ≠ 2 → ∃ B : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.factorization r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
