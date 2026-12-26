import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ E : ℕ, ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n →
    r.Prime → r ∣ n → (r - 1).factorization p ≤ E

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → ∃ E : ℕ, ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n →
    r.Prime → r ∣ n → (r - 1).factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H1_R2_H2_R1_H2_R1
