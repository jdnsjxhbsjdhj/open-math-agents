import OMAReductions.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 6000000 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 6000000 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mse_1464339_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
