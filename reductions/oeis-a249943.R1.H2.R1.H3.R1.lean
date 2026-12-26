import OMAReductions.R_oeis_a249943_R1_H2_R1

/-!
Split H3 interval 19 < p at p = 319.
-/

namespace OMA.R_oeis_a249943_R1_H2_R1_H3_R1

open OMA.S_oeis_a249943

def H1 : Prop :=
  ∀ p : ℕ, 19 < p → p ≤ 319 → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * p ∧ OMA.S_oeis_a249943.y i = p

def H2 : Prop :=
  ∀ p : ℕ, 319 < p → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * p ∧ OMA.S_oeis_a249943.y i = p

theorem main : H1 → H2 → OMA.R_oeis_a249943_R1_H2_R1.H3 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 319
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a249943_R1_H2_R1_H3_R1
