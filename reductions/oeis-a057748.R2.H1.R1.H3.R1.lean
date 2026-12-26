import OMAReductions.R_oeis_a057748_R2_H1_R1

/-!
Split H3 interval 500 ≤ k at k = 800.
-/

namespace OMA.R_oeis_a057748_R2_H1_R1_H3_R1

open OMA.S_oeis_a057748

def H1 : Prop :=
  ∀ k : ℕ, 500 ≤ k → k ≤ 800 → ∃ p q : ℕ, p + q = 12 * k + 7 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

def H2 : Prop :=
  ∀ k : ℕ, 800 < k → ∃ p q : ℕ, p + q = 12 * k + 7 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

theorem main : H1 → H2 → OMA.R_oeis_a057748_R2_H1_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 800
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a057748_R2_H1_R1_H3_R1
