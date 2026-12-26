import OMAReductions.R_oeis_a057748_R2_H1_R1

/-!
Split H1 interval 501 ≤ k at k = 801.
-/

namespace OMA.R_oeis_a057748_R2_H1_R1_H1_R1

open OMA.S_oeis_a057748

def H1 : Prop :=
  ∀ k : ℕ, 501 ≤ k → k ≤ 801 → ∃ p q : ℕ, p + q = 12 * k - 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

def H2 : Prop :=
  ∀ k : ℕ, 801 < k → ∃ p q : ℕ, p + q = 12 * k - 1 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

theorem main : H1 → H2 → OMA.R_oeis_a057748_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 801
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a057748_R2_H1_R1_H1_R1
