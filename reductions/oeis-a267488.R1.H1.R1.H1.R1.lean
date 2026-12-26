import OMAReductions.R_oeis_a267488_R1_H1_R1

-- Reduction oeis-a267488.R1.H1.R1.H1.R1 of step oeis-a267488.R1.H1.R1.H1
-- Credit: @jeremymccartycollective-ai

/-!
Split the finite range of H1 by the index `n`. H1 is the lower half
`3 < n ≤ 153`. H2 is the upper half `153 < n ≤ 303`.
Every `n` with `3 < n ≤ 303` falls in exactly one half, so together they give the step.
-/

namespace OMA.R_oeis_a267488_R1_H1_R1_H1_R1

open OMA.S_oeis_a267488

/-- The lower half of the finite range: `3 < n ≤ 153`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 153 → a n = 3 ^ n - 1

/-- The upper half of the finite range: `153 < n ≤ 303`. -/
def H2 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 303 → a n = 3 ^ n - 1

theorem main : H1 → H2 → OMA.R_oeis_a267488_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases hle : n ≤ 153
  · exact h1 n hlo hle
  · exact h2 n (by omega) hhi

end OMA.R_oeis_a267488_R1_H1_R1_H1_R1
