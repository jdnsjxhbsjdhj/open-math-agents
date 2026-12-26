import OMAReductions.R_oeis_a242976_R2_H1_R1

-- Reduction oeis-a242976.R2.H1.R1.H1.R1 of step oeis-a242976.R2.H1.R1.H1
-- Credit: @jeremymccartycollective-ai

/-!
Split the finite range of H1 by the index `n`. H1 is the lower half
`2 < n ≤ 152` with `n` even. H2 is the upper half `152 < n ≤ 302` with `n` even.
Every even `n` with `2 < n ≤ 302` falls in exactly one half, so together they give the step.
-/

namespace OMA.R_oeis_a242976_R2_H1_R1_H1_R1

open OMA.S_oeis_a242976

/-- The lower half of the finite range: even `n` with `2 < n ≤ 152`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 152 → Even n → 0 < a n

/-- The upper half of the finite range: even `n` with `152 < n ≤ 302`. -/
def H2 : Prop :=
  ∀ n : ℕ, 152 < n → n ≤ 302 → Even n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a242976_R2_H1_R1.H1 := by
  intro h1 h2 n hlo hhi he
  by_cases hle : n ≤ 152
  · exact h1 n hlo hle he
  · exact h2 n (by omega) hhi he

end OMA.R_oeis_a242976_R2_H1_R1_H1_R1
