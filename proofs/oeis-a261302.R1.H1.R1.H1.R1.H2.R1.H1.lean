import OMAReductions.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1

-- Credit: @wholien
open OMA.S_oeis_a261302 (a)

-- The only positive terms with nontrivial gcd occur at 31, 237 and 240.
-- At each such step the next term is already too large for the small-square case.
set_option maxRecDepth 8000 in
private theorem bound : ∀ n ≤ 301, 0 < a n → 1 < Nat.gcd (a n) (2 * n + 1) →
    2 * a (n + 1) + (2 * (n + 1) + 1) ≤ a (n + 1) ^ 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi pos
  dsimp only
  intro hg _ _ _ small
  exact False.elim (small.not_ge (bound n hi pos hg))
