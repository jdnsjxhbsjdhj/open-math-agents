import OMAReductions.R_oeis_a399743_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_oeis_a399743_R1_H1_R2.H2 :=
  by
  -- r k = p (m - k) by a residue case split (grind); rewriting p (m - k) back to r k inside the
  -- sum turns the second claim into the folded baseline identity Fib743.baseline (2 * m).
  intro m v r p
  refine (fun h => ⟨h, ?_⟩) (by grind)
  rw [Finset.sum_congr rfl fun k _ => by rw [← h]; grind]
  simpa using Fib743.baseline (2 * m)
