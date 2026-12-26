import Mathlib

/-!
# Monotonicity threshold for the toric height profile

Rolf Andreasson and Robert J. Berman,
*Sharp bounds on the height of K-semistable Fano varieties II, the log case*,
the monotonicity criterion in the proof of Lemma 3.3.
https://arxiv.org/abs/2312.05064

For the explicit height profile in that proof, let A be twice the
normalized height at t = 1. In positive dimension the profile increases
on the entire unit interval precisely when A is at least one.
-/

namespace OMA.S_arxiv_2312_05064

noncomputable def heightProfile (n : ℕ) (A t : ℝ) : ℝ :=
  t ^ n * A - t ^ n * Real.log (t ^ n)

theorem main :
    ∀ (n : ℕ) (A : ℝ), 0 < n →
      (StrictMonoOn (heightProfile n A) (Set.Icc 0 1) ↔ 1 ≤ A) := by
  sorry

end OMA.S_arxiv_2312_05064
