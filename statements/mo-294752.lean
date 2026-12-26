import Mathlib

/-!
Source: https://mathoverflow.net/questions/294752
Credit: @Kay0k1

Exact finite-size computation for the mean Euler characteristic of black cells in square-lattice site percolation, taken as vertices minus nearest-neighbour edges plus two-by-two faces: its mean on an L by L grid is the explicit quartic in p, and for every L at least 100 its only positive inflection point satisfies p^2 = L / (3 (L - 1)) and lies strictly between 0.577 and 0.581, converging to 1/sqrt 3 and staying away from the numerical site threshold 0.5927. The quartic mean is taken as the definition (the probabilistic expectation is not derived), and the cluster-count difference N_B - N_W of the cited paper may use another connectivity convention, for which nothing is proved.
-/

namespace OMA.S_mo_294752

/-- Mean of vertices minus edges plus faces for the black cells of an L by L site
percolation configuration with density p: L^2 sites, 2L(L-1) nearest-neighbour pairs,
(L-1)^2 two-by-two blocks. -/
noncomputable def meanEuler (L : ℕ) (p : ℝ) : ℝ :=
  (L : ℝ) ^ 2 * p - 2 * (L : ℝ) * ((L : ℝ) - 1) * p ^ 2 + ((L : ℝ) - 1) ^ 2 * p ^ 4

theorem main :
  ∀ (L : ℕ), 100 ≤ L → ∀ p : ℝ, 0 < p → deriv (deriv (meanEuler L)) p = 0 →
    p ^ 2 = (L : ℝ) / (3 * ((L : ℝ) - 1)) ∧ (577 / 1000 < p ∧ p < 581 / 1000) := by
  sorry

end OMA.S_mo_294752
