import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/


namespace OAI.PiExponent.DeterminantContradiction
open Filter
open scoped Topology

private theorem _proof_1 (hgeometry : GlobalInterpolationStatement) (hanalytic : AnalyticAggregateStatement) : PiEventualLowerBound := by

  intro nu hnu
  by_contra h
  push Not at h
  have hbad : ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ,
      Q ≤ q ∧ |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) := by
    intro Q
    obtain ⟨p, q, hq, herr⟩ := h (max Q 2) (le_max_right _ _)
    exact ⟨p, q, (le_max_left _ _).trans hq, herr.le⟩
  obtain ⟨d⟩ := exists_admissible_parameters nu Arithmetic.lcmConstant collisionConstant
    hnu Arithmetic.lcmConstant_pos collisionConstant_pos hbad
  exact no_fixed_data_of_interpolation_and_analytic_aggregate hgeometry hanalytic nu hnu d

end OAI.PiExponent.DeterminantContradiction

theorem OMA.solution : OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1.H1 := by
  exact @OAI.PiExponent.DeterminantContradiction._proof_1
