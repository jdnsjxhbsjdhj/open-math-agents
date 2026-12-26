import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/


namespace OAI.PiExponent.FormalBranchContact
open FormalBranchEvaluation FormalLogTruncation

private theorem _proof_5 {m : ℕ}
    (c : Fin m → ℂ) (y : PowerSeries ℂ) (x : Fin m → PowerSeries ℂ)
    (hne : y ≠ 1 ∨ ∃ i, x i ≠ PowerSeries.C (c i)) : ∃ i, branchCoordinates c y x i ≠ 0 := by

  by_cases hy : y = 1
  · obtain ⟨i, hi⟩ := hne.resolve_left (not_not.mpr hy)
    refine ⟨i.succ, ?_⟩
    simpa [branchCoordinates, hy, PowerSeries.subst_zero_of_constantCoeff_zero
      PowerSeries.constantCoeff_log, sub_eq_zero] using hi
  · exact ⟨0, by simpa [branchCoordinates, sub_eq_zero] using hy⟩

end OAI.PiExponent.FormalBranchContact

theorem OMA.solution : OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.PiExponent.FormalBranchContact._proof_5
