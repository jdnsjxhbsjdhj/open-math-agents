import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/

universe u
namespace OAI.PiExponent.ProjectiveLine
open CategoryTheory AlgebraicGeometry
variable (F : Type u) [CommRing F]

private theorem _proof_8  : (infinityChartOverlap F).opensRange = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial F) := by

  simpa only [infinityChartOverlap_eq] using
    (Scheme.Hom.opensRange_comp_of_isIso (laurentInversion F) (zeroChartOverlap F)).trans
      (zeroChartOverlap_opensRange F)

end OAI.PiExponent.ProjectiveLine

theorem OMA.solution : OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.PiExponent.ProjectiveLine._proof_8.{0}
