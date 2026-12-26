import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/


namespace OAI.PiExponent.PowerCover
variable {σ k : Type*} [Fintype σ] [CommSemiring k]

private theorem _proof_4 (w : σ → ℕ) (hw : ∀ i, 0 < w i) : Function.Injective (powerSubstitution (k := k) w) := by

  rw [powerSubstitution_eq_mapDomainAlgHom]
  exact AddMonoidAlgebra.mapDomain_injective (scale_injective w hw)

end OAI.PiExponent.PowerCover

theorem OMA.solution : OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.PiExponent.PowerCover._proof_4.{0, 0}
