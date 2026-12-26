import OMAReductions.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/NumberTheory/PiExponent, license Apache-2.0.
Statement H1 of wp-convergence-of-the-flint-hills-series.R1 credited to @mucoucah.
This closed atomic reduction tree partitions the 839-module (4.1 MB) formal proof of
`GlobalInterpolationStatement` into 9 reductions and 10 leaf proofs (each <= 460 KB).
-/


namespace OAI.PiExponent.TransverseWeightedMultiplicity
open scoped BigOperators

private theorem _proof_3 {m k : ℕ}
    (hkm : k ≤ m) (kappa : Fin k → ℝ) (sigma : ℝ)
    (hsigma : 0 < sigma) (hkappa : ∀ i, 0 ≤ kappa i) : (k : ℝ) ^ k * (∏ i, kappa i) / (sigma / ((m : ℝ) + 2)) ^ k ≤
      (2 * ((m : ℝ) + 2) ^ (m + 2) *
        (1 + ((m : ℝ) + 2) / sigma) ^ (m + 2)) * ∏ i, kappa i := by

  have h := PiExponentApprox.rectangular_multiplicity_constant_le_enlarged
    m k sigma hsigma hkm
  have hp : 0 ≤ ∏ i, kappa i := Finset.prod_nonneg (fun i _ => hkappa i)
  have hh := mul_le_mul_of_nonneg_right h hp
  calc (k : ℝ) ^ k * (∏ i, kappa i) / (sigma / ((m : ℝ) + 2)) ^ k
      = (k : ℝ) ^ k * (((m : ℝ) + 2) / sigma) ^ k * ∏ i, kappa i := by
        have h1 : sigma ≠ 0 := hsigma.ne'
        have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
        rw [div_pow, div_pow]; field_simp [h1, h2]
    _ ≤ _ := hh

end OAI.PiExponent.TransverseWeightedMultiplicity

theorem OMA.solution : OMA.R_wp_convergence_of_the_flint_hills_series_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact @OAI.PiExponent.TransverseWeightedMultiplicity._proof_3
