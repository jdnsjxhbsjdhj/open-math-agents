import Mathlib

namespace OMA.S_mo_357914

/-!
# Hyperbolic Collar Lemma width function and cusp-to-cylinder gradient scaling

Source: https://mathoverflow.net/q/357914 (question body quotes Lemma 10.7 of BEHWZ giving the
gradient bound ||grad F_n(x)|| <= C / rho(x) in terms of the hyperbolic injectivity radius rho(x)
on a punctured Riemann surface).

Formalized here are the exact analytic identities of the Keen-Halpern hyperbolic Collar Lemma
and the cusp-vs-cylinder metric gradient scaling:
(1) for every closed hyperbolic geodesic length ell > 0, the collar half-width
    w(ell) = arsinh(1 / sinh(ell / 2)) is strictly positive, strictly decreasing in ell, and
    satisfies the exact collar identities sinh(w(ell)) * sinh(ell / 2) = 1 and
    cosh(w(ell)) = cosh(ell / 2) / sinh(ell / 2) = coth(ell / 2);
(2) pinching and expanding asymptotics: w(ell) -> +infty as ell -> 0+ (collar degenerates to a
    hyperbolic cusp) and w(ell) -> 0+ as ell -> +infty;
(3) exact cusp-to-cylinder gradient comparison on the punctured disk 0 < r < 1: with the
    cylindrical conformal factor lambda_cyl(r) = 1 / r and hyperbolic cusp factor
    lambda_hyp(r) = 1 / (r * (-log r)), the ratio rho(r) = lambda_hyp(r) / lambda_cyl(r) equals
    1 / (-log r) > 0, satisfies rho(r) -> 0+ as r -> 0+, satisfies lambda_hyp = lambda_cyl * rho,
    and yields |df| / lambda_cyl <= C -> |df| / lambda_hyp <= C / rho and
    |df| * lambda_cyl <= M -> |df| * lambda_hyp <= M * rho.

Not formalized: the global hyperbolic thick-thin decomposition or BEHWZ SFT compactness
theorem (Lemma 10.7 of Bourgeois-Eliashberg-Hofer-Wysocki-Zehnder).

Credit: @yhay81
-/

noncomputable def collarW (l : ℝ) : ℝ := Real.arsinh (1 / Real.sinh (l / 2))

theorem main : (∀ l : ℝ, 0 < l → 0 < collarW l ∧ Real.sinh (collarW l) * Real.sinh (l / 2) = 1 ∧ Real.cosh (collarW l) = Real.cosh (l / 2) / Real.sinh (l / 2)) ∧ (StrictAntiOn collarW (Set.Ioi 0) ∧ Filter.Tendsto collarW (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧ Filter.Tendsto collarW Filter.atTop (nhds 0)) ∧ (∀ (r df C : ℝ), 0 < r → r < 1 → let lCyl := r⁻¹; let lHyp := (r * (-Real.log r))⁻¹; let ρ := (-Real.log r)⁻¹; 0 < ρ ∧ lHyp = lCyl * ρ ∧ (|df| / lCyl ≤ C → |df| / lHyp ≤ C / ρ) ∧ (∀ (M : ℝ), |df| * lCyl ≤ M → |df| * lHyp ≤ M * ρ)) ∧ Filter.Tendsto (fun r : ℝ => (-Real.log r)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry

end OMA.S_mo_357914
