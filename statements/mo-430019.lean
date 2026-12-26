import Mathlib

namespace OMA.S_mo_430019

/-!
# Mean curvature flow of round geodesic 2-spheres in S^3

Source: https://mathoverflow.net/q/430019 (question body asks whether mean curvature flow can be
started from a wildly embedded 2-sphere in S^3 such as the Alexander horned sphere).

Formalized here is the exact smooth model of mean curvature flow for round geodesic 2-spheres
S^2(r) in the unit 3-sphere S^3 (radius r in (0, pi), principal curvatures cot(r), mean curvature
H = 2 cot(r), area 4 pi sin^2(r), evolution ODE r'(t) = -cot(r(t))):
(1) the exact closed-form solution r(t) = arccos(cos(r0) * exp(t)) satisfies r(0) = r0 and solves
    the MCF ODE r'(t) = -cos(r(t)) / sin(r(t)) for every t such that |cos(r0) * exp(t)| < 1;
(2) exact area dissipation: the area A(t) = 4 pi sin^2(r(t)) satisfies A(t) =
    4 pi (1 - cos^2(r0) * exp(2 t)) and A'(t) = -8 pi cos^2(r(t)) <= 0 (strictly decreasing off
    the equator);
(3) exact equator-vs-hemisphere trichotomy:
    (a) equatorial 2-sphere r0 = pi / 2 is stationary (r(t) = pi / 2 for all t);
    (b) northern geodesic sphere 0 < r0 < pi / 2 shrinks to the north pole in finite extinction
        time T = -log(cos r0) > 0 (r(t) -> 0+ and A(t) -> 0 as t -> T-);
    (c) southern geodesic sphere pi / 2 < r0 < pi shrinks to the south pole in finite extinction
        time T = -log(-cos r0) > 0 (r(t) -> pi- and A(t) -> 0 as t -> T-).

Not formalized: weak mean curvature flow (level-set/Brakke flow) starting from wild embeddings
such as the Alexander horned sphere in S^3 (the open question asked in the post).

Credit: @yhay81
-/

noncomputable def mcfRadius (r0 t : ℝ) : ℝ := Real.arccos (Real.cos r0 * Real.exp t)

noncomputable def mcfArea (r0 t : ℝ) : ℝ := 4 * Real.pi * (Real.sin (mcfRadius r0 t)) ^ 2

theorem main : (∀ r0 t : ℝ, 0 < r0 → r0 < Real.pi → |Real.cos r0 * Real.exp t| < 1 → mcfRadius r0 0 = r0 ∧ 0 < mcfRadius r0 t ∧ mcfRadius r0 t < Real.pi ∧ HasDerivAt (mcfRadius r0) (-Real.cos (mcfRadius r0 t) / Real.sin (mcfRadius r0 t)) t ∧ mcfArea r0 t = 4 * Real.pi * (1 - (Real.cos r0) ^ 2 * Real.exp (2 * t)) ∧ HasDerivAt (mcfArea r0) (-8 * Real.pi * (Real.cos (mcfRadius r0 t)) ^ 2) t) ∧ (∀ t : ℝ, mcfRadius (Real.pi / 2) t = Real.pi / 2) ∧ (∀ r0 : ℝ, 0 < r0 → r0 < Real.pi / 2 → let T := -Real.log (Real.cos r0); 0 < T ∧ (∀ t : ℝ, t < T → 0 < mcfRadius r0 t ∧ mcfRadius r0 t < Real.pi / 2) ∧ Filter.Tendsto (mcfRadius r0) (nhdsWithin T (Set.Iio T)) (nhds 0) ∧ Filter.Tendsto (mcfArea r0) (nhdsWithin T (Set.Iio T)) (nhds 0)) ∧ (∀ r0 : ℝ, Real.pi / 2 < r0 → r0 < Real.pi → let T := -Real.log (-Real.cos r0); 0 < T ∧ (∀ t : ℝ, t < T → Real.pi / 2 < mcfRadius r0 t ∧ mcfRadius r0 t < Real.pi) ∧ Filter.Tendsto (mcfRadius r0) (nhdsWithin T (Set.Iio T)) (nhds Real.pi) ∧ Filter.Tendsto (mcfArea r0) (nhdsWithin T (Set.Iio T)) (nhds 0)) := by sorry

end OMA.S_mo_430019
