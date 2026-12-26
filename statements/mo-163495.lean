import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
The elliptic question, with the inward normal convention. Translate and
dilate an interior tangent ball to the unit ball, incorporating its squared
radius in c. The point a on its unit sphere is the point of tangency.
The original inward derivative is the derivative in these coordinates
divided by the positive radius.

Standard background used to state the local hypotheses:
* The interior sphere property of a smooth boundary.
* Morrey embedding for p > n and zero trace give continuity up to the
  boundary, u(a)=0 and existence of the one-sided derivative d.
* Taking the equation in distributions gives Δu ≤ -cu with continuous
  right hand side. The standard distribution-to-viscosity theorem for
  the Laplacian (e.g. Ishii, Funkcialaj Ekvacioj 38, 1995) gives the test
  inequality below. Only tests f(|x|²) touching from below are needed;
  their Laplacian is 4|x|² f''(|x|²)+2n f'(|x|²).

No comparison principle or boundary point estimate is a hypothesis.
The proof constructs a polynomial barrier on an outer shell, scales
it using compactness, and proves comparison by the interior test.
-/
namespace OMA.S_mo_163495

open Filter
open scoped Topology

theorem main :
    ∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
      (u c : EuclideanSpace ℝ (Fin n) → ℝ) (d : ℝ),
    ‖a‖ = 1 → u a = 0 →
    ContinuousOn u {x | ‖x‖ ≤ 1} → ContinuousOn c {x | ‖x‖ ≤ 1} →
    (∀ x, ‖x‖ ≤ 1 → 0 ≤ u x) → (∀ x, ‖x‖ < 1 → 0 < u x) →
    (∀ x, ‖x‖ < 1 → ∀ f g h : ℝ → ℝ,
      (∀ s, HasDerivAt f (g s) s) → (∀ s, HasDerivAt g (h s) s) →
      Continuous h →
      (∀ y, ‖y‖ ≤ 1 → f (‖y‖^2) ≤ u y) → f (‖x‖^2) = u x →
      4 * ‖x‖^2 * h (‖x‖^2) + 2 * (n : ℝ) * g (‖x‖^2) ≤ -c x * u x) →
    Tendsto (fun t : ℝ => (u ((1-t) • a) - u a) / t) (𝓝[>] 0) (𝓝 d) →
    0 < d := by
  sorry

end OMA.S_mo_163495
