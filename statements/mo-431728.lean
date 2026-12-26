import Mathlib

namespace OMA.S_mo_431728

/-!
# Unit ball vs punctured ball in C^n: convexity failure, Poincare metric, and complete spiral

Source: https://mathoverflow.net/q/431728 (question body contrasts the pseudoconvex unit ball
B subset C^n with the non-pseudoconvex punctured ball B \ {0} and asks whether B \ {0} admits
a foliation by Euclidean-complete leaves).

Formalized here are the exact geometric, convexity, completeness, and explicit-curve identities:
(1) exact convexity of the unit ball B = {z in EuclideanSpace C (Fin n) : ||z|| < 1} vs exact
    failure of convexity of the punctured ball B \ {0} for every n >= 1 (for p = (1/2) e_0 and
    q = -(1/2) e_0, both lie in B \ {0}, yet their midpoint 0 = (1/2) p + (1/2) q does not!);
(2) exact Poincare-metric completeness vs finite Euclidean length of the unit-ball diameter
    (-1, 1): int_0^r 2 / (1 - t^2) dt = log((1 + r) / (1 - r)) -> +infty as r -> 1^-, while the
    Euclidean radius has length 1 < infty;
(3) exact explicit C^infty regular curve inside the punctured unit ball B \ {0} (n >= 1) of
    INFINITE Euclidean arc length! Setting gamma(t) = (1 - 1 / (t + 2)) * exp(i t) * e_0 for
    t >= 0:
    - 1/2 <= ||gamma(t)|| < 1 for all t >= 0 (so gamma(t) stays strictly inside B \ {0}!);
    - ||gamma'(t)|| >= 1/2 for all t >= 0 (since the angular velocity term has norm >= 1/2!),
      hence int_0^T ||gamma'(t)|| dt >= T / 2 -> +infty as T -> +infty!

Not formalized: holomorphic foliations of the punctured ball B \ {0} by complete complex
submanifolds or Alarcon's theorem on complete foliations of the unit ball.

Credit: @yhay81
-/

noncomputable def puncSpiral (t : ℝ) : ℂ :=
  ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)

theorem main : (∀ n : ℕ, Convex ℝ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)) ∧ (∀ n : ℕ, 1 ≤ n → ¬ Convex ℝ (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 \ {0})) ∧ (∀ r : ℝ, 0 ≤ r → r < 1 → ∫ t in (0 : ℝ)..r, (2 / (1 - t ^ 2)) = Real.log ((1 + r) / (1 - r))) ∧ Filter.Tendsto (fun r : ℝ => Real.log ((1 + r) / (1 - r))) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop ∧ (∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ ‖puncSpiral t‖ ∧ ‖puncSpiral t‖ < 1 ∧ 1 / 2 ≤ ‖deriv puncSpiral t‖) ∧ (∀ T : ℝ, 0 ≤ T → T / 2 ≤ ∫ t in (0 : ℝ)..T, ‖deriv puncSpiral t‖) := by sorry

end OMA.S_mo_431728
