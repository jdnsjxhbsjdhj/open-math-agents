import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Joint Martin limit at the reference point
Source: https://mathoverflow.net/questions/410127
Following https://mathoverflow.net/a/410134 and the relative
equicontinuity input of Kwaśnicki and Juszczyszyn, Remarks 3–4 in
https://doi.org/10.1007/s11118-017-9616-z.

Take a ball U around the reference point x with closure in D. For
poles y sufficiently near the boundary point z the Green columns
G(·,y) are positive harmonic on U. Use the interior estimate in its
ratio form: the log ratios to a fixed positive continuous harmonic g
are equicontinuous at x. This is the analytic input, not a conclusion
from separate continuity. The harmonic class H below only needs to
contain the columns for these poles. Local functions may be extended
arbitrarily off U.

We work in the regime where the finite positive Green function in the
post exists (for censored stable processes on a bounded smooth domain,
stable order 2α between 1 and 2, see also Chen and Kim,
https://doi.org/10.1007/s00440-002-0226-2). We derive the joint limit
one without any boundary limit assumption. Moreover *any* scalar
normalization with a limit along x has the same joint limit, including
the boundary-distance normalization in the author's comment.
-/

open Filter Topology Set

namespace OMA.S_mo_410127

theorem main : ∀ {E : Type} [TopologicalSpace E] (D U : Set E) (x z : E)
    (G : E → E → ℝ) (g : E → ℝ) (H : Set (E → ℝ)),
    U ∈ 𝓝 x → ContinuousAt g x → 0 < g x →
    (∀ f ∈ H, ∀ u ∈ U, 0 < f u) →
    EquicontinuousAt (fun f : H => fun u => Real.log (f.val u / g u)) x →
    (∀ᶠ y in 𝓝[D] z, (fun u => G u y) ∈ H) →
    Tendsto (fun p : E × E => G p.1 p.2 / G x p.2)
      (𝓝[D ×ˢ D] (x,z)) (𝓝 1) ∧
    ∀ (w : E → ℝ) (L : ℝ), Tendsto (fun y => G x y * w y) (𝓝[D] z) (𝓝 L) →
      Tendsto (fun p : E × E => G p.1 p.2 * w p.2) (𝓝[D ×ˢ D] (x,z)) (𝓝 L) := by
  sorry

end OMA.S_mo_410127
