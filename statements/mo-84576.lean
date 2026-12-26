import Mathlib

/-!
# Evaluation at boundary marked points is not a pseudocycle, in the simplest monotone case

Source: https://mathoverflow.net/questions/84576

The question is about moduli spaces of parameterized holomorphic discs with boundary on a Lagrangian L, evaluated at the boundary points
1 and -1 and at the interior point 0, for monotone L, and about defining open Gromov-Witten invariants
by pseudocycles.

The theorem treats the unit circle in the plane (the equator of the sphere) and discs of degree one. The moduli space has
dimension 3. A pseudocycle needs a limit set of dimension at most 1. The theorem computes the limit set of the
evaluation map: it is a union of two tori, given by the bubbling off of a disc at 1 or at -1, and it is not covered by countably many
smooth curves. So the evaluation map is not a pseudocycle and only carries a chain with boundary. With the
interior marked point alone the limit set is a circle, and this obstruction disappears.
-/

namespace OMA.S_mo_84576

/-- Parameterized holomorphic discs of degree one with boundary on the unit circle: the pair (l, a) with ‖l‖ = 1 and
‖a‖ < 1 stands for the disc z ↦ l (z - a) / (1 - conj a z). This is a manifold of dimension 3. -/
abbrev Discs : Type := {x : ℂ × ℂ // ‖x.1‖ = 1 ∧ ‖x.2‖ < 1}

/-- The holomorphic disc with the given parameters. -/
noncomputable def disc (x : Discs) (z : ℂ) : ℂ :=
  x.1.1 * (z - x.1.2) / (1 - (starRingEnd ℂ) x.1.2 * z)

/-- The evaluation map at the boundary points 1 and -1 and at the interior point 0. -/
noncomputable def ev (x : Discs) : ℂ × ℂ × ℂ := (disc x 1, disc x (-1), disc x 0)

/-- The limit set of a map: the limits of values at points that leave every compact set. The definition of a
pseudocycle asks that this set has dimension at most dim M - 2. -/
def limitSet {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] (f : M → Y) : Set Y :=
  ⋂ (K : Set M) (_ : IsCompact K), closure (f '' Kᶜ)

theorem main :     -- the discs are holomorphic, with boundary on the circle
    (∀ x : Discs, DifferentiableOn ℂ (disc x) (Metric.closedBall 0 1) ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖disc x z‖ = 1) ∧
    -- the limit set of the evaluation map is the union of two tori
    limitSet ev = {w | ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧ (w.2.2 = w.1 ∨ w.2.2 = w.2.1)} ∧
    -- it is not covered by countably many smooth curves, so it does not have dimension at most 1 = 3 - 2
    (∀ g : ℕ → ℝ → ℂ × ℂ × ℂ, (∀ i, ContDiff ℝ 1 (g i)) → ¬ limitSet ev ⊆ ⋃ i, Set.range (g i)) ∧
    -- with the interior marked point alone the limit set is one circle, a smooth curve
    limitSet (fun x : Discs => disc x 0) = Metric.sphere (0 : ℂ) 1 ∧
    ∃ g : ℝ → ℂ, ContDiff ℝ 1 g ∧ Metric.sphere (0 : ℂ) 1 = Set.range g := by
  sorry

end OMA.S_mo_84576
