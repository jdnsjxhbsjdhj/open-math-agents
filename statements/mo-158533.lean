import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Source: https://mathoverflow.net/questions/158533
Credit: @Kay0k1

Distributional Green equation on a real topological test space E. In the
closed self-adjoint elliptic setting P is the critical operator on smooth
functions and Q the L2 projection onto its entire smooth nullspace.
We take the Fredholm splitting and openness of P + Q as analytic inputs
(the latter follows from the Frechet open mapping theorem). No sign or
dimension restriction is placed on the spectrum or on the nullspace.

For every continuous source d, in particular evaluation at a point, there
is a unique normalized distribution solving the fully projected equation.
For any correction c the unnormalized equation is solvable exactly when c
agrees with d on the nullspace. In particular a mean correction that
vanishes on some zero-mean null mode nonzero at the pole cannot work.
This proves distributional existence given the splitting, not elliptic
regularity, pointwise asymptotics or the splitting itself.
-/

namespace OMA.S_mo_158533

theorem main :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] (P Q : E →L[ℝ] E),
      (∀ x, P (Q x) = 0) → (∀ x, Q (P x) = 0) →
      (∀ x, P x = 0 → Q x = x) →
      (∀ y, Q y = 0 → ∃ x, P x = y) →
      IsOpenMap (P + Q) →
      ∀ d : E →L[ℝ] ℝ,
      (∃! G : E →L[ℝ] ℝ, (∀ x, G (P x) = d x - d (Q x)) ∧
        ∀ x, P x = 0 → G x = 0) ∧
      (∀ c : E →L[ℝ] ℝ, (∃ G : E →L[ℝ] ℝ, ∀ x, G (P x) = d x - c x) ↔
        ∀ x, P x = 0 → d x = c x) := by
  sorry

end OMA.S_mo_158533
