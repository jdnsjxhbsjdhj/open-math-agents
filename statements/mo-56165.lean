import Mathlib

/-!
# Lattice count for the compactified Jacobian of the cusp

Source: https://mathoverflow.net/questions/56165

The post asks whether the cohomology (equivalently, the point counts over finite fields) of the compactified Jacobian
of a locally planar curve can be written as an orbital integral, that is as a count of lattices. This file carries this
out for the local compactified Jacobian of the cusp y^2 = x^3. Its complete local ring is the ring of power series
in t without linear term (x = t^2, y = t^3), inside its normalization K[[t]], and the delta invariant is 1.
`jac K` is the set of K-subspaces M of K[[t]] that are modules over this ring and have colength 1 in K[[t]].
`IsPrincipal K M` says M is the product of a unit of K[[t]] with the local ring, so that M is an invertible module.

`main` states, for every field K: `jac K` is in bijection with the projective line over K (the set `Option K`);
exactly one point is not principal; and for a finite field with q elements there are q + 1 points, of which q are
principal (the generalized Jacobian, the additive group).
-/

namespace OMA.S_mo_56165

open PowerSeries

/-- The complete local ring of the cusp inside `K[[t]]`: the power series without linear term. -/
def cuspRing (K : Type) [Field K] : Set (PowerSeries K) := {f | coeff 1 f = 0}

/-- The local compactified Jacobian of the cusp: subspaces of `K[[t]]` stable under the local ring, of colength 1. -/
def jac (K : Type) [Field K] : Set (Submodule K (PowerSeries K)) :=
  {M | (∀ f ∈ cuspRing K, ∀ m ∈ M, f * m ∈ M) ∧ Module.finrank K (PowerSeries K ⧸ M) = 1}

/-- `M` is a unit of `K[[t]]` times the local ring. -/
def IsPrincipal (K : Type) [Field K] (M : Submodule K (PowerSeries K)) : Prop :=
  ∃ u : PowerSeries K, IsUnit u ∧ (M : Set (PowerSeries K)) = (fun f => u * f) '' cuspRing K

theorem main :
    ∀ (K : Type) [Field K],
      Nonempty (Option K ≃ jac K) ∧
      {M | M ∈ jac K ∧ ¬ IsPrincipal K M}.ncard = 1 ∧
      (∀ [Fintype K], (jac K).ncard = Fintype.card K + 1 ∧
        {M | M ∈ jac K ∧ IsPrincipal K M}.ncard = Fintype.card K) := by
  sorry

end OMA.S_mo_56165
