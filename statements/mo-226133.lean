import Mathlib

/-!
# The total space of a family over a disc retracts onto the central fibre

Source: https://mathoverflow.net/questions/226133

The question asks for a proof, without resolution of singularities, that the total space of a proper
family `f : X → Δ` over the disc, smooth away from `0`, deformation retracts onto the fibre over `0`.

`main` is the topological theorem behind this. Let `f : X → ℂ` be a proper continuous map with values
in the closed unit disc `Δ`. Assume

* `f` is locally trivial over `Δ \ {0}`: this is Ehresmann's theorem for a proper submersion;
* the central fibre is a strong deformation retract, inside `X`, of some neighbourhood of
  itself: this is the local topology of algebraic varieties (for instance a
  triangulation of the pair, or a local flow), and it is an assumption near the central fibre only.

Then the whole of `X` strongly deformation retracts onto `f⁻¹(0)`. The proof pushes `X` into the given
neighbourhood by finitely many radial moves in local trivializations, so no resolution, no vector
fields and no choice of connection are needed. The two assumptions are not derived here from algebraic
geometry.
-/

namespace OMA.S_mo_226133

/-- `f` is locally trivial over the closed unit disc with the origin removed. -/
def LocallyTrivialOffZero {X : Type} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  ∀ z₀ : ℂ, ‖z₀‖ ≤ 1 → z₀ ≠ 0 →
    ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧
      ∃ (F : Type) (_ : TopologicalSpace F)
        (e : {x : X // f x ∈ U} ≃ₜ {z : ℂ // z ∈ U ∧ ‖z‖ ≤ 1} × F),
        ∀ x, ((e x).1 : ℂ) = f x

/-- Some open neighbourhood `V` of `A` can be deformed inside `X` into `A`, keeping `A` pointwise
fixed. -/
def NeighbourhoodDeformsInto {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧
    ∃ K : unitInterval × X → X, ContinuousOn K (Set.univ ×ˢ V) ∧
      (∀ x ∈ V, K (0, x) = x) ∧ (∀ x ∈ V, K (1, x) ∈ A) ∧ ∀ t, ∀ x ∈ A, K (t, x) = x

/-- `X` strongly deformation retracts onto `A`: there is a map `r : X → X` with values in `A` and a
homotopy from the identity to `r` which is constant on `A`. -/
def StrongDeformationRetractsOnto (X : Type) [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ r : C(X, X), (∀ x, r x ∈ A) ∧ Nonempty (ContinuousMap.HomotopyRel (ContinuousMap.id X) r A)

theorem main : ∀ (X : Type) [TopologicalSpace X] (f : X → ℂ),
    IsProperMap f → (∀ x, ‖f x‖ ≤ 1) → LocallyTrivialOffZero f →
    NeighbourhoodDeformsInto (f ⁻¹' {0}) →
    StrongDeformationRetractsOnto X (f ⁻¹' {0}) := by
  sorry

end OMA.S_mo_226133
