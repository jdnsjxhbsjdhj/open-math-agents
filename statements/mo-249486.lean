import Mathlib

/-!
# The quotient of the 4-sphere by a smooth cyclic action fixing a (knotted) 2-sphere

Source: https://mathoverflow.net/questions/249486

Giffen and Sumners constructed smooth actions of `ℤ_p` on `S⁴` whose fixed point set is a knotted 2-sphere. The question asks for a
topological description of the quotient of `S⁴` by such an action, or by any smooth cyclic action fixing a knotted 2-sphere.

Let a finite group `G` act smoothly on `S⁴`, and let `K` be a smoothly embedded 2-sphere. Assume either that `G` has prime order and
`K` is its fixed point set, or that `G` is not trivial and `K` is the fixed point set of every `g ≠ 1`. `main` states that the
quotient `S⁴ / G` is a compact simply connected topological 4-manifold (Hausdorff, second countable, without boundary), and that
`S⁴ → S⁴ / G` is a branched covering with branch set the image of `K`: outside `K` it is a covering with `|G|` sheets, and near a
point of `K` it is `(v, z) ↦ (v, z^|G|)` on `ℂ × ℂ`, where `K` is `z = 0`.

The 2-sphere `K` may be knotted or not. That a manifold with these properties is homeomorphic to `S⁴` needs in addition its
homology and the theorem of Freedman; this is not part of the statement.
-/

namespace OMA.S_mo_249486

open scoped Manifold ContDiff

/-- The unit sphere of dimension 4, with its standard smooth structure. -/
abbrev S4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

/-- The unit sphere of dimension 2, with its standard smooth structure. -/
abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- `K` is the image of a smooth embedding of the 2-sphere in the 4-sphere (an injective immersion of a compact manifold). -/
def IsSmoothTwoSphere (K : Set S4) : Prop :=
  ∃ f : S2 → S4, ContMDiff (𝓡 2) (𝓡 4) ∞ f ∧ Function.Injective f ∧
    (∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡 4) f s)) ∧ Set.range f = K

/-- The orbit space `S⁴ / G` with the quotient topology. -/
abbrev OrbitSpace (G : Type) [Group G] [MulAction G S4] := Quotient (MulAction.orbitRel G S4)

/-- The quotient map `S⁴ → S⁴ / G`. -/
def proj (G : Type) [Group G] [MulAction G S4] (y : S4) : OrbitSpace G := Quotient.mk _ y

/-- `X` is a topological 4-manifold: Hausdorff, second countable, and every point has an open neighbourhood homeomorphic to an open
subset of `ℝ⁴`. -/
def IsTopologicalFourManifold (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    ∀ q : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), q ∈ e.source

/-- `S⁴ → S⁴ / G` is a covering with `|G|` sheets outside `K`, and near each point of `K` there are coordinates `e` on `S⁴` and `e'`
on `S⁴ / G`, with values in open subsets of `ℂ × ℂ`, in which `K` is `z = 0` and the map is `(v, z) ↦ (v, z^|G|)`. -/
def IsBranchedAlong (G : Type) [Group G] [MulAction G S4] (K : Set S4) : Prop :=
  IsCoveringMapOn (proj G) (proj G '' K)ᶜ ∧
  (∀ y : S4, y ∉ K → Nat.card (proj G ⁻¹' {proj G y}) = Nat.card G) ∧
  ∀ x ∈ K, ∃ (e : OpenPartialHomeomorph S4 (ℂ × ℂ)) (e' : OpenPartialHomeomorph (OrbitSpace G) (ℂ × ℂ)),
    x ∈ e.source ∧ e'.source = proj G '' e.source ∧
    (∀ y ∈ e.source, y ∈ K ↔ (e y).2 = 0) ∧
    ∀ y ∈ e.source, e' (proj G y) = ((e y).1, (e y).2 ^ Nat.card G)

theorem main : ∀ (G : Type) [Group G] [Finite G] [MulAction G S4] (K : Set S4),
    (∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (fun y : S4 => g • y)) →
    IsSmoothTwoSphere K →
    ((Nat.card G).Prime ∧ MulAction.fixedPoints G S4 = K ∨
      Nontrivial G ∧ ∀ g : G, g ≠ 1 → MulAction.fixedBy S4 g = K) →
    CompactSpace (OrbitSpace G) ∧ SimplyConnectedSpace (OrbitSpace G) ∧
      IsTopologicalFourManifold (OrbitSpace G) ∧ IsBranchedAlong G K := by
  sorry

end OMA.S_mo_249486
