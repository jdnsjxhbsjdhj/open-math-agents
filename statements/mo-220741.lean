import Mathlib

/-!
# Smooth structure on the groupoid of infinitesimal holonomy transformations

Source: https://mathoverflow.net/questions/220741
Credit: @Kay0k1

For a Riemannian foliation of `M` such that any two points are joined by a horizontal curve, let `S` be
the groupoid over `M` of all linear isomorphisms `V_x → V_y` of vertical spaces that are induced by the
holonomy along horizontal curves.  The post asks when `S` is a Lie groupoid, and suggests as a
condition that near each point `p` there are horizontal curves from `p` to `x` that depend smoothly on
`x`.

The theorem shows that this is the right condition, together with a condition on the holonomy group
at one point.  The vertical bundle is taken in local trivializations, so a linear isomorphism
`V_x → V_y` is an element `g` of a Lie group `Γ`, here `GL(k, ℝ)`, and `S` is a set of triples
`(x, g, y)`.  All results hold for every transitive subgroupoid `S` and every Lie group `Γ`.
* `Iso S p` is the holonomy group at `p`, the set of `g` with `(p, g, p) ∈ S`.
* `SmoothSections S`: near each `p` there is a smooth `σ` such that `σ x : V_p → V_x` is in `S`.  The
  family of horizontal curves suggested in the post gives such a `σ`.
* `LocallyProduct S`: near all `x₀`, `y₀` there are smooth `α : V_p → V_x` and `β : V_p → V_y` such that
  `(x, g, y) ∈ S` iff `β(y)⁻¹ g α(x) ∈ Iso S p`.  So the diffeomorphism
  `(x, g, y) ↦ (x, β(y)⁻¹ g α(x), y)` of `A × Γ × B` maps `S` onto `A × Iso S p × B`.

(1) `S` has smooth local sections iff it is locally a product.
(2) If so, then two smooth local sections `σ`, `τ` at `p` differ by a map `x ↦ τ(x)⁻¹ σ(x)` which is
    smooth and has values in `Iso S p`.  These are the coordinate changes of the product structures.
(3) If so, then `S` is closed in the space of all triples iff the holonomy group `Iso S p` is closed
    in `Γ`, for each `p`.

Consequence: if there are smooth local sections and the holonomy group at one point is closed, then it
is a Lie subgroup by Cartan's theorem, and `S` is a closed embedded Lie subgroupoid.

Caveats: Cartan's theorem and the last conclusion are not formalized.  Horizontal curves are not
formalized; it is not decided for which foliations smooth sections exist or the group is closed.  Lie
groupoid structures on `S` with a topology finer than the one of the space of triples are not
treated.
-/

namespace OMA.S_mo_220741

open scoped Manifold ContDiff

variable {M Γ : Type*} [Group Γ]

/-- `S` is a transitive subgroupoid of the groupoid of all triples `(x, g, y)`, `g : V_x → V_y`. -/
structure IsTransitiveGroupoid (S : Set (M × Γ × M)) : Prop where
  one : ∀ x, (x, 1, x) ∈ S
  mul : ∀ x y z g h, (x, g, y) ∈ S → (y, h, z) ∈ S → (x, h * g, z) ∈ S
  inv : ∀ x y g, (x, g, y) ∈ S → (y, g⁻¹, x) ∈ S
  trans : ∀ x y, ∃ g, (x, g, y) ∈ S

/-- The holonomy group at `p`. -/
def Iso (S : Set (M × Γ × M)) (p : M) : Set Γ := {g | (p, g, p) ∈ S}

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H') [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace Γ] [ChartedSpace H' Γ]

/-- `σ` is a smooth section over the open set `A`, starting at `p`. -/
def IsSection (S : Set (M × Γ × M)) (p : M) (A : Set M) (σ : M → Γ) : Prop :=
  IsOpen A ∧ ContMDiffOn I I' ∞ σ A ∧ ∀ x ∈ A, (p, σ x, x) ∈ S

/-- Smooth local sections exist near each point. -/
def SmoothSections (S : Set (M × Γ × M)) : Prop :=
  ∀ p, ∃ A σ, p ∈ A ∧ IsSection I I' S p A σ

/-- Locally `S` is the product of open sets of `M` and the holonomy group. -/
def LocallyProduct (S : Set (M × Γ × M)) : Prop :=
  ∀ p x₀ y₀ : M, ∃ (A B : Set M) (α β : M → Γ), IsOpen A ∧ IsOpen B ∧ x₀ ∈ A ∧ y₀ ∈ B ∧
    ContMDiffOn I I' ∞ α A ∧ ContMDiffOn I I' ∞ β B ∧
    ∀ x ∈ A, ∀ y ∈ B, ∀ g, (x, g, y) ∈ S ↔ (β y)⁻¹ * g * α x ∈ Iso S p

theorem main :
    ∀ (E H E' H' M Γ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
      (I' : ModelWithCorners ℝ E' H') [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [TopologicalSpace Γ] [ChartedSpace H' Γ] [Group Γ] [LieGroup I' ∞ Γ]
      (S : Set (M × Γ × M)), IsTransitiveGroupoid S →
      (SmoothSections I I' S ↔ LocallyProduct I I' S) ∧
      (∀ (p : M) (A B : Set M) (σ τ : M → Γ), IsSection I I' S p A σ → IsSection I I' S p B τ →
        ContMDiffOn I I' ∞ (fun x => (τ x)⁻¹ * σ x) (A ∩ B) ∧
          ∀ x ∈ A ∩ B, (τ x)⁻¹ * σ x ∈ Iso S p) ∧
      (SmoothSections I I' S → ∀ p, IsClosed S ↔ IsClosed (Iso S p)) := by
  sorry

end OMA.S_mo_220741
