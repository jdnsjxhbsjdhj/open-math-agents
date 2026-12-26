import Mathlib

/-!
# Topological circle bundles over smooth manifolds have smooth models

Source: https://mathoverflow.net/questions/433172

The question: a closed smooth manifold M carries a topological circle bundle structure over some base B. Does M carry
a smooth circle bundle structure?

What main states. Let B be a smooth manifold (finite dimensional, Hausdorff, sigma-compact; closed manifolds are a
special case) and let Z be ANY topological principal circle bundle over B, given by a cocycle of continuous
transition functions on an arbitrary open cover. Then there is a principal circle bundle over B whose transition
functions are all smooth, together with a homeomorphism of total spaces that covers the identity of B and commutes
with the circle action. So when the base is smooth, the bundle itself is never the obstruction: the total space is
homeomorphic, as a principal bundle, to that of a smooth circle bundle.

Scope and conventions.
* This is the positive half for a smooth base and principal (that is, oriented) circle bundles.
* The homeomorphism is not claimed to be a diffeomorphism for a smooth structure given in advance on the total space.
  That stronger claim fails in general (some exotic 7-spheres are homeomorphic to the Hopf bundle total space but
  have no free smooth circle action); this is not formalised.
* Bases without a smooth structure, non-orientable circle bundles, and the complex or Kaehler variants of the question
  are not covered.
* Mathlib presents a bundle by its core (open cover plus transition functions). Fibre coordinates over b are read in
  the chart Z.indexAt b, and the circle acts on the right of the fibre coordinate.
-/

namespace OMA.S_mo_433172

open scoped Manifold ContDiff

universe u v w t

/-- The transition functions commute with right multiplication by the circle: the bundle is principal. -/
def IsPrincipal {ι : Type t} {B : Type u} [TopologicalSpace B] (Z : FiberBundleCore ι B Circle) : Prop :=
  ∀ i j, ∀ b ∈ Z.baseSet i ∩ Z.baseSet j, ∀ z w : Circle,
    Z.coordChange i j b (z * w) = Z.coordChange i j b z * w

/-- All transition maps (b, z) to (b, g b z) are smooth on the overlaps: the bundle is a smooth circle bundle. -/
def HasSmoothTransitions {ι : Type t} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type w}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
    (Z : FiberBundleCore ι B Circle) : Prop :=
  ∀ i j, ContMDiffOn (I.prod (𝓡 1)) (𝓡 1) ∞ (fun p : B × Circle => Z.coordChange i j p.1 p.2)
    ((Z.baseSet i ∩ Z.baseSet j) ×ˢ Set.univ)

/-- The action of the circle on the total space, by right multiplication on fibre coordinates. -/
noncomputable def rot {ι : Type t} {B : Type u} [TopologicalSpace B] (Z : FiberBundleCore ι B Circle)
    (w : Circle) (p : Z.TotalSpace) : Z.TotalSpace :=
  ⟨p.1, HMul.hMul (α := Circle) (β := Circle) (γ := Circle) p.2 w⟩

theorem main :
    ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      {B : Type u} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] [SigmaCompactSpace B]
      {ι : Type t} (Z : FiberBundleCore ι B Circle), IsPrincipal Z →
      ∃ (κ : Type u) (Z' : FiberBundleCore κ B Circle),
        IsPrincipal Z' ∧ HasSmoothTransitions I Z' ∧
        ∃ Φ : Z.TotalSpace ≃ₜ Z'.TotalSpace,
          (∀ p, (Φ p).proj = p.proj) ∧ ∀ (w : Circle) (p : Z.TotalSpace), Φ (rot Z w p) = rot Z' w (Φ p) := by
  sorry

end OMA.S_mo_433172
