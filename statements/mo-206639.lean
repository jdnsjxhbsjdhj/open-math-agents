import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Doubly slice knots and an embedding of a 4-manifold
Source: https://mathoverflow.net/questions/206639 (user156937, CC BY-SA)
Credit: @PianothShaveck

A marked embedding criterion, in both categories. It uses two open four-manifolds,
with no prescribed candidate in the question. Fix U around the equator E in the
standard four-sphere and a smaller open cap C in U into which E can be moved by
an ambient motion supported in U. Let V be the exterior cap overlapping C.
For example, in stereographic coordinates with E the unit sphere, take radii
3 for U, 1/2 for C, and V the exterior of radius 1/3 including infinity.
A smooth radial contraction on the unit ball, continued by a strictly increasing
smooth radial function equal to the identity from radius 2 on, supplies the
motion (choose a contraction factor below 1/2). These choices precede K.

Test for an embedding of U taking exactly K on E into the fixed standard
two-sphere, together with a second embedding on V agreeing on C ∩ V.
There is NO compatibility condition on the rest of U ∩ V, in particular none
at E when C misses E. No separation or exhaustiveness of images is required.
The cap test is only on a parallel copy away from the knot. This is a relative
criterion, not an assertion about an unmarked surgery or a branched cover.

The result holds for every such choice of template (even without disjointness
of C and E), for all subsets K of E, hence in particular for all knots.
Unknotted means carried to the standard sphere by an ambient isomorphism.
We include both the set-theoretic intersection in the question and the usual
transverse interpretation via simultaneous local coordinates.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology

namespace OMA.S_mo_206639

abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev S4 := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
def E : Set S4 := {x | x.val 0 = 0}
def L : Set S4 := {x | x.val 1 = 0 ∧ x.val 2 = 0}

-- Order zero is the topological category, infinite order the smooth category.
def Reg (n : ℕ∞ω) (f : S4 → S4) (x : S4) : Prop :=
  ContMDiffAt (𝓡 4) (𝓡 4) n f x

def Ambient (n : ℕ∞ω) (h : S4 ≃ S4) : Prop :=
  (∀ x, Reg n h x) ∧ (∀ x, Reg n h.symm x)

-- Open embedding of U with inverse j on the image. Values off the indicated
-- domains are immaterial. The last condition gives the open image locally.
def Emb (n : ℕ∞ω) (U : Set S4) (f j : S4 → S4) : Prop :=
  ∀ x ∈ U, Reg n f x ∧ Reg n j (f x) ∧ j (f x) = x ∧
    ∀ᶠ y in 𝓝 (f x), f (j y) = y

def Crossing (n : ℕ∞ω) (f : S4 → S4) (x : S4) : Prop :=
  ∃ e : OpenPartialHomeomorph S4 R4, x ∈ e.source ∧
    ContMDiffOn (𝓡 4) (𝓡 4) n e e.source ∧
    ContMDiffOn (𝓡 4) (𝓡 4) n e.symm e.target ∧
    ∀ᶠ z in 𝓝 x, (z ∈ E ↔ e z 0 = 0) ∧ (f z ∈ L ↔ e z 1 = 0 ∧ e z 2 = 0)

def Cut (n : ℕ∞ω) (transverse : Bool) (K : Set S4) (f : S4 → S4) : Prop :=
  K = E ∩ f ⁻¹' L ∧ (transverse = true → ∀ x ∈ K, Crossing n f x)

def DoublySlice (n : ℕ∞ω) (transverse : Bool) (K : Set S4) : Prop :=
  ∃ F : S4 ≃ S4, Ambient n F ∧ Cut n transverse K F

def CapTest (n : ℕ∞ω) (transverse : Bool) (K U C V : Set S4) : Prop :=
  ∃ f j g k : S4 → S4, Emb n U f j ∧ Emb n V g k ∧
    EqOn f g (C ∩ V) ∧ Cut n transverse K f

theorem main : ∀ (n : ℕ∞ω), (n = 0 ∨ n = ∞) →
    ∀ (U C V : Set S4), IsOpen U → IsOpen C → IsOpen V → C ⊆ U →
    C ∪ V = univ → (C ∩ V).Nonempty → E ⊆ U →
    (∃ h : S4 ≃ S4, Ambient n h ∧ MapsTo h E C ∧
      ∃ D : Set S4, IsClosed D ∧ D ⊆ U ∧ EqOn h id Dᶜ) →
    ∀ (transverse : Bool) (K : Set S4), K ⊆ E →
      (DoublySlice n transverse K ↔ CapTest n transverse K U C V) := by
  sorry

end OMA.S_mo_206639
