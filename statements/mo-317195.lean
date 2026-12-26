import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The Curious Tiger polygon in arbitrary dimension

Source: https://mathoverflow.net/questions/317195
Credit: @siddsg7. Joseph O'Rourke's answer there suggests the term
strong visibility. This addresses the higher-dimensional question.

Use the convex polytope generalization, with a finite set B of off-target
point obstacles. S may be a lower-dimensional closed simplex, or any
nonempty compact convex target. A sight line may touch a bush at its
viewing endpoint. The optional finite C inside S lets us prescribe
target vertices too (or take C empty). The eligible bushes are ALL
those with unobstructed sight to ALL of S, so this set is maximal.

Take their convex hull together with C. The exact tests are full
dimension, containment of S, and convex position of the proposed
corners. No extra test for hidden bushes is needed. Indeed even a
hidden bush in the hull would lead to a visible, non-extreme one.
Consequently the whole solid has unobstructed sight and its boundary
is an ambient homeomorphic image of a sphere. Conversely these three
tests are necessary for a full-dimensional convex polytope enclosing
the target with exactly those corners. Nonconvex polygonizations are
outside this generalization.
-/

namespace OMA.S_mo_317195
open Set Metric
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def Clear (B S : Set (Space d)) (p : Space d) : Prop :=
  ∀ t ∈ S, ∀ b ∈ B, b ∉ openSegment ℝ p t

def corners (B S C : Set (Space d)) := {p ∈ B | Clear B S p} ∪ C

def Claim : Prop :=
  ∀ (d : ℕ) (B S C : Set (Space d)), B.Finite → C.Finite → C ⊆ S →
    Disjoint B S → S.Nonempty → IsCompact S → Convex ℝ S →
    let V := corners B S C
    let H := convexHull ℝ V
    (S ⊆ H ∧ (interior H).Nonempty ∧ V ⊆ H.extremePoints ℝ) ↔
      (S ⊆ H ∧ (interior H).Nonempty ∧ V = H.extremePoints ℝ ∧
        IsCompact H ∧ B ∩ H = {p ∈ B | Clear B S p} ∧
        (∀ p ∈ H, Clear B S p) ∧
        ∃ f : Space d ≃ₜ Space d, f '' frontier H = sphere 0 1)

theorem main : Claim := by
  sorry
end OMA.S_mo_317195
