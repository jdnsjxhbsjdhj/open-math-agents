import Mathlib.Dynamics.TopologicalEntropy.NetEntropy

/-!
# A global entropy criterion via homotopy classes of returns
Source: https://mathoverflow.net/questions/39789

A sufficient topological condition without a global section is exponential
growth of the number of different based homotopy classes traced by
flow segments from one small ball B back to B. Count segments at time
n−1 for a sample of n points. Close each in B. Take any finite selection
s n of starting points with pairwise distinct classes. We bound the
limsup exponential growth of its cardinalities by topological entropy
of the time-one map T. In particular positive growth suffices. For a flow
supported in a ball this mechanism cannot count local horseshoes, since
segments staying in the ball and closed there have trivial class.

Here are the local data in fundamental group coordinates on a closed
connected Riemannian manifold. Choose reference paths from a basepoint
to each point, inside B for points of B. Label a path x → y by following
the reference path to x, the path itself, then the reverse reference
path from y. Take a(x) the label of the unit flow segment and c(x,y)
the label of the short geodesic connector for nearby points. B is
strongly convex. U is sufficiently small that points with intersecting
U-balls have short connectors. The square identity is local: by uniform
continuity on the compact unit time interval the pointwise short
connectors between the two trajectories give a homotopy square.
No regularity of the reference paths as a family is needed.

This tests the flow itself, with no assertion that growth of return
classes alone is open. If a family has a common exponential lower
bound on those counts, the entropy bound holds throughout the family.
-/

open Filter Set Uniformity UniformSpace Dynamics ExpGrowth
open scoped SetRel ENNReal
namespace OMA.S_mo_39789

def Near {X : Type} (U : SetRel X X) (x y : X) :=
  (ball x U ∩ ball y U).Nonempty

def word {X G : Type} [Group G] (T : X → X) (a : X → G) (x : X) : ℕ → G
  | 0 => 1
  | k+1 => word T a x k * a (T^[k] x)

theorem main : ∀ {X G : Type} [UniformSpace X] [Group G]
    (T : X → X) (a : X → G) (c : X → X → G)
    (U : SetRel X X) (B : Set X) (s : ℕ → Finset X),
    U ∈ 𝓤 X →
    (∀ x y, Near U x y → Near U (T x) (T y) →
      a x * c (T x) (T y) = c x y * a y) →
    (∀ x ∈ B, ∀ y ∈ B, Near U x y → c x y = 1) →
    (∀ n, ∀ x ∈ s n, x ∈ B ∧ T^[n-1] x ∈ B) →
    (∀ n, Set.InjOn (fun x => word T a x (n-1)) (s n : Set X)) →
    expGrowthSup (fun n => ((s n).card : ℝ≥0∞)) ≤ coverEntropy T univ := by
  sorry

end OMA.S_mo_39789
