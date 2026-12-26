import Mathlib

/-!
# A lower bound for the crumpling dimension of round spheres

Source: https://mathoverflow.net/questions/444249

The crumpling dimension C(K,d) is the least n such that the simply connected space form M(K,d)
embeds smoothly and isometrically into every nonempty open set of Euclidean n-space. The question
asks what is known about C(K,d) for K = -1, 0, 1. The theorem below treats K = 1, the round sphere:
C(1,d) is at least 2 d.

More precisely, for d at least 1 no C3 isometric immersion of the unit d-sphere into Euclidean
n-space with n less than 2 d has image in a closed ball of radius less than 1. No codimension
assumption is hidden: the bound comes from the Chern-Kuiper-Otsuki argument at a farthest point.
The radius 1 is optimal, as the standard inclusion shows.
-/

namespace OMA.S_mo_444249

open scoped Manifold ContDiff
open Metric

/-- The round unit sphere of dimension `d`. -/
abbrev S (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- `f` pulls the Euclidean metric back to the round metric: the differential of `f` and the
differential of the standard inclusion give every tangent vector the same length. -/
def IsRoundIsometric {d n : ℕ} (f : S d → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (p : S d) (v : TangentSpace (𝓡 d) p),
    norm (E := EuclideanSpace ℝ (Fin n))
        (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p v) =
      norm (E := EuclideanSpace ℝ (Fin (d + 1)))
        (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
          (Subtype.val : S d → EuclideanSpace ℝ (Fin (d + 1))) p v)

/-- The unit `d`-sphere has smooth isometric embeddings into every nonempty open subset of
Euclidean `n`-space. The crumpling dimension `C(1,d)` is the least such `n`. -/
def Crumples (d n : ℕ) : Prop :=
  ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → U.Nonempty →
    ∃ f : S d → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f ∧ IsRoundIsometric f ∧
        Topology.IsEmbedding f ∧ Set.range f ⊆ U

theorem main : ∀ d : ℕ, 1 ≤ d →
    (∀ (n : ℕ) (f : S d → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 3 f → IsRoundIsometric f → r < 1 →
        (∀ p, f p ∈ closedBall c r) → 2 * d ≤ n) ∧
    (∀ n : ℕ, Crumples d n → 2 * d ≤ n) ∧
    (∃ f : S d → EuclideanSpace ℝ (Fin (d + 1)),
      ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ f ∧ IsRoundIsometric f ∧
        ∀ p, f p ∈ closedBall 0 1) := by
  sorry

end OMA.S_mo_444249
