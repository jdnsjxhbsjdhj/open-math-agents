import Mathlib

/-!
# The part of the annulus theorem which has a simple proof

Source: https://mathoverflow.net/questions/273272

The question concerns a hypothetical proof of the TOP h-cobordism theorem and of the annulus theorem without surgery. It asks
which attempts were made, which intermediate results were obtained, and whether a simple proof is still plausible.

`main` proves in all dimensions, by elementary means, the intermediate results which reduce the annulus theorem to the stable
homeomorphism theorem. A homeomorphism of ℝ^n is stable if it is a product of homeomorphisms each of which is the identity on
some nonempty open set. `main` states:
(1) the annulus theorem holds for stable homeomorphisms h: if h maps the closed unit ball into the open ball of radius R, the
region between the image of the unit ball and the sphere of radius R is the image of a round annulus under a homeomorphism of
ℝ^n, hence is homeomorphic to the product of the sphere and the unit interval;
(2) homeomorphisms at bounded distance from the identity are stable;
(3) homeomorphisms commuting with integral translations, the lifts from the torus, are stable;
(4) if every homeomorphism of ℝ^n is stable up to a linear isometry, then the annulus theorem holds for all of them.
The hypothesis of (4) is the stable homeomorphism theorem, due to Kirby in dimension at least 5 and to Quinn in dimension 4. It
is not proved here.
-/

namespace OMA.S_mo_273272

open Metric

/-- Stable homeomorphisms of `ℝ^n`: products of homeomorphisms which are the identity on some nonempty open set. -/
def Stable (n : ℕ) : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) :=
  Subgroup.closure {h | ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, h x = x}

/-- The region between the image of the unit ball and the sphere of radius `R`. -/
def region {n : ℕ} (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R \ h '' ball 0 1

/-- The conclusion of the annulus theorem for the ball `h (closedBall 0 1)`. -/
def AnnulusTheorem {n : ℕ} (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ R : ℝ, h '' closedBall 0 1 ⊆ ball 0 R →
    (∃ Φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      (∀ x ∈ closedBall 0 1, Φ x = h x) ∧ Φ '' (closedBall 0 2 \ ball 0 1) = region h R) ∧
    Nonempty (region h R ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Set.Icc (0 : ℝ) 1)

theorem main : ∀ n : ℕ,
    (∀ h ∈ Stable n, AnnulusTheorem h) ∧
    (∀ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), (∃ C : ℝ, ∀ x, dist (h x) x ≤ C) → h ∈ Stable n) ∧
    (∀ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      (∀ (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
        h (x + WithLp.toLp 2 fun i => (m i : ℝ)) = h x + WithLp.toLp 2 fun i => (m i : ℝ)) → h ∈ Stable n) ∧
    ((∀ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
        ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), h * A.toHomeomorph ∈ Stable n) →
      ∀ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), AnnulusTheorem h) := by
  sorry

end OMA.S_mo_273272
