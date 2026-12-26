import Mathlib

/- Homotopy types of complex algebraic varieties. First clause: the theorem of Deligne quoted in the question, every finite polyhedron is homotopy equivalent to an affine complex algebraic variety. Second clause: an obstruction for complete varieties that does not use H^2 and does not assume projectivity or smoothness, in the toric case. The Euler characteristic of the toric variety of a complete fan in R^n, computed orbit by orbit, is at least n + 1, while a triangulated sphere S^(2k) has Euler characteristic 2; so a complete toric variety of dimension at least two, possibly singular and nonprojective with H^2 = 0, never has the homotopy type of an even sphere. Arbitrary complete singular varieties are not covered. -/
namespace OMA.S_mo_176505

open MvPolynomial

/-- Geometric realization of a finite simplicial complex K with vertices 0, ..., N - 1. -/
def realization {N : ℕ} (K : Finset (Finset (Fin N))) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ s ∈ K, ∀ i, i ∉ s → x i = 0}

/-- Complex points of the affine variety defined by finitely many polynomials, with the classical
topology. -/
def variety {N : ℕ} (S : Finset (MvPolynomial (Fin N) ℂ)) : Set (Fin N → ℂ) :=
  {z | ∀ f ∈ S, eval z f = 0}

/-- Euler characteristic of a finite simplicial complex. -/
def simplicialEuler {N : ℕ} (K : Finset (Finset (Fin N))) : ℤ :=
  ∑ s ∈ K with s.Nonempty, (-1) ^ (s.card + 1)

/-- The boundary of the simplex with 2k + 2 vertices, a triangulation of the sphere of dimension 2k. -/
def evenSphere (k : ℕ) : Finset (Finset (Fin (2 * k + 2))) := Finset.univ.erase Finset.univ

/-- The face of a cone cut out by a linear form nonnegative on the cone. -/
def IsFace {n : ℕ} (tau sigma : PointedCone ℝ (Fin n → ℝ)) : Prop :=
  ∃ m : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ sigma, 0 ≤ m v) ∧ ∀ v, v ∈ tau ↔ v ∈ sigma ∧ m v = 0

/-- Complete rational polyhedral fans in R^n, the combinatorial data of complete toric varieties. -/
structure IsCompleteFan {n : ℕ} (F : Finset (PointedCone ℝ (Fin n → ℝ))) : Prop where
  rational : ∀ s ∈ F, ∃ S : Finset (Fin n → ℤ),
    s = Submodule.span _ ((fun (g : Fin n → ℤ) (i : Fin n) => (g i : ℝ)) '' (S : Set (Fin n → ℤ)))
  salient : ∀ s ∈ F, ∀ v ∈ s, -v ∈ s → v = 0
  faces : ∀ s ∈ F, ∀ t, IsFace t s → t ∈ F
  inter : ∀ s ∈ F, ∀ t ∈ F, IsFace (s ⊓ t) s
  complete : ∀ v, ∃ s ∈ F, v ∈ s

/-- Euler characteristic of the toric variety of a fan: the orbit of the cone s is a torus of dimension
n - dim s, whose Euler characteristic is 0 ^ (n - dim s). -/
noncomputable def toricEuler {n : ℕ} (F : Finset (PointedCone ℝ (Fin n → ℝ))) : ℤ :=
  ∑ s ∈ F, (0 : ℤ) ^ (n - Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin n → ℝ))))

theorem main :
    (∀ (N : ℕ) (K : Finset (Finset (Fin N))), ∃ S : Finset (MvPolynomial (Fin N) ℂ),
      Nonempty (ContinuousMap.HomotopyEquiv (realization K) (variety S))) ∧
    (∀ (n : ℕ) (F : Finset (PointedCone ℝ (Fin n → ℝ))), IsCompleteFan F →
      (n : ℤ) + 1 ≤ toricEuler F ∧
      (2 ≤ n → ∀ k : ℕ, simplicialEuler (evenSphere k) = 2 ∧
        toricEuler F ≠ simplicialEuler (evenSphere k))) := by
  sorry

end OMA.S_mo_176505
