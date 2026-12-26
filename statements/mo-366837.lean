import Mathlib

/-!
# Foliations of 3-manifolds by circles: the return map

Source: https://mathoverflow.net/questions/366837
Credit: @Kay0k1

Epstein's theorem says that a compact 3-manifold foliated by circles is a Seifert fibered space.  The
post asks for alternative proofs.  A proof has two parts, which are visible on a small disc transversal
to a leaf.  The return map `h` of the disc has only periodic points, since all leaves are closed.
* (I) The periods of `h` are locally bounded.
* (II) If they are, then the foliation is near the leaf a standard fibered solid torus.

The theorem gives short proofs of (II), of (I) outside a closed set without interior points, and of (I)
in codimension one.

(1) Let `f` be a homeomorphism of a Hausdorff Baire space such that every point is periodic.  Then the
    set of points near which some power `f^N`, `N > 0`, is the identity is open, dense and invariant.
(2) Let `h` be a map of class `C^r`, `r ≥ 1`, defined near its fixed point `0`, with `h^n = id` near `0`.
    Then its derivative `L` at `0` satisfies `L^n = 1`, and in suitable `C^r` coordinates `φ` near `0`
    the map `h` is the linear map `L`.
(3) A real `2 × 2` matrix `L` with `L^n = 1` and positive determinant is conjugate to the rotation
    given by a complex number `z` with `z^n = 1`.
    With (2), an orientation preserving return map `h` with `h^n = id` near `0` is a rotation of
    finite order in suitable coordinates, and this is the return map of a standard fibered solid torus.
(4) A homeomorphism `f` of `ℝ` such that every point is periodic satisfies `f ∘ f = id`.

Caveat: the difficult step of Epstein's proof is not proved here, namely that for a compact 3-manifold
the closed set left out in (1) is empty.  So this is not a complete proof of his theorem.  The passage
from the return map to the foliation is described in this comment and not formalized.
-/

namespace OMA.S_mo_366837

open Filter Topology

/-- The points near which some positive power of `f` is the identity. -/
def boundedSet {X : Type*} [TopologicalSpace X] (f : X → X) : Set X :=
  {x | ∃ N : ℕ, 0 < N ∧ ∀ᶠ y in 𝓝 x, f^[N] y = y}

/-- The rotation (with scaling) given by a complex number. -/
def rot (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![z.re, -z.im; z.im, z.re]

theorem main :
    -- (1) the periods are locally bounded on an open dense set
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [BaireSpace X] (f : X ≃ₜ X),
      (∀ x, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) →
        IsOpen (boundedSet f) ∧ Dense (boundedSet f) ∧ f ⁻¹' boundedSet f = boundedSet f) ∧
    -- (2) germs of finite order are linear in suitable coordinates
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (r : WithTop ℕ∞)
      (h : E → E) (n : ℕ), 1 ≤ r → 0 < n → ContDiffAt ℝ r h 0 → h 0 = 0 →
      (∀ᶠ x in 𝓝 0, h^[n] x = x) →
        (fderiv ℝ h 0) ^ n = 1 ∧
        ∃ φ : OpenPartialHomeomorph E E, 0 ∈ φ.source ∧ φ 0 = 0 ∧
          ContDiffAt ℝ r φ 0 ∧ ContDiffAt ℝ r φ.symm 0 ∧
          HasFDerivAt φ (ContinuousLinearMap.id ℝ E) 0 ∧
          ∀ᶠ x in 𝓝 0, φ (h x) = fderiv ℝ h 0 (φ x)) ∧
    -- (3) linear maps of finite order in dimension two
    (∀ (L : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ), 0 < n → L ^ n = 1 → 0 < L.det →
      ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ), Q.det ≠ 0 ∧ z ^ n = 1 ∧ L * Q = Q * rot z) ∧
    -- (4) codimension one
    (∀ f : ℝ ≃ₜ ℝ, (∀ x, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) → ∀ x, f (f x) = x) := by
  sorry

end OMA.S_mo_366837
