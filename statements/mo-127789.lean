import Mathlib

/-!
Source: https://mathoverflow.net/questions/127789
Credit: @Kay0k1

Let X be a normal variety and S a normal prime divisor on X. Is K_X + S automatically Q-Cartier at
the codimension one points of S?

No. Over every field K of characteristic two with an element t transcendental over the prime
field (such algebraically closed K exist, this is the first claim), take the affine surface
  X : y² + T x y = x³ + T⁶     in affine space with coordinates T, x, y,
the weighted cone over the elliptic curve y² + x y = x³ + 1, and the curve
  S : x = t T², y = w T³       where w² + t w = t³ + 1,
which is the ruling over the point (t, w). Then X is normal, S is isomorphic to the affine line, and
S passes through the vertex T = x = y = 0. In the local ring of X at the vertex no single element
defines S, even set-theoretically. So no positive multiple of S is Cartier at the vertex, which
is a codimension one point of S. As X is a hypersurface, K_X is Cartier, hence K_X + S is not
Q-Cartier there.
-/

namespace OMA.S_mo_127789

open Polynomial

/-- The surface y² + T x y = x³ + T⁶, as a Weierstrass equation over K[T]. -/
noncomputable def surf (K : Type) [Field K] : WeierstrassCurve.Affine K[X] :=
  { a₁ := X, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := X ^ 6 }

/-- The coordinate ring K[T][x][y] / (y² + T x y - x³ - T⁶) of the surface. -/
abbrev R (K : Type) [Field K] : Type := AdjoinRoot (surf K).polynomial

/-- The coordinate functions T, x, y. -/
noncomputable def T (K : Type) [Field K] : R K := AdjoinRoot.mk _ (C (C X))
noncomputable def x (K : Type) [Field K] : R K := AdjoinRoot.mk _ (C X)
noncomputable def y (K : Type) [Field K] : R K := AdjoinRoot.mk _ X

/-- The ideal of the ruling x = t T², y = w T³. -/
noncomputable def ruling (K : Type) [Field K] (t w : K) : Ideal (R K) :=
  Ideal.span {x K - algebraMap K (R K) t * T K ^ 2, y K - algebraMap K (R K) w * T K ^ 3}

/-- The ideal of the vertex. -/
noncomputable def vertex (K : Type) [Field K] : Ideal (R K) := Ideal.span {T K, x K, y K}

theorem main :
    (∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : IsAlgClosed K) (t w : K),
      (∀ p : (ZMod 2)[X], p ≠ 0 → p.eval₂ (ZMod.castHom (dvd_refl 2) K) t ≠ 0) ∧
        w ^ 2 + t * w = t ^ 3 + 1) ∧
    ∀ (K : Type) [Field K] [CharP K 2] (t w : K),
      (∀ p : (ZMod 2)[X], p ≠ 0 → p.eval₂ (ZMod.castHom (dvd_refl 2) K) t ≠ 0) →
      w ^ 2 + t * w = t ^ 3 + 1 →
      y K ^ 2 + T K * x K * y K = x K ^ 3 + T K ^ 6 ∧
      IsDomain (R K) ∧ IsIntegrallyClosed (R K) ∧
      Nonempty ((R K ⧸ ruling K t w) ≃ₐ[K] K[X]) ∧
      ruling K t w ≤ vertex K ∧
      ∃ _ : (vertex K).IsMaximal, ∀ g : Localization.AtPrime (vertex K),
        (Ideal.span {g}).radical ≠
          (ruling K t w).map (algebraMap (R K) (Localization.AtPrime (vertex K))) := by
  sorry

end OMA.S_mo_127789
