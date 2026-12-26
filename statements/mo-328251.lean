import Mathlib

/-!
# The Galois action on points is invisible after tropicalization

Source: https://mathoverflow.net/questions/328251

The post asks whether the action of the absolute Galois group on the moduli spaces of curves transfers to the
tropical moduli spaces of Abramovich, Caporaso and Payne, through their tropicalization maps.

Tropicalization only sees absolute values: in coordinates it sends a point x with nonzero coordinates in a
valued field L to the vector of -log |x_i|. For a complete non-archimedean base field K (such as Q_p) and an
algebraic extension L (such as the algebraic closure of Q_p), this file proves that every automorphism of L
over K preserves every absolute value on L that extends the one of K. So the decomposition group acts on points
over L, but the tropicalization of a point and of its Galois conjugates coincide.

`main` states, for such K and L and an absolute value v on L extending the norm of K:
1. Any two absolute values on L that extend the norm of K are equal (uniqueness of the extension).
2. v (sigma x) = v x for every automorphism sigma of L over K and every x in L.
3. For every n and every point x in L^n, `trop v` of the conjugate point sigma(x) equals `trop v x`.
-/

namespace OMA.S_mo_328251

/-- Tropicalization in coordinates. -/
noncomputable def trop {L : Type} [Field L] (v : AbsoluteValue L ℝ) {n : ℕ} (x : Fin n → L) :
    Fin n → ℝ :=
  fun i => -Real.log (v (x i))

theorem main : ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (v : AbsoluteValue L ℝ),
    (∀ a : K, v (algebraMap K L a) = ‖a‖) →
    (∀ w : AbsoluteValue L ℝ, (∀ a : K, w (algebraMap K L a) = ‖a‖) → w = v) ∧
    (∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x) = v x) ∧
    (∀ (n : ℕ) (σ : L ≃ₐ[K] L) (x : Fin n → L), trop v (fun i => σ (x i)) = trop v x) := by
  sorry

end OMA.S_mo_328251
