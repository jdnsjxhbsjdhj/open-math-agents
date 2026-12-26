import Mathlib

/-!
# On a simple abelian variety each effective divisor with nonempty support has positive definite Hermitian form

Source: https://mathoverflow.net/questions/293223
Credit: @Kay0k1

The post asks whether the line bundle O(C) of an integral curve C on a simple abelian surface A over the complex numbers is big.  main
proves the positivity of its first Chern class, in the language of theta functions, and for each dimension.

Dictionary (Appell-Humbert).  A is the quotient of a complex vector space V by a lattice L.  A line bundle on A is given by a Hermitian
form H on V whose imaginary part is integral on L, and by a map chi from L to the unit circle.  Its sections are the holomorphic
functions f on V with f(v + l) = chi(l) exp(π H(v, l) + π H(l, l) / 2) f(v).  The section which defines C is not zero, and it has a
zero.  By the theorem of Lefschetz the line bundle is ample if and only if H is positive definite, and ample implies big.

A is simple if the only complex subspaces W of V which are spanned over the reals by W ∩ L are 0 and V.

Here H is linear in the first variable and conjugate linear in the second one, and L is the integral span of a real basis of V.
-/

namespace OMA.S_mo_293223

open Complex

/-- A Hermitian form, linear in the first variable. -/
structure HermitianForm (V : Type) [AddCommGroup V] [Module ℂ V] where
  toFun : V → V → ℂ
  add_left : ∀ u v w, toFun (u + v) w = toFun u w + toFun v w
  smul_left : ∀ (c : ℂ) v w, toFun (c • v) w = c * toFun v w
  conj_symm : ∀ v w, starRingEnd ℂ (toFun v w) = toFun w v

/-- The complex torus V/L is simple: there is no proper nonzero complex subspace spanned over the reals by lattice vectors. -/
def IsSimpleTorus {V : Type} [AddCommGroup V] [Module ℂ V] (L : Submodule ℤ V) : Prop :=
  ∀ W : Submodule ℂ V, (∀ w ∈ W, w ∈ Submodule.span ℝ {l : V | l ∈ L ∧ l ∈ W}) → W = ⊥ ∨ W = ⊤

/-- A theta function for the Hermitian form H and the map chi: a holomorphic section of the line bundle L(H, chi). -/
structure IsTheta {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (L : Submodule ℤ V) (H : HermitianForm V)
    (chi : V → ℂ) (f : V → ℂ) : Prop where
  holomorphic : Differentiable ℂ f
  unitary : ∀ l ∈ L, ‖chi l‖ = 1
  quasi_periodic : ∀ l ∈ L, ∀ v,
    f (v + l) = chi l * exp (Real.pi * H.toFun v l + Real.pi * H.toFun l l / 2) * f v

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (ι : Type) [Finite ι] (b : Module.Basis ι ℝ V),
      IsSimpleTorus (Submodule.span ℤ (Set.range b)) →
      ∀ H : HermitianForm V,
        (∀ l ∈ Submodule.span ℤ (Set.range b), ∀ m ∈ Submodule.span ℤ (Set.range b), ∃ n : ℤ, (H.toFun l m).im = n) →
        ∀ (chi f : V → ℂ), IsTheta (Submodule.span ℤ (Set.range b)) H chi f →
          (∃ v, f v ≠ 0) → (∃ v, f v = 0) →
          ∀ v, v ≠ 0 → 0 < (H.toFun v v).re ∧ (H.toFun v v).im = 0 := by
  sorry

end OMA.S_mo_293223
