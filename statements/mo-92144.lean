import Mathlib

/-!
# The equivariant derived category of a point and the quadratic relation of the Hecke algebra

Source: https://mathoverflow.net/questions/92144

The post asks for applications of the equivariant derived category to representation theory, and whether there are
applications of the description of the equivariant derived category of a point by Bernstein and Lunts. The main example is
the categorification of the Hecke algebra by B-equivariant sheaves on the flag variety G/B, the setting of Kazhdan-Lusztig
theory. This file treats a simple reflection s, with minimal parabolic P.

By the description of Bernstein and Lunts, equivariant complexes on a point are given by modules over the equivariant
cohomology ring of the point. For B this is a polynomial ring R (the functions on the Lie algebra of the torus), for
P it is the ring of invariants `Inv s` in R. Restriction from P to B is extension of scalars from `Inv s` to R, and
the B-equivariant cohomology of the projective line P/B is `Bs s`, the R-bimodule R tensor R over `Inv s`. Convolution of
equivariant sheaves corresponds to the tensor product of bimodules over R, so the convolution of `Bs s` with itself is
`BsBs s`, that is R tensor R tensor R over `Inv s`.

`IsRefl s α` collects what is used about the reflection s with root α. `main` states:
1. R is free over `Inv s` with basis 1, α.
2. (Localization to the two fixed points of P/B.) `Bs s` is the ring of pairs (f, g) in R with f - g divisible by α, by the
   map that sends a ⊗ b to (a b, a s(b)).
3. (Quadratic relation.) `BsBs s` is isomorphic to the sum of two copies of `Bs s`, compatibly with multiplication by R on
   the left and on the right. This is the relation (C_s)^2 = (v + 1/v) C_s of the Hecke algebra, up to the grading.
4. The hypotheses hold for the general linear group: R is the polynomial ring in n variables over a field with 2 ≠ 0, s
   exchanges the variables i and j, and α is the difference of the two variables.
-/

namespace OMA.S_mo_92144

open scoped TensorProduct

/-- The subring of invariants of `s`. -/
def Inv {R : Type} [CommRing R] (s : R ≃+* R) : Subring R := RingHom.eqLocus (s : R →+* R) (RingHom.id R)

/-- `s` is a reflection with root `α`. -/
structure IsRefl {R : Type} [CommRing R] (s : R ≃+* R) (α : R) : Prop where
  invol : ∀ f, s (s f) = f
  neg : s α = -α
  reg : ∀ f, α * f = 0 → f = 0
  dvd : ∀ f, α ∣ f - s f
  two : IsUnit (2 : R)

/-- The bimodule of the simple reflection. The left and right actions of `R` are multiplication by `a ⊗ 1` and `1 ⊗ b`. -/
abbrev Bs {R : Type} [CommRing R] (s : R ≃+* R) : Type := R ⊗[Inv s] R

/-- The tensor product over `R` of the bimodule of the simple reflection with itself. -/
abbrev BsBs {R : Type} [CommRing R] (s : R ≃+* R) : Type := R ⊗[Inv s] (R ⊗[Inv s] R)

theorem main :
    (∀ (R : Type) [CommRing R] (s : R ≃+* R) (α : R), IsRefl s α →
      -- 1. a free module of rank two over the invariants
      (∀ f : R, ∃! p : Inv s × Inv s, f = p.1 + p.2 * α) ∧
      -- 2. localization
      (∃ ρ : Bs s →+* R × R, (∀ a b : R, ρ (a ⊗ₜ b) = (a * b, a * s b)) ∧ Function.Injective ρ ∧
        ∀ p : R × R, p ∈ Set.range ρ ↔ α ∣ p.1 - p.2) ∧
      -- 3. the quadratic relation
      (∃ e : BsBs s ≃+ Bs s × Bs s, ∀ (a b : R) (x : BsBs s),
        e ((a ⊗ₜ (1 ⊗ₜ b)) * x) = ((a ⊗ₜ b) * (e x).1, (a ⊗ₜ b) * (e x).2))) ∧
    -- 4. the general linear group
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (n : ℕ) (i j : Fin n), i ≠ j →
      IsRefl (MvPolynomial.renameEquiv K (Equiv.swap i j)).toRingEquiv (MvPolynomial.X i - MvPolynomial.X j)) := by
  sorry

end OMA.S_mo_92144
