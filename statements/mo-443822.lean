import Mathlib

/-!
# Local structure theorem for smooth morphisms of schemes (Stacks Tag 039P, MO 443822)

Source: https://mathoverflow.net/questions/443822
Claim lives in: the question body ("Let φ: X → Y be a smooth morphism of schemes. There is a
well-known local structure theorem: Zariski locally φ is given by the composition of an etale
morphism and an affine space (see https://stacks.math.columbia.edu/tag/039P).").

Conventions mapped to Mathlib:
- Smooth morphisms of schemes use `AlgebraicGeometry.Smooth`.
- Etale morphisms of schemes use `AlgebraicGeometry.Etale`.
- Standard smooth and étale algebras use `Algebra.IsStandardSmooth` and `Algebra.Etale`.
- Relative affine space `𝔸^n_U` over an affine open `U` of `Y` is represented as
  `Spec (CommRingCat.of (MvPolynomial (Fin n) Γ(Y, U)))` with projection
  `Spec.map (CommRingCat.ofHom MvPolynomial.C) : Spec Γ(Y, U)[x₁, ..., xₙ] ⟶ Spec Γ(Y, U)`.

Statement:
For any universe `u`:
1. **Algebraic local structure (standard smooth factors as polynomial followed by étale):**
   For any `R, S : Type u` with `[CommRing R] [CommRing S] [Algebra R S]` and
   `[Algebra.IsStandardSmooth R S]`, there exist `n : ℕ` and an algebra structure
   `Algebra (MvPolynomial (Fin n) R) S` making `IsScalarTower R (MvPolynomial (Fin n) R) S` such
   that `Algebra.Etale (MvPolynomial (Fin n) R) S`.
2. **Scheme-level local structure (Stacks Tag 039P):**
   For any `X, Y : Scheme.{u}`, any smooth morphism `f : X ⟶ Y`, and any point `x : X`, there
   exist an affine open `U : Y.Opens`, an affine open `V : X.Opens` containing `x`, a proof
   `hU : IsAffineOpen U`, a natural number `n : ℕ`, and an étale morphism
   `g : V.toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) Γ(Y, U)))` such that
   `V.ι ≫ f = g ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hU.isoSpec.inv ≫ U.ι`.
   (That is, `f` restricted to the open neighborhood `V` of `x` factors through an affine open `U`
   as an étale morphism `V → 𝔸^n_U` followed by the standard affine-space projection `𝔸^n_U → U`.)

What is not stated:
This formalizes the cited scheme-level theorem (Stacks Tag 039P). It does not formalize
algebraic stacks or answer the open-ended question about a stack-theoretic generalization.

Credit: @yhay81
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_443822

theorem main : (∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsStandardSmooth R S], ∃ (n : ℕ) (_ : Algebra (MvPolynomial (Fin n) R) S), IsScalarTower R (MvPolynomial (Fin n) R) S ∧ Algebra.Etale (MvPolynomial (Fin n) R) S) ∧ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X), ∃ (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (n : ℕ) (g : V.toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) Γ(Y, U)))), Etale g ∧ V.ι ≫ f = g ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hU.isoSpec.inv ≫ U.ι) := by sorry

end OMA.S_mo_443822