import Mathlib

/-!
# Countability of K_0(Var_k) and non-surjectivity of base change from a countable subfield (MO 322937)

Source: https://mathoverflow.net/questions/322937
Claim lives in: comment [0] on the question ("I think the field is countable (or finite) if and
only if the Grothendieck ring is countable."), the answer ("Let k be the algebraic closure of
Q(x_1, x_2, ...) ... We have a homomorphism e : K_0(V_k) -> K_0(V_C) given by sending [X] to
[X otimes C]. This is seen to be surjective because any complex variety can be defined over a
finitely generated field, and therefore over k."), and comment [3] on the answer ("I don't think
this will work, because each complex variety is defined over a different finitely generated field,
and they won't all be contained in the image of k.").

Conventions mapped to Mathlib:
- Finite-type `k`-schemes are schemes `X : AlgebraicGeometry.Scheme.{u}` equipped with
  `[CompactSpace X]` and a morphism `f : X ⟶ Spec (CommRingCat.of k)` with
  `[AlgebraicGeometry.LocallyOfFiniteType f]`.
- An affine finite-presentation `k`-algebra is indexed by
  `AffPres k := Σ n : ℕ, Finset (MvPolynomial (Fin n) k)`, with ring
  `affRing p := CommRingCat.of (MvPolynomial (Fin p.1) k ⧸ Ideal.span (p.2 : Set _))`.
- The Grothendieck group `K_0(Var_k)` is axiomatized universally as any `AddCommGroup G : Type v`
  with a class assignment `cls` on finite-type `k`-schemes that respects `k`-isomorphism, vanishes
  on empty schemes, obeys the scissor relation `[X] = [U] + [Z]` for every affine open `U` and
  closed immersion `i : Z ⟶ X` with `Set.range i = (U : Set X)ᶜ`, and generates `G` additively.
- The four-times-punctured affine line over `ℂ` is
  `punctP1 λ := Localization.Away (X * (X - 1) * (X - C λ) : Polynomial ℂ)` for `λ ∈ ℂ \ {0, 1}`.

Statement:
For any universes `u, v`:
1. **Countability of `K_0(Var_k)` for countable/finite fields (comment [0], forward direction):**
   For every countable field `k : Type u` and every `AddCommGroup G : Type v` satisfying the
   universal scissor presentation of `K_0(Var_k)` above, `Countable G`.
2. **Non-surjectivity of base change from any countable subfield of `ℂ` (comment [3] refuting
   the answer's surjectivity claim):**
   - For every `λ, μ ∈ ℂ \ {0, 1}`, the set `{λ ∈ ℂ \ {0, 1} | Nonempty (punctP1 λ ≃ₐ[ℂ] punctP1 μ)}`
     is finite (indeed bounded by cross-ratios of the four punctures `{0, 1, μ, ∞}`).
   - Consequently, there is no countable family of `ℂ`-algebras realizing every `punctP1 λ`
     (`λ ∈ ℂ \ {0, 1}`) up to `ℂ`-algebra isomorphism.
   - In particular, for every countable field `k : Type u` and every ring homomorphism
     `φ : k →+* ℂ`, there exists `λ ∈ ℂ \ {0, 1}` such that `punctP1 λ` is not isomorphic as a
     `ℂ`-algebra to `TensorProduct k ℂ (MvPolynomial (Fin p.1) k ⧸ Ideal.span (p.2 : Set _))`
     for any `p : AffPres k`.

What is not stated:
This proves the forward direction `Countable k → Countable K_0(Var_k)` of comment [0] (for any
quasi-compact locally-of-finite-type `k`-schemes, separated or not) and rigorously refutes the
answer's surjectivity step on isomorphism classes of finite-type `ℂ`-schemes via `𝔸¹_ℂ \ {0, 1, λ}`
(comment [3]). It does not prove the reverse direction `Countable K_0(Var_ℂ) → False` (which uses
weak factorization / Bittner's presentation) or solve the inverse problem for `K_0(Var_k)`.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_322937

open CategoryTheory

abbrev AffPres (k : Type u) [CommRing k] : Type u :=
  Σ n : ℕ, Finset (MvPolynomial (Fin n) k)

abbrev affAlg {k : Type u} [CommRing k] (p : AffPres k) : Type u :=
  MvPolynomial (Fin p.1) k ⧸ Ideal.span (p.2 : Set (MvPolynomial (Fin p.1) k))

noncomputable abbrev punctP1 (lam : ℂ) : Type :=
  Localization.Away
    (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C lam) : Polynomial ℂ)

theorem main : (∀ (k : Type u) [Field k] [Countable k] (G : Type v) [AddCommGroup G] (cls : ∀ (X : AlgebraicGeometry.Scheme.{u}) (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)), CompactSpace X → AlgebraicGeometry.LocallyOfFiniteType f → G), (∀ X₁ f₁ hX₁ hL₁ X₂ f₂ hX₂ hL₂ (e : X₁ ≅ X₂), e.hom ≫ f₂ = f₁ → cls X₁ f₁ hX₁ hL₁ = cls X₂ f₂ hX₂ hL₂) → (∀ (X : AlgebraicGeometry.Scheme.{u}) f hX hL, IsEmpty X → cls X f hX hL = 0) → (∀ X f hX hL (U : X.Opens) (hU : AlgebraicGeometry.IsAffineOpen U) (Z : AlgebraicGeometry.Scheme.{u}) (i : Z ⟶ X) (hi : AlgebraicGeometry.IsClosedImmersion i), Set.range i = (U : Set X)ᶜ → ∀ (hZ : CompactSpace Z) (hZL : AlgebraicGeometry.LocallyOfFiniteType (i ≫ f)), cls X f hX hL = cls U (U.ι ≫ f) (isCompact_iff_compactSpace.mp hU.isCompact) (by let := hL; infer_instance) + cls Z (i ≫ f) hZ hZL) → AddSubgroup.closure { g : G | ∃ X f hX hL, cls X f hX hL = g } = ⊤ → Countable G) ∧ (∀ mu : ℂ, mu ≠ 0 → mu ≠ 1 → Set.Finite { lam : ℂ | lam ≠ 0 ∧ lam ≠ 1 ∧ Nonempty (punctP1 lam ≃ₐ[ℂ] punctP1 mu) }) ∧ (∀ (k : Type u) [Field k] [Countable k] (φ : k →+* ℂ), ∃ lam : ℂ, lam ≠ 0 ∧ lam ≠ 1 ∧ ∀ p : AffPres k, letI : Algebra k ℂ := φ.toAlgebra; ¬ Nonempty (punctP1 lam ≃ₐ[ℂ] TensorProduct k ℂ (affAlg p))) := by sorry

end OMA.S_mo_322937
