import Mathlib

/-!
# Non-properness of X -> Spec Gamma(O_X) and failure of finite generation of H^i (MO 90011)

Source: https://mathoverflow.net/questions/90011
Claim lives in: the question body ("Suppose that X is a quasi-projective variety over a field k
and that we further know that for every coherent sheaf F, H^i(X, F) is finitely generated over
Gamma(O_X). Is there an example where the induced morphism X -> Spec Gamma(O_X) is not proper?"),
comment [0] ("Consider the relative compactification bar X of X over Spec Gamma(O_X). If bar X != X
then most probably it would be easy to produce a coherent sheaf with non finitely generated
cohomology group."), and the answer ("if your variety is not proper, then valuative criterion gives
you non-complete curves and you can deal with them directly").

Conventions mapped to Mathlib:
- Affine 2-space over a field `k : Type u` is `A2 k := Spec (CommRingCat.of (MvPolynomial (Fin 2) k))`.
- The punctured plane `𝔸²_k \ {0}` is the open subscheme
  `punctA2 k := PrimeSpectrum.basicOpen (X 0) ⊔ PrimeSpectrum.basicOpen (X 1)` of `A2 k`,
  with inclusion `(punctA2 k).ι : (punctA2 k : Scheme.{u}) ⟶ A2 k` and canonical map
  `(punctA2 k).toSpecΓ : (punctA2 k : Scheme.{u}) ⟶ Spec Γ(A2 k, punctA2 k)`.
- Letting `R := MvPolynomial (Fin 2) k`, `A0 := Localization.Away (X 0 : R)`,
  `A1 := Localization.Away (X 1 : R)`, and `A01 := Localization.Away (X 0 * X 1 : R)`, the
  two-open Čech complex for `O_{𝔸²_k \ {0}}` has `H⁰ = ker(A0 × A1 → A01)` and
  `H¹ = A01 ⧸ (range(A0 → A01) ⊔ range(A1 → A01))` as `R`-modules.

Statement:
For any universe `u`:
1. **The punctured plane `X = 𝔸²_k \ {0}` over any field `k : Type u`:**
   - The inclusion `(punctA2 k).ι : X ⟶ A2 k` is not proper (in fact not closed: its image misses
     the origin `(X 0, X 1)` while containing the generic point `(0)`).
   - **Hartogs' lemma:** the restriction map `R →+* Γ(A2 k, punctA2 k)` is bijective (so
     `Spec Γ(O_X) ≅ 𝔸²_k` and `X.toSpecΓ : X ⟶ Spec Γ(A2 k, punctA2 k)` is likewise not proper).
   - **Čech `H⁰` is finitely generated while `H¹` is not:** the Čech `H⁰` kernel
     `{ (a, b) : A0 × A1 | loc a = loc b }` is isomorphic as an `R`-module to `R` (hence
     `Module.Finite R _`), whereas the Čech `H¹` quotient
     `A01 ⧸ (range(A0 → A01) ⊔ range(A1 → A01))` is **not** finitely generated over `R`
     (so finite generation of `H¹` detects non-properness here, while `H⁰` alone does not).
2. **Non-complete curve obstructions (valuative-criterion mechanism from the answer):**
   - For every field `k : Type u`, `Polynomial k` (global sections of `𝔸¹_k`) is not a finitely
     generated `k`-module.
   - For every integral domain `S : Type u` and every nonzero non-unit `f : S`,
     `Localization.Away f` (global sections of the non-proper distinguished open `D(f) ⊊ Spec S`)
     is not a finitely generated `S`-module, and the open immersion
     `Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f)))` is not proper.

What is not stated:
This proves the `X = 𝔸²_k \ {0}` phenomenon (Hartogs `Γ(O_X) ≅ k[x, y]`, non-properness of
`X.toSpecΓ`, finite generation of `H⁰` vs non-finite generation of Čech `H¹`) and the general
non-complete curve/punctured-affine obstructions (`𝔸¹_k` and `D(f) ⊊ Spec S`). It does not prove
the general theorem for arbitrary quasi-projective varieties `X` over `k` that finite generation
of all `H^i(X, F)` over `Γ(O_X)` implies properness of `X → Spec Γ(O_X)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_90011

open AlgebraicGeometry CategoryTheory

noncomputable abbrev poly2 (k : Type u) [Field k] : Type u := MvPolynomial (Fin 2) k

noncomputable abbrev locX (k : Type u) [Field k] : Type u :=
  Localization.Away (MvPolynomial.X 0 : poly2 k)

noncomputable abbrev locY (k : Type u) [Field k] : Type u :=
  Localization.Away (MvPolynomial.X 1 : poly2 k)

noncomputable abbrev locXY (k : Type u) [Field k] : Type u :=
  Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : poly2 k)

noncomputable def mapXtoXY (k : Type u) [Field k] : locX k →ₐ[poly2 k] locXY k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (MvPolynomial.X 0 : poly2 k)) (S := locX k)
    (f := Algebra.ofId (poly2 k) (locXY k))
    (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      change IsUnit (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0 ^ n))
      rw [map_pow]
      have hxy : IsUnit (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
        IsLocalization.map_units (locXY k) ⟨_, Submonoid.mem_powers _⟩
      rw [map_mul] at hxy
      exact (isUnit_of_mul_isUnit_left hxy).pow n)

noncomputable def mapYtoXY (k : Type u) [Field k] : locY k →ₐ[poly2 k] locXY k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (MvPolynomial.X 1 : poly2 k)) (S := locY k)
    (f := Algebra.ofId (poly2 k) (locXY k))
    (by
      rintro ⟨_, ⟨n, rfl⟩⟩
      change IsUnit (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 1 ^ n))
      rw [map_pow]
      have hxy : IsUnit (algebraMap (poly2 k) (locXY k) (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
        IsLocalization.map_units (locXY k) ⟨_, Submonoid.mem_powers _⟩
      rw [map_mul] at hxy
      exact (isUnit_of_mul_isUnit_right hxy).pow n)

noncomputable abbrev A2 (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (poly2 k))

noncomputable def punctA2 (k : Type u) [Field k] : (A2 k).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X 0 : poly2 k) ⊔
    PrimeSpectrum.basicOpen (MvPolynomial.X 1 : poly2 k)

noncomputable def resToPunctA2 (k : Type u) [Field k] :
    CommRingCat.of (poly2 k) ⟶ Γ(A2 k, punctA2 k) :=
  (Scheme.ΓSpecIso (CommRingCat.of (poly2 k))).inv ≫
    (A2 k).presheaf.map (homOfLE le_top).op

noncomputable def cechH0 (k : Type u) [Field k] : Submodule (poly2 k) (locX k × locY k) :=
  LinearMap.ker ((mapXtoXY k).toLinearMap.comp (LinearMap.fst (poly2 k) (locX k) (locY k)) -
    (mapYtoXY k).toLinearMap.comp (LinearMap.snd (poly2 k) (locX k) (locY k)))

theorem main : (∀ (k : Type u) [Field k], ¬ AlgebraicGeometry.IsProper (punctA2 k).ι ∧ Function.Bijective (resToPunctA2 k).hom ∧ ¬ AlgebraicGeometry.IsProper (punctA2 k).toSpecΓ ∧ Module.Finite (poly2 k) (cechH0 k) ∧ ¬ Module.Finite (poly2 k) (locXY k ⧸ ((mapXtoXY k).toLinearMap.range ⊔ (mapYtoXY k).toLinearMap.range))) ∧ (∀ (k : Type u) [Field k], ¬ Module.Finite k (Polynomial k)) ∧ (∀ (S : Type u) [CommRing S] [IsDomain S] (f : S), f ≠ 0 → ¬ IsUnit f → ¬ Module.Finite S (Localization.Away f) ∧ ¬ AlgebraicGeometry.IsProper (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away f))))) := by sorry

end OMA.S_mo_90011
