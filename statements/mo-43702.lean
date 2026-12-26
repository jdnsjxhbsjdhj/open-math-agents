import Mathlib

/-!
# Integral Shafarevich-Tate set of `GL_n(O_{\bar{K}})` (MO 43702)

For a number field `K`, fixed algebraic closure `\bar{K}`, absolute Galois group `G_K`,
ring of integers `O_{\bar{K}}` of `\bar{K}`, and finite primes `p` of `O_K` with completions
`K_p` and integral closures `O_{\bar{K}_p}` of `O_{K_p}` in `\bar{K}_p`, the integral
Shafarevich-Tate set is
`III^{int}(GL_n) = ker (H^1(G_K, GL_n(O_{\bar{K}})) → ∏_p H^1(G_{K_p}, GL_n(O_{\bar{K}_p})))`.

For `n = 2` (and every `n ≥ 1`), the determinant map induces a bijection
`III^{int}(GL_n) ≃ III^{int}(GL_1)`, and `III^{int}(GL_1)` is isomorphic as an abelian group
to the ideal class group `Cl(K)`, so `III^{int}(GL_n)` is in canonical bijection with `Cl(K)`.
-/

namespace OMA.S_mo_43702

open NumberField IsDedekindDomain

noncomputable section

/-- The ring of integers `O_{\bar{K}}` of the algebraic closure `\bar{K}` of a number field `K`. -/
abbrev GlobalIntegers (K : Type) [Field K] [NumberField K] :
    Subalgebra ℤ (AlgebraicClosure K) :=
  integralClosure ℤ (AlgebraicClosure K)

/-- The ring of integers `O_{\bar{K}_p}` of the algebraic closure `\bar{K}_p` of `K_p`, defined
as the integral closure of the valuation ring `O_{K_p}` in `\bar{K}_p`. -/
abbrev LocalIntegers (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Subalgebra (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K)) :=
  integralClosure (v.adicCompletionIntegers K) (AlgebraicClosure (v.adicCompletion K))

/-- Restriction of a Galois automorphism of `\bar{F}/F` to the integral closure of a base ring `A`
in `\bar{F}`. -/
def restrictGal {A F : Type} [CommRing A] [Field F] [Algebra A F]
    (σ : Gal(AlgebraicClosure F/F)) :
    integralClosure A (AlgebraicClosure F) →+* integralClosure A (AlgebraicClosure F) where
  toFun x := ⟨σ x.1, x.2.map (σ.toAlgHom.restrictScalars A)⟩
  map_one' := Subtype.ext σ.map_one
  map_mul' x y := Subtype.ext (σ.map_mul x.1 y.1)
  map_zero' := Subtype.ext σ.map_zero
  map_add' x y := Subtype.ext (σ.map_add x.1 y.1)

/-- Action of a Galois automorphism on `GL_n(O_{\bar{F}})` entrywise. -/
def galActGL {A F : Type} [CommRing A] [Field F] [Algebra A F] (n : ℕ)
    (σ : Gal(AlgebraicClosure F/F)) :
    GL (Fin n) (integralClosure A (AlgebraicClosure F)) →*
      GL (Fin n) (integralClosure A (AlgebraicClosure F)) :=
  Matrix.GeneralLinearGroup.map (restrictGal (A := A) (F := F) σ)

/-- Ring homomorphism `O_{\bar{K}} →+* O_{\bar{K}_p}` induced by a `K`-algebra embedding
`ι : \bar{K} →ₐ[K] \bar{K}_p`. -/
def embedIntegers (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) :
    GlobalIntegers K →+* LocalIntegers K v where
  toFun x :=
    ⟨ι x.1,
      IsIntegral.tower_top (R := ℤ) (A := v.adicCompletionIntegers K)
        (x.2.map (ι.restrictScalars ℤ))⟩
  map_one' := Subtype.ext ι.map_one
  map_mul' x y := Subtype.ext (ι.map_mul x.1 y.1)
  map_zero' := Subtype.ext ι.map_zero
  map_add' x y := Subtype.ext (ι.map_add x.1 y.1)

/-- A continuous 1-cocycle `G_K → GL_n(O_{\bar{K}})` with respect to the Krull topology on `G_K`
and the discrete topology on `GL_n(O_{\bar{K}})`. -/
structure ContinuousCocycle (K : Type) [Field K] [NumberField K] (n : ℕ) where
  /-- Underlying function on the absolute Galois group `G_K`. -/
  toFun : Gal(AlgebraicClosure K/K) → GL (Fin n) (GlobalIntegers K)
  /-- 1-cocycle identity `c(σ τ) = c(σ) · σ(c(τ))`. -/
  cocycle' : ∀ σ τ, toFun (σ * τ) = toFun σ * galActGL (A := ℤ) (F := K) n σ (toFun τ)
  /-- Continuity from the Krull topology to the discrete topology. -/
  continuous' : @Continuous _ _ (krullTopology K (AlgebraicClosure K)) ⊥ toFun

/-- Cohomologous 1-cocycles in `Z^1(G_K, GL_n(O_{\bar{K}}))`. -/
def Cohomologous (K : Type) [Field K] [NumberField K] (n : ℕ)
    (c₁ c₂ : ContinuousCocycle K n) : Prop :=
  ∃ U : GL (Fin n) (GlobalIntegers K),
    ∀ σ, c₂.toFun σ = U⁻¹ * c₁.toFun σ * galActGL (A := ℤ) (F := K) n σ U

/-- The pointed set `H^1(G_K, GL_n(O_{\bar{K}}))` of continuous 1-cocycles modulo
cohomologousness. -/
def H1 (K : Type) [Field K] [NumberField K] (n : ℕ) : Type :=
  Quot (Cohomologous K n)

/-- Local triviality of a global 1-cocycle `c` in `H^1(G_{K_p}, GL_n(O_{\bar{K}_p}))` at a
finite prime `v` of `O_K` (independent of the choice of embedding `ι : \bar{K} ↪ \bar{K}_p`). -/
def LocallyTrivialAt (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ) (c : ContinuousCocycle K n) : Prop :=
  ∀ ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K),
    ∃ U : GL (Fin n) (LocalIntegers K v),
      ∀ (τ : Gal(AlgebraicClosure (v.adicCompletion K)/v.adicCompletion K))
        (σ : Gal(AlgebraicClosure K/K)),
        (∀ x, ι (σ x) = τ (ι x)) →
          Matrix.GeneralLinearGroup.map (embedIntegers K v ι) (c.toFun σ) =
            U⁻¹ * galActGL (A := v.adicCompletionIntegers K) (F := v.adicCompletion K) n τ U

/-- The integral Shafarevich-Tate set
`III^{int}(GL_n) = ker(H^1(G_K, GL_n(O_{\bar{K}})) → ∏_p H^1(G_{K_p}, GL_n(O_{\bar{K}_p})))`. -/
def IntegralSha (K : Type) [Field K] [NumberField K] (n : ℕ) : Type :=
  { x : H1 K n //
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ContinuousCocycle K n),
      Quot.mk (Cohomologous K n) c = x → LocallyTrivialAt K v n c }

/-- Trivial (basepoint) cocycle in `Z^1(G_K, GL_n(O_{\bar{K}}))`. -/
def trivialCocycle (K : Type) [Field K] [NumberField K] (n : ℕ) : ContinuousCocycle K n where
  toFun _ := 1
  cocycle' _ _ := Eq.symm (Eq.trans (congrArg (1 * ·) (map_one _)) (mul_one 1))
  continuous' := @continuous_const _ _ (krullTopology K (AlgebraicClosure K)) ⊥ 1

/-- Complete determination of the integral Shafarevich-Tate set `III^{int}(GL_n)` for every
number field `K` and every `n ≥ 1` (in particular `n = 2`): there are canonical bijections
`e : III^{int}(GL_n) ≃ Cl(K)` and `e₁ : III^{int}(GL_1) ≃ Cl(K)` sending the trivial class to `1`
such that `e` factors through the determinant map `det : III^{int}(GL_n) → III^{int}(GL_1)`
and `e₁` is a group isomorphism for pointwise multiplication in `GL_1(O_{\bar{K}})`. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
      ∃ (e : IntegralSha K n ≃ ClassGroup (𝓞 K))
        (e₁ : IntegralSha K 1 ≃ ClassGroup (𝓞 K)),
        (∀ x : IntegralSha K n,
          x.1 = Quot.mk (Cohomologous K n) (trivialCocycle K n) → e x = 1) ∧
        (∀ (x : IntegralSha K n) (y : IntegralSha K 1)
          (c : ContinuousCocycle K n) (c₁ : ContinuousCocycle K 1),
          Quot.mk (Cohomologous K n) c = x.1 →
          Quot.mk (Cohomologous K 1) c₁ = y.1 →
          (∀ σ, Matrix.GeneralLinearGroup.det (c₁.toFun σ) =
            Matrix.GeneralLinearGroup.det (c.toFun σ)) →
          e x = e₁ y) ∧
        (∀ (x y z : IntegralSha K 1) (c₁ c₂ c₃ : ContinuousCocycle K 1),
          Quot.mk (Cohomologous K 1) c₁ = x.1 →
          Quot.mk (Cohomologous K 1) c₂ = y.1 →
          Quot.mk (Cohomologous K 1) c₃ = z.1 →
          (∀ σ, c₃.toFun σ = c₁.toFun σ * c₂.toFun σ) →
          e₁ z = e₁ x * e₁ y) := by
  sorry

end

end OMA.S_mo_43702
