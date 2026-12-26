import Mathlib

/-!
# Formal smoothness and the cotangent complex

Source: https://mathoverflow.net/questions/371263

If `k` is a field and `A` is a formally smooth `k`-algebra which is a filtered colimit
`A = colim B_i` of finite-type `k`-algebras `B_i` with smooth transition maps, then the
canonical simplicial (Illusie–Quillen) cotangent complex `L_{A/k}` is quasi-isomorphic to
`Ω¹_{A/k}` concentrated in degree `0`.

Here `L_{A/k}` is constructed directly from the canonical simplicial polynomial `k`-algebra
resolution `P_n(A) = F^{n+1}(A)` where `F(R) = MvPolynomial R k`. Using the canonical
identification `A ⊗[P_n(A)] Ω[P_n(A)⁄k] ≃ₗ[A] (F^n(A) →₀ A)`, the `i`-th simplicial face map
is given by the Jacobian map (`i = 0`) and `Finsupp.lmapDomain` of the `(i-1)`-st resolution
face map (`i ≥ 1`), and `cotangentDiff` is their alternating sum.
-/

open CategoryTheory Limits KaehlerDifferential

namespace OMA.S_mo_371263

/-- Iterated free polynomial `k`-algebra comonad: `iterFree k A 0 = A` and
`iterFree k A (n + 1) = MvPolynomial (iterFree k A n) k`. -/
abbrev iterFree (k : Type) [CommRing k] (A : Type) : ℕ → Type
  | 0 => A
  | n + 1 => MvPolynomial (iterFree k A n) k

noncomputable instance iterFreeCommRing (k : Type) [CommRing k] (A : Type) [CommRing A] :
    ∀ n : ℕ, CommRing (iterFree k A n)
  | 0 => (inferInstance : CommRing A)
  | n + 1 => (inferInstance : CommRing (MvPolynomial (iterFree k A n) k))

noncomputable instance iterFreeAlgebra (k : Type) [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] : ∀ n : ℕ, Algebra k (iterFree k A n)
  | 0 => (inferInstance : Algebra k A)
  | n + 1 => (inferInstance : Algebra k (MvPolynomial (iterFree k A n) k))

/-- Counit `F^{n+1}(A) →ₐ[k] F^n(A)` evaluating the outermost polynomial variables. -/
noncomputable def iterFreeEval (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A]
    (n : ℕ) : MvPolynomial (iterFree k A n) k →ₐ[k] iterFree k A n :=
  MvPolynomial.aeval id

/-- Canonical augmentation `F^n(A) →ₐ[k] A`. -/
noncomputable def iterFreeAug (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] :
    ∀ n : ℕ, iterFree k A n →ₐ[k] A
  | 0 => AlgHom.id k A
  | n + 1 => (iterFreeAug k A n).comp (iterFreeEval k A n)

/-- Face homomorphisms `d_i : F^{n+1}(A) →ₐ[k] F^n(A)` (`0 ≤ i ≤ n`) of the canonical
simplicial polynomial resolution `P_m(A) = F^{m+1}(A)`. -/
noncomputable def resFace (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] :
    ∀ (n : ℕ), Fin (n + 1) → (iterFree k A (n + 1) →ₐ[k] iterFree k A n)
  | 0, _ => iterFreeEval k A 0
  | n + 1, i =>
      Fin.cases (iterFreeEval k A (n + 1))
        (fun j => MvPolynomial.rename (resFace k A n j)) i

/-- `i`-th simplicial face map on the canonical cotangent complex
`(L_{A/k})_{m+1} = (F^{m+1}(A) →₀ A) →ₗ[A] (F^m(A) →₀ A) = (L_{A/k})_m`. -/
noncomputable def cotangentFace (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A]
    (m : ℕ) (i : Fin (m + 2)) :
    (iterFree k A (m + 1) →₀ A) →ₗ[A] (iterFree k A m →₀ A) :=
  letI := Classical.decEq (iterFree k A m)
  Fin.cases
    (Finsupp.lsum A fun p : MvPolynomial (iterFree k A m) k =>
      LinearMap.toSpanSingleton A (iterFree k A m →₀ A)
        (∑ t ∈ MvPolynomial.vars p,
          iterFreeAug k A (m + 1) (MvPolynomial.pderiv t p) • Finsupp.single t 1))
    (fun j => Finsupp.lmapDomain A A (resFace k A m j))
    i

/-- Alternating-sum differential `∂_{m+1} : (L_{A/k})_{m+1} →ₗ[A] (L_{A/k})_m` of the
canonical simplicial cotangent complex. -/
noncomputable def cotangentDiff (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A]
    (m : ℕ) : (iterFree k A (m + 1) →₀ A) →ₗ[A] (iterFree k A m →₀ A) :=
  ∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • cotangentFace k A m i

/-- Canonical augmentation `(L_{A/k})_0 = (A →₀ A) →ₗ[A] Ω[A⁄k]` sending `e_a ↦ D a`. -/
noncomputable def cotangentAug (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A] :
    (A →₀ A) →ₗ[A] Ω[A⁄k] :=
  Finsupp.lsum A fun a : A =>
    LinearMap.toSpanSingleton A Ω[A⁄k] (KaehlerDifferential.D k A a)

/-- The canonical augmentation `L_{A/k} → Ω¹_{A/k}[0]` is a quasi-isomorphism:
`H_0(L_{A/k}) ≅ Ω¹_{A/k}` and `H_n(L_{A/k}) = 0` for all `n ≥ 1`. -/
def CotangentComplexQuasiIsoToKaehler (k : Type) [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] : Prop :=
  Function.Surjective (cotangentAug k A) ∧
  Function.Exact (cotangentDiff k A 0) (cotangentAug k A) ∧
  ∀ n : ℕ, Function.Exact (cotangentDiff k A (n + 1)) (cotangentDiff k A n)

/-- If `k` is a field and `A` is a formally smooth `k`-algebra presented as a filtered colimit
of finite-type `k`-algebras with smooth transition maps, then the cotangent complex `L_{A/k}`
is quasi-isomorphic to `Ω¹_{A/k}` placed in degree `0`. -/
theorem main :
    ∀ (k : Type) [Field k]
      (I : Type) [SmallCategory I] [IsFiltered I]
      (B : I ⥤ CommAlgCat.{0} k)
      (_hft : ∀ i : I, Algebra.FiniteType k (B.obj i))
      (_hsmooth : ∀ {i j : I} (f : i ⟶ j), (B.map f).hom.toRingHom.Smooth)
      (c : Cocone B)
      (_hc : IsColimit c)
      (_hA : Algebra.FormallySmooth k c.pt),
      CotangentComplexQuasiIsoToKaehler k c.pt := by
  sorry

end OMA.S_mo_371263
