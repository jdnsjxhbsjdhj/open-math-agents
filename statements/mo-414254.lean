import Mathlib

/-!
# Cotangent complex of a formal thickening

Source: https://mathoverflow.net/questions/414254

Setting of the post: R' -> R is a square zero extension with ideal I, A' is an R'-algebra and
A = A' tensor R over R' is its reduction. The post asks for a description of the cotangent complex
of A'/R' in terms of L_A, L_(A/R), L_(A/A') and L_(R/R').

The first part of main describes the module of differentials of A'/R', that is H_0 of the cotangent
complex, as an extension of the one of A/R by I tensor the one of A/R. The extension is exact on
the left, and the cotangent complex has no H_1, when A' is flat and formally smooth over R'.

The second part shows that the objects listed in the post do not determine the answer. Over the
dual numbers R' = k[e], the algebras A'_0 = R'[x]/(x^2) and A'_e = R'[x]/(x^2 - e) are both finite
free over R' and have isomorphic reductions A over R = R'/(e). All of L_A, L_(A/R), L_(R/R') and
L_(A/A') = A tensor L_(R/R') then agree, but the modules of differentials of A'_0 and A'_e over R'
are not isomorphic, even as R'-modules.
-/

namespace OMA.S_mo_414254

open TensorProduct Polynomial

/-- The ring k[e] of dual numbers over k, a type synonym of Mathlib's DualNumber k. -/
def Dual (k : Type) [Field k] : Type := DualNumber k

noncomputable instance (k : Type) [Field k] : CommRing (Dual k) :=
  inferInstanceAs (CommRing (DualNumber k))

/-- The element e of k[e]. -/
def eps (k : Type) [Field k] : Dual k := (DualNumber.eps : DualNumber k)

/-- The augmentation ideal of the dual numbers. -/
noncomputable def epsIdeal (k : Type) [Field k] : Ideal (Dual k) :=
  Ideal.span {eps k}

/-- The deformation R'[x]/(x^2 - c) of k[x]/(x^2) over the dual numbers R' = k[e]. -/
abbrev Defo (k : Type) [Field k] (c : Dual k) : Type :=
  AdjoinRoot (X ^ 2 - C c : (Dual k)[X])

theorem main :
    (∀ (R' R A' A : Type) [CommRing R'] [CommRing R] [CommRing A'] [CommRing A]
      [Algebra R' R] [Algebra R' A'] [Algebra R A] [Algebra A' A] [Algebra R' A]
      [IsScalarTower R' R A] [IsScalarTower R' A' A] [Algebra.IsPushout R' R A' A],
      Function.Surjective (algebraMap R' R) → RingHom.ker (algebraMap R' R) ^ 2 = ⊥ →
      Function.Surjective (KaehlerDifferential.map R' R A' A) ∧
      ∃ ψ : ↥(RingHom.ker (algebraMap R' R)) ⊗[R'] Ω[A⁄R] →ₗ[R'] Ω[A'⁄R'],
        (∀ i ω, ψ (i ⊗ₜ KaehlerDifferential.map R' R A' A ω) = (i : R') • ω) ∧
        (∀ ω, KaehlerDifferential.map R' R A' A ω = 0 ↔ ∃ t, ψ t = ω) ∧
        (Module.Flat R' A' → Algebra.FormallySmooth R' A' →
          Function.Injective ψ ∧ Subsingleton (Algebra.H1Cotangent R' A'))) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      epsIdeal k ^ 2 = ⊥ ∧
      (∀ c : Dual k,
        Module.Free (Dual k) (Defo k c) ∧ Module.Finite (Dual k) (Defo k c)) ∧
      Nonempty (((Dual k ⧸ epsIdeal k) ⊗[Dual k] Defo k 0) ≃ₐ[Dual k ⧸ epsIdeal k]
        ((Dual k ⧸ epsIdeal k) ⊗[Dual k] Defo k (eps k))) ∧
      IsEmpty (Ω[Defo k 0⁄Dual k] ≃ₗ[Dual k]
        Ω[Defo k (eps k)⁄Dual k])) := by
  sorry

end OMA.S_mo_414254
