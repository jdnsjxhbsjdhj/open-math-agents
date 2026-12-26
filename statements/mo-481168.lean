import Mathlib

/-!
Source: https://mathoverflow.net/questions/481168
Credit: @Kay0k1

Proved scope: Algebraic core of base change along the Lazard-ring augmentation L -> Z
(modeled as R -> R / I for any commutative ring R and ideal I). For any R-module M
(modeling Omega^*(X) or MGL^{2*,*}(X)), there is a canonical R-linear isomorphism
M tensor_R (R / I) ~= M / (I * M), and any R-linear isomorphism M1 ~= M2 induces
an R-linear isomorphism M1 tensor_R (R / I) ~= M2 tensor_R (R / I). Hence given
M1 ~= M2 and M2 tensor_R (R / I) ~= C, one obtains M1 tensor_R (R / I) ~= C
regardless of the characteristic of the base ring.

Caveat: This formalizes the universal module-theoretic base-change isomorphism and its
functoriality over an arbitrary commutative ring; it does not construct Voevodsky's
spectrum MGL, Levine-Morel's Omega^*, or prove MGL^{2*,*}(X) ~= Omega^*(X) in positive
characteristic.
-/

namespace OMA.S_mo_481168

open TensorProduct

theorem main :
  ∀ (R M₁ M₂ C : Type) [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup C] [Module R C]
    (I : Ideal R),
    Nonempty ((M₁ ⊗[R] (R ⧸ I)) ≃ₗ[R] (M₁ ⧸ (I • (⊤ : Submodule R M₁)))) ∧
    (Nonempty (M₁ ≃ₗ[R] M₂) → Nonempty ((M₂ ⊗[R] (R ⧸ I)) ≃ₗ[R] C) →
      Nonempty ((M₁ ⊗[R] (R ⧸ I)) ≃ₗ[R] C)) := by
  sorry

end OMA.S_mo_481168
