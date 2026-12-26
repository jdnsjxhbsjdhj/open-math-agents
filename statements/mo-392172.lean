import Mathlib

/-!
# Cohomology and base change without Noetherian hypotheses

Source: https://mathoverflow.net/questions/392172

Over an affine base Spec R, a proper finitely presented morphism and a finitely presented sheaf F flat over
the base have cohomology computed, universally in the base, by a complex K of finite projective R-modules.
For such a complex over an ARBITRARY commutative ring R, and a point y of Spec R at which the base change map
phi^p_y is surjective, main proves both assertions of the theorem in the question:
(i) there is a basic open neighbourhood D(f) of y such that phi^p_A is an isomorphism for every Spec A over D(f);
(ii) phi^(p-1)_y is surjective iff H^p is finite locally free (finite projective) on some D(f) containing y.
The part of the complex around degree p is written K0, K1, K2, K3, so that H^(p-1) is the cohomology at K1 and
H^p the cohomology at K2. No Noetherian hypothesis is made anywhere.
-/

namespace OMA.S_mo_392172

open TensorProduct

universe u

section
variable {R : Type u} [CommRing R] {K₀ K₁ K₂ : Type u} [AddCommGroup K₀] [Module R K₀]
  [AddCommGroup K₁] [Module R K₁] [AddCommGroup K₂] [Module R K₂]

/-- The cohomology at the middle term of K₀ → K₁ → K₂. -/
abbrev H (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) : Type u :=
  LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype

/-- The map from cocycles of K to cocycles of A ⊗ K. -/
def cocycleMap (A : Type u) [CommRing A] [Algebra R A] (d₁ : K₁ →ₗ[R] K₂) :
    LinearMap.ker d₁ →ₗ[R] LinearMap.ker (d₁.baseChange A) where
  toFun z := ⟨1 ⊗ₜ z.1, by
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.1 z.2, tmul_zero]⟩
  map_add' x y := Subtype.ext (tmul_add _ _ _)
  map_smul' r x := Subtype.ext (tmul_smul _ _ _)

/-- The class in H(A ⊗ K) of the image of a cocycle of K. -/
def classMap (A : Type u) [CommRing A] [Algebra R A] (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) :
    LinearMap.ker d₁ →ₗ[R] H (d₀.baseChange A) (d₁.baseChange A) where
  toFun z := Submodule.Quotient.mk (cocycleMap A d₁ z)
  map_add' x y := by rw [map_add, Submodule.Quotient.mk_add]
  map_smul' r x := by
    rw [map_smul, RingHom.id_apply, ← algebraMap_smul A r, ← algebraMap_smul A r,
      Submodule.Quotient.mk_smul]

/-- The base change map A ⊗ H(K) → H(A ⊗ K). -/
noncomputable def φ (A : Type u) [CommRing A] [Algebra R A] (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) :
    A ⊗[R] H d₀ d₁ →ₗ[A] H (d₀.baseChange A) (d₁.baseChange A) :=
  LinearMap.liftBaseChange A
    (Submodule.liftQ _ (classMap A d₀ d₁) (by
      rintro ⟨z, hz⟩ ⟨w, hw⟩
      refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨1 ⊗ₜ w, ?_⟩)
      rw [LinearMap.baseChange_tmul, hw]
      rfl))
end

theorem main : ∀ (R : Type u) [CommRing R] (K₀ K₁ K₂ K₃ : Type u)
    [AddCommGroup K₀] [Module R K₀] [AddCommGroup K₁] [Module R K₁]
    [AddCommGroup K₂] [Module R K₂] [AddCommGroup K₃] [Module R K₃]
    [Module.Finite R K₁] [Module.Projective R K₁] [Module.Finite R K₂] [Module.Projective R K₂]
    [Module.Finite R K₃] [Module.Projective R K₃]
    (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) (d₂ : K₂ →ₗ[R] K₃),
    d₁ ∘ₗ d₀ = 0 → d₂ ∘ₗ d₁ = 0 → ∀ y : PrimeSpectrum R,
    Function.Surjective (φ y.asIdeal.ResidueField d₁ d₂) →
    (∃ f ∉ y.asIdeal, ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A f) →
      Function.Bijective (φ A d₁ d₂)) ∧
    (Function.Surjective (φ y.asIdeal.ResidueField d₀ d₁) ↔
      ∃ f ∉ y.asIdeal,
        Module.Finite (Localization.Away f) (Localization.Away f ⊗[R] H d₁ d₂) ∧
        Module.Projective (Localization.Away f) (Localization.Away f ⊗[R] H d₁ d₂)) := by
  sorry

end OMA.S_mo_392172
