import OMAStatements.S_mo_137012
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_137012

universe u

theorem antisymm {k : Type u} [CommRing k] {L : Type u} [AddCommGroup L] [Module k L]
    {β : L →ₗ[k] L →ₗ[k] L} (h : IsLieBracket β) (x y : L) : β x y = -β y x := by
  have h1 := h.1 (x + y)
  simp only [map_add, LinearMap.add_apply, h.1 x, h.1 y, zero_add, add_zero] at h1
  first
    | exact eq_neg_of_add_eq_zero_left h1
    | exact eq_neg_of_add_eq_zero_right h1

theorem leib {k : Type u} [CommRing k] {L : Type u} [AddCommGroup L] [Module k L]
    {β : L →ₗ[k] L →ₗ[k] L} (h : IsLieBracket β) (x y z : L) :
    β x (β y z) = β (β x y) z + β y (β x z) := by
  have h1 := h.2 x y z
  rw [antisymm h z x, antisymm h z (β x y), map_neg] at h1
  rw [← sub_eq_zero, ← h1]
  abel

end OMA_Helpers

open OMA.S_mo_137012 in
theorem OMA.solution : type_of% @OMA.S_mo_137012.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ L _ _ β h
    refine ⟨OMA_Helpers.antisymm h, ?_, ?_, ?_⟩
    · intro x y
      rw [OMA_Helpers.antisymm h (β x y) x, OMA_Helpers.antisymm h x y, map_neg, neg_neg]
    · intro x y z
      exact OMA_Helpers.leib h x y z
    · intro x y
      ext z
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      rw [OMA_Helpers.leib h x y z]
      abel
  · intros
    rfl
  · intro k _ σ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp [polyComul]
    · intro i
      simp [polyCounit]
    · apply MvPolynomial.algHom_ext
      intro i
      simp [polyComul, polyTwist, add_comm]
    · apply MvPolynomial.algHom_ext
      intro i
      simp [polyComul, polyCounitL]
    · apply MvPolynomial.algHom_ext
      intro i
      simp [polyComul, polyCounitR]
    · apply MvPolynomial.algHom_ext
      intro i
      simp [polyComul, polyCoassocL, polyCoassocR, add_assoc]
  · intro k _ L _ _ β _ d₁ d₂ h₁ h₂ x y
    have e₁ := fun a b => h₁ a b
    have e₂ := fun a b => h₂ a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, e₁, e₂, map_add, map_sub]
    abel
