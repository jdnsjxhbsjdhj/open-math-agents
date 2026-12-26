import OMAStatements.S_mo_115880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115880.main := by
  intro K L M _ _ _ _ _ ρ τ hρ hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y f
    ext m
    simp [hτ, hρ]
  · intro h lam mu m f hh hm hf hne
    have h1 := LinearMap.congr_fun hf m
    simp only [hh, LinearMap.comp_apply, hm, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h2 : (lam - mu) * f m = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  · intro x y f
    ext m
    simp [hρ]
  · intro h lam mu m f hm hf hne
    have h1 := LinearMap.congr_fun hf m
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, hm, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have h2 : (lam - -mu) * f m = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
