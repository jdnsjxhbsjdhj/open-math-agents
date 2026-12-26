import OMAStatements.S_mo_314815
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314815.main := by
  intro R _ V _ _ e f h H1 H2 H3 C2
  have hC : C2 = (e * f + f * e) + (e * f + f * e) + h * h := by
    simp only [C2, two_smul]
  have h1 : h * e - e * h = e + e := by rw [H1, two_smul]
  have h2 : h * f - f * h = -(f + f) := by rw [H2, neg_smul, two_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC]
    linear_combination (norm := noncomm_ring) h * h1 + h1 * h - (e * H3 + H3 * e) - (e * H3 + H3 * e)
  · rw [hC]
    linear_combination (norm := noncomm_ring) h * h2 + h2 * h + (f * H3 + H3 * f) + (f * H3 + H3 * f)
  · rw [hC]
    linear_combination (norm := noncomm_ring) -(h1 * f + e * h2 + h2 * e + f * h1) - (h1 * f + e * h2 + h2 * e + f * h1)
  · intro v lam he hh
    have h3 := LinearMap.congr_fun H3 v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, he, map_zero, sub_zero, hh] at h3
    rw [hC]
    simp only [LinearMap.add_apply, Module.End.mul_apply, he, map_zero, h3, hh, map_smul]
    module
  · intro v lam hh
    have h3 := LinearMap.congr_fun H1 v
    have h4 := LinearMap.congr_fun H2 v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hh, map_smul, LinearMap.smul_apply] at h3 h4
    constructor
    · rw [sub_eq_iff_eq_add.mp h3]; module
    · rw [sub_eq_iff_eq_add.mp h4]; module
  · intro lam
    ring
