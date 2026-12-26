import OMAStatements.S_mo_368571
import Mathlib.NumberTheory.Padics.Hensel

open OMA.S_mo_368571
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_368571.main := by
  constructor
  · intro q w₁ w₂ α β hq hα hβ
    have hm : ‖α * β‖ = q ^ ((w₁ + w₂) / 2) := by
      rw [norm_mul, hα, hβ, ← Real.rpow_add hq]
      congr 1
      ring
    have hd : ‖α / β‖ = q ^ ((w₁ - w₂) / 2) := by
      rw [norm_div, hα, hβ, ← Real.rpow_sub hq]
      congr 1
      ring
    exact ⟨hm, hd, fun h => by rw [hd, h, sub_self, zero_div, Real.rpow_zero]⟩
  · intro p hp a ha
    let f : (ℤ_[p])[X] := X ^ 2 - C (a : ℤ_[p]) * X + C (p : ℤ_[p])
    have hn : ‖(a : ℤ_[p])‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt fun h =>
        ha ((PadicInt.norm_int_lt_one_iff_dvd a).mp h))
    have hval : f.eval (a : ℤ_[p]) = (p : ℤ_[p]) := by
      simp [f]
      ring
    have hder : f.derivative.eval (a : ℤ_[p]) = (a : ℤ_[p]) := by
      simp [f, derivative_sub, derivative_mul, derivative_pow]
      ring
    have hdern : ‖f.derivative.aeval (a : ℤ_[p])‖ = 1 := by
      rw [coe_aeval_eq_eval, hder, hn]
    have hsmall : ‖f.aeval (a : ℤ_[p])‖ < ‖f.derivative.aeval (a : ℤ_[p])‖ ^ 2 := by
      rw [hdern, one_pow, coe_aeval_eq_eval, hval]
      exact PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl p)
    obtain ⟨u, hu, hdist, _⟩ := hensels_lemma hsmall
    rw [hdern] at hdist
    have hclose : ‖u + -(a : ℤ_[p])‖ < ‖-(a : ℤ_[p])‖ := by
      simpa only [← sub_eq_add_neg, norm_neg, hn] using hdist
    have hun : ‖u‖ = 1 := by
      simpa only [norm_neg, hn] using PadicInt.norm_eq_of_norm_add_lt_right hclose
    refine ⟨u, ?_, hun, PadicInt.isUnit_iff.mpr hun⟩
    rw [coe_aeval_eq_eval] at hu
    simpa [f] using hu
