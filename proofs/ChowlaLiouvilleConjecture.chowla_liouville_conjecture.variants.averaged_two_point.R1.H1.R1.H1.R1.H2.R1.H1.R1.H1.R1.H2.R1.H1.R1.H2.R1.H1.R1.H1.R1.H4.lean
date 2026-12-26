import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro S g c r a b hS hsub hr ha hb hg hpt
  let k (t : ℝ) := (1 + (t - c)^2)⁻¹
  have hk : Continuous k := by
    unfold k
    apply Continuous.inv₀ (by fun_prop)
    intro t
    positivity
  have h₁ : Continuous fun t => a * k t := continuous_const.mul hk
  have h₂ : Continuous fun t => a * k t + b := h₁.add continuous_const
  have hi : IntegrableOn (fun t => a * k t + b) (Set.Icc (c - r) (c + r)) :=
    h₂.integrableOn_Icc
  have hab : c - r ≤ c + r := by linarith
  calc
    (∫ t in S, g t) ≤ ∫ t in S, a * k t + b :=
      setIntegral_mono_on hg (hi.mono_set hsub) hS hpt
    _ ≤ ∫ t in Set.Icc (c - r) (c + r), a * k t + b :=
      setIntegral_mono_set hi (Filter.Eventually.of_forall (fun t => by
        dsimp [k]
        positivity)) hsub.eventuallyLE
    _ = ∫ t in (c - r)..(c + r), a * k t + b := by
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    _ ≤ Real.pi * a + 2 * r * b := by
      rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hkbound : (∫ t in (c - r)..(c + r), k t) ≤ Real.pi := by
        unfold k
        rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => (1 + t^2)⁻¹),
          integral_inv_one_add_sq]
        have hhi := (Real.arctan_lt_pi_div_two (c + r - c)).le
        have hlo := (Real.neg_pi_div_two_lt_arctan (c - r - c)).le
        linarith
      have hm := mul_le_mul_of_nonneg_left hkbound ha
      calc
        _ ≤ a * Real.pi + (c + r - (c - r)) * b := add_le_add hm le_rfl
        _ = _ := by ring
