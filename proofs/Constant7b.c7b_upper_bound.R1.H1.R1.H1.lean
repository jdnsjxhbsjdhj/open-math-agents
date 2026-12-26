import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H1

open Real MeasureTheory

private lemma image_pow_four_Ioo :
    (fun t : ℝ => t ^ 4) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht2_lt : t ^ 2 < 1 := by nlinarith
    exact ⟨pow_pos ht0 4, by nlinarith [sq_nonneg t]⟩
  · intro hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hs1_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hs1_sq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    have hs1_lt : Real.sqrt u < 1 := by nlinarith
    have hs2_pos : 0 < Real.sqrt (Real.sqrt u) := Real.sqrt_pos.mpr hs1_pos
    have hs2_sq : Real.sqrt (Real.sqrt u) ^ 2 = Real.sqrt u := Real.sq_sqrt hs1_pos.le
    have hs2_lt : Real.sqrt (Real.sqrt u) < 1 := by nlinarith
    refine ⟨Real.sqrt (Real.sqrt u), ⟨hs2_pos, hs2_lt⟩, ?_⟩
    calc
      Real.sqrt (Real.sqrt u) ^ 4 = (Real.sqrt (Real.sqrt u) ^ 2) ^ 2 := by ring
      _ = Real.sqrt u ^ 2 := by rw [hs2_sq]
      _ = u := hs1_sq

private lemma injOn_pow_four_Ioo :
    Set.InjOn (fun t : ℝ => t ^ 4) (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have hsq : a ^ 2 = b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  nlinarith

private lemma hasDerivWithinAt_pow_four :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) (Set.Ioo (0 : ℝ) 1) t := by
  intro t _
  have h : HasDerivAt (fun x : ℝ => x ^ 4) (((4 : ℕ) : ℝ) * t ^ (4 - 1)) t := hasDerivAt_pow 4 t
  simpa using h.hasDerivWithinAt

private lemma beta_integral_eq_four_mul_lemniscate :
    (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(3 : ℝ) / 4) * (1 - u) ^ (-(1 : ℝ) / 2)) =
      4 * ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  conv_lhs => rw [← image_pow_four_Ioo]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hasDerivWithinAt_pow_four injOn_pow_four_Ioo]
  have hmul4 :
      (4 : ℝ) * ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) =
        ∫ t in Set.Ioo (0 : ℝ) 1, (4 : ℝ) * (1 / Real.sqrt (1 - t ^ 4)) := by
    rw [MeasureTheory.integral_const_mul]
  rw [hmul4]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  dsimp only
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2_lt : t ^ 2 < 1 := by nlinarith
  have h1m : 0 ≤ 1 - t ^ 4 := by nlinarith [sq_nonneg t]
  have hderiv_pos : 0 < 4 * t ^ 3 := mul_pos (by norm_num) (pow_pos ht0 3)
  have hpow1 : (t ^ 4) ^ (-(3 : ℝ) / 4) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le]
    have hexp : ((4 : ℕ) : ℝ) * (-(3 : ℝ) / 4) = -(3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow2 : (1 - t ^ 4) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (1 - t ^ 4) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1m, ← Real.sqrt_eq_rpow,
      ← one_div]
  rw [smul_eq_mul, abs_of_pos hderiv_pos, hpow1, hpow2]
  have ht3_ne : t ^ 3 ≠ 0 := (pow_pos ht0 3).ne'
  rw [← mul_assoc, mul_assoc 4 (t ^ 3), mul_inv_cancel₀ ht3_ne, mul_one]

private lemma four_mul_gamma_three_fourths_mul_lemniscate :
    4 * Real.Gamma (3 / 4) * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) =
      Real.Gamma (1 / 4) * Real.Gamma (1 / 2) := by
  let I : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (-(3 : ℝ) / 4) * (1 - u) ^ (-(1 : ℝ) / 2)
  have hI_cast : (I : ℂ) = Complex.betaIntegral (1 / 4) (1 / 2) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    dsimp only [I]
    trans (∫ u in Set.Ioo (0 : ℝ) 1,
      ((u ^ (-(3 : ℝ) / 4) * (1 - u) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))
    · exact (integral_ofReal (𝕜 := ℂ)).symm
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo ?_
      intro u hu
      dsimp only
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hu0, Complex.ofReal_cpow hu1, Complex.ofReal_sub,
        Complex.ofReal_one]
      have he1 : ((-(3 : ℝ) / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) - 1 := by norm_num
      have he2 : ((-(1 : ℝ) / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) - 1 := by norm_num
      rw [he1, he2]
  have hbeta :
      Complex.Gamma (1 / 4 : ℂ) * Complex.Gamma (1 / 2 : ℂ) =
        Complex.Gamma ((1 / 4 : ℂ) + (1 / 2 : ℂ)) * Complex.betaIntegral (1 / 4) (1 / 2) :=
    Complex.Gamma_mul_Gamma_eq_betaIntegral (by norm_num) (by norm_num)
  have hc14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  have hc12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hc34 : ((3 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) + (1 / 2 : ℂ) := by norm_num
  have hEqC :
      ((Real.Gamma (1 / 4) * Real.Gamma (1 / 2) : ℝ) : ℂ) =
        ((Real.Gamma (3 / 4) * I : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal, hc14, hc12, hc34, hI_cast]
    exact hbeta
  have hEqR : Real.Gamma (1 / 4) * Real.Gamma (1 / 2) = Real.Gamma (3 / 4) * I :=
    Complex.ofReal_injective hEqC
  have hI_val : I = 4 * ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) :=
    beta_integral_eq_four_mul_lemniscate
  rw [hI_val] at hEqR
  linarith

private lemma gamma_pow_four_eq :
    Real.Gamma (1 / 4) ^ 4 =
      32 * Real.pi * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ^ 2 := by
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  have h1 : 4 * Real.Gamma (3 / 4) * ω = Real.Gamma (1 / 4) * Real.Gamma (1 / 2) :=
    four_mul_gamma_three_fourths_mul_lemniscate
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    rw [h]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have h2 : 4 * (Real.pi * Real.sqrt 2) * ω = Real.Gamma (1 / 4) ^ 2 * Real.sqrt Real.pi := by
    calc
      4 * (Real.pi * Real.sqrt 2) * ω
          = 4 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) * ω := by rw [hrefl]
      _ = Real.Gamma (1 / 4) * (4 * Real.Gamma (3 / 4) * ω) := by ring
      _ = Real.Gamma (1 / 4) * (Real.Gamma (1 / 4) * Real.Gamma (1 / 2)) := by rw [h1]
      _ = Real.Gamma (1 / 4) ^ 2 * Real.sqrt Real.pi := by rw [hhalf]; ring
  have hsq :
      (4 * (Real.pi * Real.sqrt 2) * ω) ^ 2 = (Real.Gamma (1 / 4) ^ 2 * Real.sqrt Real.pi) ^ 2 :=
    congrArg (fun x : ℝ => x ^ 2) h2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hmul : Real.pi * Real.Gamma (1 / 4) ^ 4 = Real.pi * (32 * Real.pi * ω ^ 2) := by
    calc
      Real.pi * Real.Gamma (1 / 4) ^ 4
          = Real.Gamma (1 / 4) ^ 4 * Real.sqrt Real.pi ^ 2 := by rw [hsqpi]; ring
      _ = (Real.Gamma (1 / 4) ^ 2 * Real.sqrt Real.pi) ^ 2 := by ring
      _ = (4 * (Real.pi * Real.sqrt 2) * ω) ^ 2 := hsq.symm
      _ = 16 * Real.pi ^ 2 * Real.sqrt 2 ^ 2 * ω ^ 2 := by ring
      _ = 16 * Real.pi ^ 2 * 2 * ω ^ 2 := by rw [hsq2]
      _ = Real.pi * (32 * Real.pi * ω ^ 2) := by ring
  exact mul_left_cancel₀ Real.pi_ne_zero hmul

private lemma integrableOn_rpow_one_sub {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hint' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ p) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint.comp_sub_left 1).symm
  have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint'
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private lemma integral_Ioo_one_sub_rpow {p : ℝ} (hp : -1 < p) :
    (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ p) = 1 / (p + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ p) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl hp)]
  have hp1 : 0 < p + 1 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hp1.ne', sub_zero]

private lemma pointwise_bounds {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 + t ^ 4 / 2 ≤ 1 / Real.sqrt (1 - t ^ 4) ∧
      1 / Real.sqrt (1 - t ^ 4) ≤
        (3 / 4 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 4 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4_pos : 0 < t ^ 4 := pow_pos ht0 4
  have ht4_lt : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
  have h1m_pos : 0 < 1 - t ^ 4 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 4) := Real.sqrt_pos.mpr h1m_pos
  constructor
  · have hhalf_pos : 0 < 1 - t ^ 4 / 2 := by linarith
    have hsq_le : 1 - t ^ 4 ≤ (1 - t ^ 4 / 2) ^ 2 := by nlinarith [sq_nonneg (t ^ 4)]
    have hsqrt_le : Real.sqrt (1 - t ^ 4) ≤ 1 - t ^ 4 / 2 := by
      rw [← Real.sqrt_sq hhalf_pos.le]
      exact Real.sqrt_le_sqrt hsq_le
    have hprod : (1 + t ^ 4 / 2) * Real.sqrt (1 - t ^ 4) ≤ 1 := by
      calc (1 + t ^ 4 / 2) * Real.sqrt (1 - t ^ 4)
          ≤ (1 + t ^ 4 / 2) * (1 - t ^ 4 / 2) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
        _ = 1 - (t ^ 4) ^ 2 / 4 := by ring
        _ ≤ 1 := by nlinarith [sq_nonneg (t ^ 4)]
    exact (le_div_iff₀ hsqrt_pos).mpr hprod
  · have h1mt_pos : 0 < 1 - t := by linarith
    have hfac : (1 - t) * (1 + t) ≤ 1 - t ^ 4 := by
      have : 1 - t ^ 4 - (1 - t) * (1 + t) = t ^ 2 * (1 - t ^ 2) := by ring
      nlinarith [sq_nonneg t]
    have hpoly : (1 : ℝ) ≤ (1 + t) * (1 - t / 4) ^ 2 := by
      have : (1 + t) * (1 - t / 4) ^ 2 - 1 = t * (8 - 7 * t + t ^ 2) / 16 := by ring
      nlinarith [sq_nonneg t]
    have h1mt4_ge : (1 - t) ≤ (1 - t ^ 4) * (1 - t / 4) ^ 2 := by
      calc 1 - t = (1 - t) * 1 := (mul_one _).symm
        _ ≤ (1 - t) * ((1 + t) * (1 - t / 4) ^ 2) := mul_le_mul_of_nonneg_left hpoly h1mt_pos.le
        _ = ((1 - t) * (1 + t)) * (1 - t / 4) ^ 2 := by ring
        _ ≤ (1 - t ^ 4) * (1 - t / 4) ^ 2 :=
          mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    have hsqrt_ineq : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 4) * (1 - t / 4) := by
      have h14_pos : 0 ≤ 1 - t / 4 := by linarith
      calc Real.sqrt (1 - t)
          ≤ Real.sqrt ((1 - t ^ 4) * (1 - t / 4) ^ 2) := Real.sqrt_le_sqrt h1mt4_ge
        _ = Real.sqrt (1 - t ^ 4) * Real.sqrt ((1 - t / 4) ^ 2) := Real.sqrt_mul h1m_pos.le _
        _ = Real.sqrt (1 - t ^ 4) * (1 - t / 4) := by rw [Real.sqrt_sq h14_pos]
    have hdiv_le : 1 / Real.sqrt (1 - t ^ 4) ≤ (1 - t / 4) / Real.sqrt (1 - t) := by
      rw [div_le_div_iff₀ hsqrt_pos (Real.sqrt_pos.mpr h1mt_pos), one_mul, mul_comm]
      exact hsqrt_ineq
    have hrhs :
        (1 - t / 4) / Real.sqrt (1 - t) =
          (3 / 4 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 4 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2) := by
      have hneg : (1 - t) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (1 - t) := by
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt_pos.le,
          ← Real.sqrt_eq_rpow, ← one_div]
      have hpos : (1 - t) ^ ((1 : ℝ) / 2) = Real.sqrt (1 - t) := (Real.sqrt_eq_rpow (1 - t)).symm
      rw [hneg, hpos]
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1mt_pos.le
      have hne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1mt_pos).ne'
      field_simp [hne]
      linarith
    rw [← hrhs]
    exact hdiv_le

private lemma integrableOn_lemniscate :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hg :
      IntegrableOn
        (fun t : ℝ => (3 / 4 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 4 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2))
        (Set.Ioo (0 : ℝ) 1) volume :=
    ((integrableOn_rpow_one_sub (by norm_num)).const_mul (3 / 4 : ℝ)).add
      ((integrableOn_rpow_one_sub (by norm_num)).const_mul (1 / 4 : ℝ))
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact (continuous_const.sub (continuous_pow 4)).sqrt.continuousOn
    · intro t ht
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have h1m : 0 < 1 - t ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
      exact (Real.sqrt_pos.mpr h1m).ne'
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1m : 0 < 1 - t ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  rw [Real.norm_of_nonneg (by positivity)]
  exact (pointwise_bounds ht).2

private lemma omega_gt_one :
    1 < ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  have hlow_int : IntegrableOn (fun t : ℝ => 1 + t ^ 4 / 2) (Set.Ioo (0 : ℝ) 1) volume := by
    have hc : Continuous (fun t : ℝ => 1 + t ^ 4 / 2) :=
      continuous_const.add ((continuous_pow 4).div_const 2)
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hmono :
      (∫ t in Set.Ioo (0 : ℝ) 1, (1 + t ^ 4 / 2)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) :=
    MeasureTheory.setIntegral_mono_on hlow_int integrableOn_lemniscate measurableSet_Ioo
      (fun t ht => (pointwise_bounds ht).1)
  have hval : (∫ t in Set.Ioo (0 : ℝ) 1, (1 + t ^ 4 / 2)) = 11 / 10 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 4).div_const 2 |>.intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    norm_num
  linarith

private lemma omega_lt_two :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) < 2 := by
  have hg1 := integrableOn_rpow_one_sub (p := -(1 : ℝ) / 2) (by norm_num)
  have hg2 := integrableOn_rpow_one_sub (p := (1 : ℝ) / 2) (by norm_num)
  have hg :
      IntegrableOn
        (fun t : ℝ => (3 / 4 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 4 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2))
        (Set.Ioo (0 : ℝ) 1) volume :=
    (hg1.const_mul (3 / 4 : ℝ)).add (hg2.const_mul (1 / 4 : ℝ))
  have hmono :
      (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1,
          ((3 / 4 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 4 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)) :=
    MeasureTheory.setIntegral_mono_on integrableOn_lemniscate hg measurableSet_Ioo
      (fun t ht => (pointwise_bounds ht).2)
  have hval :
      (∫ t in Set.Ioo (0 : ℝ) 1,
          ((3 / 4 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 4 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2))) =
        5 / 3 := by
    rw [MeasureTheory.integral_add (hg1.const_mul _) (hg2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioo_one_sub_rpow (by norm_num), integral_Ioo_one_sub_rpow (by norm_num)]
    norm_num
  linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1.H1 := by
  exact ⟨OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H1.gamma_pow_four_eq,
    OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H1.omega_gt_one,
    OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H1.omega_lt_two⟩
