import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-! Numerical enclosure of the lemniscatic quarter period by integrating a polynomial
in the cosine, and its relation to the value of the Gamma function at 1/4. -/

-- Credit: @remuonageru

open Real MeasureTheory

namespace QuarterPeriod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Constant7b.c7b_upper_bound.R1.H1.R1.H1.lean#L10-L156 (via LTS Wiki)
-- Credit: @bigdegenenergy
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

-- The half-angle substitution removes the singularity at the right endpoint.
private lemma half_angle :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / sqrt (1 - t ^ 4)) =
      ∫ x in (0 : ℝ)..π, 1 / sqrt (6 - 2 * cos x) := by
  have half (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) π) :
      x / 2 ∈ Set.Icc (-(π / 2)) (π / 2) := by
    constructor <;> linarith [hx.1, hx.2]
  have him : (fun x : ℝ => sin (x / 2)) '' Set.Ioo 0 π = Set.Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos]), ?_⟩
      simpa only [sin_pi_div_two] using
        strictMonoOn_sin (half x hx) (Set.right_mem_Icc.mpr (by linarith [pi_pos]))
          (show x / 2 < π / 2 by linarith [hx.2])
    · rintro ⟨ht, ht'⟩
      refine ⟨2 * arcsin t, ⟨by linarith [arcsin_pos.mpr ht],
        by linarith [arcsin_lt_pi_div_two.mpr ht']⟩, ?_⟩
      dsimp only
      rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact sin_arcsin (by linarith) ht'.le
  have hinj : Set.InjOn (fun x : ℝ => sin (x / 2)) (Set.Ioo 0 π) := by
    intro x hx y hy he
    linarith [strictMonoOn_sin.injOn (half x hx) (half y hy) he]
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) π,
      HasDerivWithinAt (fun x : ℝ => sin (x / 2)) (cos (x / 2) / 2) (Set.Ioo 0 π) x := by
    intro x _
    simpa [div_eq_mul_inv] using (((hasDerivAt_id' x).div_const 2).sin.hasDerivWithinAt
      (s := Set.Ioo (0 : ℝ) π))
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro x hx
  dsimp only
  have hc : 0 < cos (x / 2) / 2 :=
    half_pos (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩)
  have he : 1 - sin (x / 2) ^ 4 = (cos (x / 2) / 2) ^ 2 * (6 - 2 * cos x) := by
    have h := cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    rw [h]
    linear_combination -(1 + sin (x / 2) ^ 2 - cos (x / 2) ^ 2 / 2) *
      (sin_sq_add_cos_sq (x / 2))
  rw [smul_eq_mul, abs_of_pos hc, he, sqrt_mul (sq_nonneg _), sqrt_sq hc.le]
  rw [mul_comm (cos (x / 2) / 2) (sqrt _), ← div_div, mul_div_cancel₀ _ hc.ne']

-- Taylor polynomial through degree five, with the leading factor rounded down.
private noncomputable def q (t : ℝ) : ℝ :=
  5103 / 12500 + 1701 / 25000 * t + 1701 / 100000 * t ^ 2 +
    189 / 40000 * t ^ 3 + 441 / 320000 * t ^ 4 + 1323 / 3200000 * t ^ 5

private lemma sandwich {t : ℝ} (h : |t| ≤ 1) :
    q t ≤ 1 / sqrt (6 - 2 * t) ∧ 1 / sqrt (6 - 2 * t) ≤ q t + 1 / 500 := by
  have hp (n : ℕ) : -1 ≤ t ^ n ∧ t ^ n ≤ 1 := by
    apply abs_le.mp
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  have hd : 0 < 6 - 2 * t := by linarith [(abs_le.mp h).2]
  have hq : 3 / 10 ≤ q t := by
    unfold q
    linarith only [abs_le.mp h, hp 2, hp 3, hp 4, hp 5]
  have h6 : 0 ≤ t ^ 6 := by positivity
  have hb (n : ℕ) : -(t ^ 6) ≤ t ^ 6 * t ^ n ∧ t ^ 6 * t ^ n ≤ t ^ 6 := by
    simpa using And.intro (mul_le_mul_of_nonneg_left (hp n).1 h6)
      (mul_le_mul_of_nonneg_left (hp n).2 h6)
  -- The first five nonconstant coefficients of the squared residual vanish.
  have lo : (6 - 2 * t) * q t ^ 2 ≤ 1 := by
    unfold q
    linarith only [h6, hb 1, hb 2, hb 3, hb 4, hb 5]
  have hi : 1 ≤ (6 - 2 * t) * (q t + 1 / 500) ^ 2 := by
    unfold q
    linarith only [abs_le.mp h, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hp 10, hp 11]
  have hs := sqrt_pos.mpr hd
  rw [le_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, sq_sqrt hd.le, mul_comm, one_pow]
    exact lo
  · have hq' : 0 ≤ q t := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hd.le, mul_comm, one_pow]
    exact hi

private lemma integrate_q :
    (∫ x in (0 : ℝ)..π, q (cos x)) = 5340951 / 12800000 * π := by
  have h3 : (∫ x in (0 : ℝ)..π, cos x ^ 3) = 0 := by
    rw [integral_cos_pow 1]
    simp
  have h4 : (∫ x in (0 : ℝ)..π, cos x ^ 4) = 3 * π / 8 := by
    rw [integral_cos_pow 2]
    simp
    ring
  have h5 : (∫ x in (0 : ℝ)..π, cos x ^ 5) = 0 := by
    rw [integral_cos_pow 3, h3]
    simp
  unfold q
  repeat rw [intervalIntegral.integral_add]
  all_goals try (apply Continuous.intervalIntegrable; fun_prop)
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, integral_cos, integral_cos_sq, h3, h4, h5,
    sin_pi, sin_zero]
  ring

end QuarterPeriod

open QuarterPeriod

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1
  dsimp only
  refine ⟨?_, ?_, by linarith [gamma_pow_four_eq]⟩
  all_goals
    rw [half_angle]
    have iq : IntervalIntegrable (fun x => q (cos x)) volume 0 π :=
      Continuous.intervalIntegrable (by unfold q; fun_prop) _ _
    have iw : IntervalIntegrable (fun x => 1 / sqrt (6 - 2 * cos x)) volume 0 π := by
      apply Continuous.intervalIntegrable
      exact continuous_const.div (by fun_prop) fun x =>
        (sqrt_pos.mpr (by linarith [cos_le_one x])).ne'
  · refine le_trans ?_ (intervalIntegral.integral_mono_on pi_pos.le iq iw
      fun x _ => (sandwich (abs_cos_le_one x)).1)
    rw [integrate_q]
    linarith [pi_gt_d4]
  · have ic : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 500) volume 0 π :=
      intervalIntegrable_const
    refine le_trans (intervalIntegral.integral_mono_on pi_pos.le iw (iq.add ic)
      fun x _ => (sandwich (abs_cos_le_one x)).2) ?_
    rw [intervalIntegral.integral_add iq ic, integrate_q, intervalIntegral.integral_const,
      smul_eq_mul]
    linarith [pi_lt_d4]
