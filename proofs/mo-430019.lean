import OMAStatements.S_mo_430019
import Mathlib

open OMA.S_mo_430019

theorem OMA.solution : type_of% @OMA.S_mo_430019.main := by
  have hcos_r : ∀ r0 t : ℝ, |Real.cos r0 * Real.exp t| < 1 →
      Real.cos (mcfRadius r0 t) = Real.cos r0 * Real.exp t := fun r0 t habs => by
    unfold mcfRadius
    exact Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le
  have hsin_r : ∀ r0 t : ℝ, |Real.cos r0 * Real.exp t| < 1 →
      Real.sin (mcfRadius r0 t) = Real.sqrt (1 - (Real.cos r0 * Real.exp t) ^ 2) := fun r0 t _ => by
    unfold mcfRadius
    exact Real.sin_arccos (Real.cos r0 * Real.exp t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Closed-form MCF radius & area ODEs
    intro r0 t hr0 hrpi habs
    have hr0_eq : mcfRadius r0 0 = r0 := by
      unfold mcfRadius; simp [Real.arccos_cos hr0.le hrpi.le]
    have hlt1 := abs_lt.mp habs
    have hsq_pos : 0 < 1 - (Real.cos r0 * Real.exp t) ^ 2 := by nlinarith
    have hsin_pos : 0 < Real.sin (mcfRadius r0 t) := by
      rw [hsin_r r0 t habs]; exact Real.sqrt_pos.mpr hsq_pos
    have hr_pos : 0 < mcfRadius r0 t := by
      unfold mcfRadius; exact Real.arccos_pos.mpr hlt1.2
    have hr_lt : mcfRadius r0 t < Real.pi := by
      unfold mcfRadius; exact Real.arccos_lt_pi.mpr hlt1.1
    have hd_r : HasDerivAt (mcfRadius r0)
        (-Real.cos (mcfRadius r0 t) / Real.sin (mcfRadius r0 t)) t := by
      unfold mcfRadius
      have hin : HasDerivAt (fun s : ℝ => Real.cos r0 * Real.exp s) (Real.cos r0 * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul (Real.cos r0)
      have h := (Real.hasDerivAt_arccos hlt1.1.ne' hlt1.2.ne).comp t hin
      have hv : -(1 / Real.sqrt (1 - (Real.cos r0 * Real.exp t) ^ 2)) * (Real.cos r0 * Real.exp t) =
          -Real.cos (Real.arccos (Real.cos r0 * Real.exp t)) /
            Real.sin (Real.arccos (Real.cos r0 * Real.exp t)) := by
        rw [Real.cos_arccos hlt1.1.le hlt1.2.le, Real.sin_arccos]; ring
      rwa [hv] at h
    have harea_eq : mcfArea r0 t = 4 * Real.pi * (1 - (Real.cos r0) ^ 2 * Real.exp (2 * t)) := by
      unfold mcfArea
      rw [hsin_r r0 t habs, Real.sq_sqrt hsq_pos.le, mul_pow, sq (Real.exp t), ← Real.exp_add]
      congr 2; congr 1; congr 1; ring
    have hd_area : HasDerivAt (mcfArea r0) (-8 * Real.pi * (Real.cos (mcfRadius r0 t)) ^ 2) t := by
      unfold mcfArea
      have hs := (hd_r.sin.fun_pow 2).const_mul (4 * Real.pi)
      have hv : 4 * Real.pi * ((2 : ℕ) * (Real.sin (mcfRadius r0 t)) ^ (2 - 1) *
            (Real.cos (mcfRadius r0 t) * (-Real.cos (mcfRadius r0 t) / Real.sin (mcfRadius r0 t)))) =
          -8 * Real.pi * (Real.cos (mcfRadius r0 t)) ^ 2 := by
        norm_num; field_simp [hsin_pos.ne']; ring
      rwa [hv] at hs
    exact ⟨hr0_eq, hr_pos, hr_lt, hd_r, harea_eq, hd_area⟩
  · -- (2) Equator r0 = pi/2 is stationary
    intro t; unfold mcfRadius; simp [Real.cos_pi_div_two, Real.arccos_zero]
  · -- (3) Northern hemisphere shrinks to north pole at T = -log(cos r0)
    intro r0 hr0 hrpi2
    dsimp only
    have hc_pos : 0 < Real.cos r0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hrpi2⟩
    have hc_lt1 : Real.cos r0 < 1 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr0.le, by linarith⟩ hr0
      rwa [Real.cos_zero] at this
    set T : ℝ := -Real.log (Real.cos r0)
    have hT_pos : 0 < T := by
      dsimp only [T]; exact neg_pos.mpr (Real.log_neg hc_pos hc_lt1)
    have hc_expT : Real.cos r0 * Real.exp T = 1 := by
      dsimp only [T]; rw [Real.exp_neg, Real.exp_log hc_pos, mul_inv_cancel₀ hc_pos.ne']
    have hmem : ∀ t : ℝ, t < T → 0 < mcfRadius r0 t ∧ mcfRadius r0 t < Real.pi / 2 := fun t ht => by
      have he_lt : Real.exp t < Real.exp T := Real.exp_lt_exp.mpr ht
      have hprod_lt : Real.cos r0 * Real.exp t < 1 := by nlinarith
      have hprod_pos : 0 < Real.cos r0 * Real.exp t := mul_pos hc_pos (Real.exp_pos t)
      unfold mcfRadius
      exact ⟨Real.arccos_pos.mpr hprod_lt,
        by rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by linarith) hprod_pos (by linarith)⟩
    have hcont_c : Filter.Tendsto (fun t : ℝ => Real.cos r0 * Real.exp t)
        (nhdsWithin T (Set.Iio T)) (nhds 1) := by
      have hc : Continuous (fun t : ℝ => Real.cos r0 * Real.exp t) := by fun_prop
      simpa [hc_expT] using (hc.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
    have hr0_lim : Filter.Tendsto (mcfRadius r0) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
      unfold mcfRadius
      simpa [Function.comp_def, Real.arccos_one] using
        Real.continuous_arccos.continuousAt.tendsto.comp hcont_c
    have hA0_lim : Filter.Tendsto (mcfArea r0) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
      unfold mcfArea
      have hs := (Real.continuous_sin.continuousAt.tendsto.comp hr0_lim).pow 2 |>.const_mul (4 * Real.pi)
      simpa using hs
    exact ⟨hT_pos, hmem, hr0_lim, hA0_lim⟩
  · -- (4) Southern hemisphere shrinks to south pole at T = -log(-cos r0)
    intro r0 hrpi2 hrpi
    dsimp only
    have hc_neg : Real.cos r0 < 0 := by
      have := Real.strictAntiOn_cos (a := Real.pi / 2) (b := r0)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hrpi.le⟩ hrpi2
      rwa [Real.cos_pi_div_two] at this
    have hc_gt : -1 < Real.cos r0 := by
      have := Real.strictAntiOn_cos (a := r0) (b := Real.pi)
        ⟨by linarith [Real.pi_pos], hrpi.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hrpi
      rwa [Real.cos_pi] at this
    have hnc_pos : 0 < -Real.cos r0 := by linarith
    have hnc_lt1 : -Real.cos r0 < 1 := by linarith
    set T : ℝ := -Real.log (-Real.cos r0)
    have hT_pos : 0 < T := by
      dsimp only [T]; exact neg_pos.mpr (Real.log_neg hnc_pos hnc_lt1)
    have hc_expT : Real.cos r0 * Real.exp T = -1 := by
      dsimp only [T]; rw [Real.exp_neg, Real.exp_log hnc_pos]
      field_simp [hc_neg.ne]
    have hmem : ∀ t : ℝ, t < T → Real.pi / 2 < mcfRadius r0 t ∧ mcfRadius r0 t < Real.pi := fun t ht => by
      have he_lt : Real.exp t < Real.exp T := Real.exp_lt_exp.mpr ht
      have hprod_gt : -1 < Real.cos r0 * Real.exp t := by nlinarith
      have hprod_neg : Real.cos r0 * Real.exp t < 0 := mul_neg_of_neg_of_pos hc_neg (Real.exp_pos t)
      unfold mcfRadius
      exact ⟨by rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos hprod_gt.le hprod_neg (by norm_num),
        Real.arccos_lt_pi.mpr hprod_gt⟩
    have hcont_c : Filter.Tendsto (fun t : ℝ => Real.cos r0 * Real.exp t)
        (nhdsWithin T (Set.Iio T)) (nhds (-1)) := by
      have hc : Continuous (fun t : ℝ => Real.cos r0 * Real.exp t) := by fun_prop
      simpa [hc_expT] using (hc.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
    have hrpi_lim : Filter.Tendsto (mcfRadius r0) (nhdsWithin T (Set.Iio T)) (nhds Real.pi) := by
      unfold mcfRadius
      simpa [Function.comp_def, Real.arccos_neg_one] using
        Real.continuous_arccos.continuousAt.tendsto.comp hcont_c
    have hA0_lim : Filter.Tendsto (mcfArea r0) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
      unfold mcfArea
      have hs := (Real.continuous_sin.continuousAt.tendsto.comp hrpi_lim).pow 2 |>.const_mul (4 * Real.pi)
      simpa [Real.sin_pi] using hs
    exact ⟨hT_pos, hmem, hrpi_lim, hA0_lim⟩
