import OMAStatements.S_mo_431728
import Mathlib

open OMA.S_mo_431728

private lemma puncSpiral_hasDeriv (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt puncSpiral
      ((((1 / (t + 2) ^ 2 : ℝ) : ℂ) +
        ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I)) t := by
  have ht2 : t + 2 ≠ 0 := by linarith
  have hr_deriv : HasDerivAt (fun s : ℝ => 1 - 1 / (s + 2)) (1 / (t + 2) ^ 2) t := by
    have hadd : HasDerivAt (fun s : ℝ => s + 2) 1 t := (hasDerivAt_id t).add_const 2
    have hinv : HasDerivAt (fun s : ℝ => 1 / (s + 2)) (-1 / (t + 2) ^ 2) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_div hadd ht2
      exact h.congr_deriv (by ring)
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hinv).congr_deriv (by ring)
  have hrc : HasDerivAt (fun s : ℝ => ((1 - 1 / (s + 2) : ℝ) : ℂ))
      ((1 / (t + 2) ^ 2 : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr_deriv
  have hexp_arg : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h.congr_deriv (by simp)
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    have h := Complex.hasDerivAt_exp ((t : ℂ) * Complex.I) |>.scomp t hexp_arg
    exact h.congr_deriv (by simp [mul_comm])
  have h := hrc.mul hexp
  unfold puncSpiral
  exact h.congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_431728.main := by
  refine ⟨fun n => convex_ball 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Punctured unit ball is not convex for n >= 1
    intro n hn hconv
    let e0 : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)
    let p : EuclideanSpace ℂ (Fin n) := (1 / 2 : ℝ) • e0
    let q : EuclideanSpace ℂ (Fin n) := (-(1 / 2 : ℝ)) • e0
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hp_norm : ‖p‖ = 1 / 2 := by
      simp [p, norm_smul, he0_norm]
    have hq_norm : ‖q‖ = 1 / 2 := by
      simp [q, norm_smul, he0_norm]
    have hp_mem : p ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 \ {0} := by
      refine ⟨by rw [Metric.mem_ball, dist_zero_right, hp_norm]; norm_num, ?_⟩
      intro h0; rw [h0, norm_zero] at hp_norm; norm_num at hp_norm
    have hq_mem : q ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 \ {0} := by
      refine ⟨by rw [Metric.mem_ball, dist_zero_right, hq_norm]; norm_num, ?_⟩
      intro h0; rw [h0, norm_zero] at hq_norm; norm_num at hq_norm
    have hmid := hconv hp_mem hq_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have h0 : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = 0 := by
      simp only [p, q, smul_smul]; rw [← add_smul]; norm_num
    rw [h0] at hmid
    exact hmid.2 rfl
  · -- (3) Poincare radius integral = log((1+r)/(1-r))
    intro r hr0 hr1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Real.log ((1 + t) / (1 - t))) ?_ ?_ |>.trans (by simp)
    · intro t ht
      rw [Set.uIcc_of_le hr0] at ht
      have h1p : 0 < 1 + t := by linarith [ht.1]
      have h1m : 0 < 1 - t := by linarith [ht.2]
      have hq : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have hnum : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).congr_deriv (by ring)
        have hden : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
        exact (hnum.fun_div hden h1m.ne').congr_deriv (by field_simp [h1m.ne']; ring)
      have hlog := (Real.hasDerivAt_log (div_pos h1p h1m).ne').comp t hq
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      exact hlog.congr_deriv (by field_simp [h1p.ne', h1m.ne', hsq]; ring)
    · refine (ContinuousOn.div continuousOn_const
        (continuousOn_const.sub (continuousOn_id.pow 2)) fun t ht => ?_).intervalIntegrable_of_Icc hr0
      have hlt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      change 1 - t ^ 2 ≠ 0
      linarith
  · -- (4) Poincare distance -> +infty as r -> 1^-
    have hnum : Filter.Tendsto (fun r : ℝ => 1 + r) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) :=
      ((continuous_const.add continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds |>.trans (by norm_num)
    have hden_pos : Filter.Tendsto (fun r : ℝ => 1 - r) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_const.sub continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds |>.trans (by norm_num)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.mpr (Set.mem_Iio.mp hr)
    have hdiv : Filter.Tendsto (fun r : ℝ => (1 + r) / (1 - r))
        (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
      have hinv := Filter.Tendsto.comp tendsto_inv_nhdsGT_zero hden_pos
      simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hnum hinv
    exact Real.tendsto_log_atTop.comp hdiv
  · -- (5) Spiral bounds: 1/2 <= ||gamma(t)|| < 1 and 1/2 <= ||gamma'(t)||
    intro t ht
    have hr_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (t + 2) := by
      have hle : 1 / (t + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hr_lt : 1 - 1 / (t + 2) < 1 := by
      have : 0 < 1 / (t + 2) := by positivity
      linarith
    have hexp_norm : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hnorm_g : ‖puncSpiral t‖ = 1 - 1 / (t + 2) := by
      unfold puncSpiral
      rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [(puncSpiral_hasDeriv t ht).deriv, norm_mul, hexp_norm, mul_one]
    have him : (((1 / (t + 2) ^ 2 : ℝ) : ℂ) +
        ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I).im = 1 - 1 / (t + 2) := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    calc (1 / 2 : ℝ) ≤ 1 - 1 / (t + 2) := hr_ge
      _ ≤ |1 - 1 / (t + 2)| := le_abs_self _
      _ = |(((1 / (t + 2) ^ 2 : ℝ) : ℂ) + ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I).im| := by rw [him]
      _ ≤ ‖((1 / (t + 2) ^ 2 : ℝ) : ℂ) + ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I‖ :=
          Complex.abs_im_le_norm _
  · -- (6) Infinite Euclidean arc length: T / 2 <= int_0^T ||gamma'(t)|| dt
    intro T hT
    have hcont_d : ContinuousOn (fun t : ℝ => ‖deriv puncSpiral t‖) (Set.Icc 0 T) := by
      have heq : Set.EqOn (fun t : ℝ => ‖deriv puncSpiral t‖)
          (fun t : ℝ => ‖((1 / (t + 2) ^ 2 : ℝ) : ℂ) + ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I‖)
          (Set.Icc 0 T) := fun t ht => by
        dsimp only
        rw [(puncSpiral_hasDeriv t ht.1).deriv, norm_mul, Complex.norm_exp]
        have hre : ((t : ℂ) * Complex.I).re = 0 := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [hre, Real.exp_zero, mul_one]
      refine ContinuousOn.congr ?_ heq
      refine ContinuousOn.norm (ContinuousOn.add ?_ (ContinuousOn.mul ?_ continuousOn_const))
      · exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
            fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
      · exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.sub (continuousOn_const.div (continuousOn_id.add continuousOn_const)
            fun t ht => by linarith [ht.1]))
    have hmono := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hcont_d.intervalIntegrable_of_Icc hT)
      fun t ht => by
        rw [(puncSpiral_hasDeriv t ht.1).deriv, norm_mul, Complex.norm_exp]
        have hre : ((t : ℂ) * Complex.I).re = 0 := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [hre, Real.exp_zero, mul_one]
        have hr_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (t + 2) := by
          have : 1 / (t + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [ht.1])
          linarith
        have him : (((1 / (t + 2) ^ 2 : ℝ) : ℂ) +
            ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I).im = 1 - 1 / (t + 2) := by
          rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        calc (1 / 2 : ℝ) ≤ |1 - 1 / (t + 2)| := le_trans hr_ge (le_abs_self _)
          _ = |(((1 / (t + 2) ^ 2 : ℝ) : ℂ) + ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I).im| := by rw [him]
          _ ≤ ‖((1 / (t + 2) ^ 2 : ℝ) : ℂ) + ((1 - 1 / (t + 2) : ℝ) : ℂ) * Complex.I‖ :=
              Complex.abs_im_le_norm _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith
