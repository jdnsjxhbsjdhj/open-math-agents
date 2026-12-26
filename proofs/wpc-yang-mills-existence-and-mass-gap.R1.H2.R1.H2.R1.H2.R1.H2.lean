import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H2.R1
-- Credit: @EugeneDraitsev
-- H2 := ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ] (s : ℝ), 0 < s →     (∫ p, Real.exp (-s * |time p|) ∂μ) ≤ μ.real Set.univ / 16 →     ∃ t ∈ Set.Icc (0 : ℝ) (8*s),       (∫ p, Real.cos (time p * t) ∂μ) ≤ μ.real Set.univ / 2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set

/- The interval integration and Fubini setup is adapted from
   YMTime.cosine_escape by @William7743 (PR #80144).
   Here low frequencies are allowed, including an atom at zero. -/
namespace YMAverage

/- For related work, see @para1lel's LTS notes 3094785 and 3094788
   on the parent step (an averaging argument with a 2s window).
   The decreasing majorant below gives a 3s/4 window. -/
lemma exp_bound : Real.exp (4/3) ≤ 39/10 := by
  by_contra! h
  have hh := pow_lt_pow_left₀ h (by norm_num) (by decide : (3:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ) * (4/3) = ((4:ℕ):ℝ) * 1 by norm_num,
    Real.exp_nat_mul] at hh
  have ha := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  exact (not_lt_of_ge (by norm_num : (2.7182818286:ℝ)^4 ≤ (39/10)^3)) (hh.trans_le ha)

lemma tangent {y : ℝ} (hy : 4/3 ≤ y) :
    (4-y) * Real.exp y ≤ (39/5) * y := by
  have hp : 0 < y := by linarith
  let f (z : ℝ) := (4-z) * Real.exp z / z
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt f (-((z-2)^2 * Real.exp z) / z^2) z := by
    have d := (((hasDerivAt_id' z).const_sub 4).mul (Real.hasDerivAt_exp z)).div
      (hasDerivAt_id' z) hz.ne'
    convert d using 1 <;> first | rfl | (simp only [Pi.mul_apply]; ring)
  have hanti : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (f' := fun z => -((z-2)^2 * Real.exp z) / z^2)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z _
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  apply (div_le_iff₀ hp).mp
  refine (hanti (show (4/3:ℝ) ∈ Ioi 0 from by norm_num) hp hy).trans ?_
  unfold f
  linarith [exp_bound]

lemma one_frequency {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ t in Ioc (0 : ℝ) (3*s/4), Real.cos (x*t)) ≤
      (3*s/4) * (1/3 + 13/5 * Real.exp (-s * |x|)) := by
  have ht : 0 ≤ 3*s/4 := by positivity
  rcases le_total (s * |x|) (4/3) with h | h
  · have hsmall : 1/(39/10) ≤ Real.exp (-s * |x|) := by
      rw [neg_mul, Real.exp_neg, ← one_div (Real.exp _)]
      exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr h).trans
        exp_bound)
    calc
      _ ≤ ∫ _ : ℝ in Ioc 0 (3*s/4), (1:ℝ) := by
        have hi : Continuous (fun t : ℝ => Real.cos (x*t)) := by fun_prop
        exact integral_mono (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const measure_Ioc_lt_top.ne) (fun _ => Real.cos_le_one _)
      _ = 3*s/4 := by simp [Real.volume_real_Ioc_of_le ht]
      _ ≤ _ := le_mul_of_one_le_right ht (by linarith)
  · have hx : 0 < |x| := pos_of_mul_pos_right (by linarith : 0 < s * |x|) hs.le
    have hc (t : ℝ) : Real.cos (x*t) = Real.cos (|x| * t) := by
      rcases le_total 0 x with hp|hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn, neg_mul, Real.cos_neg]
    simp_rw [hc]
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_mul_left Real.cos hx.ne', integral_cos,
      mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
    calc
      _ ≤ |x|⁻¹ := mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
      _ ≤ _ := by
        rw [inv_le_iff_one_le_mul₀ hx, neg_mul, Real.exp_neg]
        have he := Real.exp_pos (s * |x|)
        field_simp
        nlinarith only [tangent h]

/-- A Laplace average controls a real-time test, with no support assumption. -/
theorem short_test (μ : Measure Spacetime) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s)
    (hl : (∫ p, Real.exp (-s * |time p|) ∂μ) ≤ μ.real univ / 16) :
    ∃ t ∈ Icc (0:ℝ) (3*s/4), (∫ p, Real.cos (time p * t) ∂μ) ≤ μ.real univ / 2 := by
  by_contra! h
  have hp := h 0 ⟨le_rfl, by positivity⟩
  simp only [mul_zero, Real.cos_zero, integral_const, smul_eq_mul, mul_one] at hp
  have hm : 0 < μ.real univ := by linarith
  let ν : Measure ℝ := volume.restrict (Ioc 0 (3*s/4))
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hi : Integrable (Function.uncurry (fun (t : ℝ) (p : Spacetime) =>
      Real.cos (time p * t))) (ν.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [time]
      fun_prop
    · exact Real.norm_eq_abs _ ▸ Real.abs_cos_le_one _
  have hlo : (∫ _ : ℝ, μ.real univ / 2 ∂ν) ≤
      ∫ t, ∫ p, Real.cos (time p * t) ∂μ ∂ν := by
    apply integral_mono_ae (integrable_const _) hi.integral_prod_left
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 3*s/4))]
      with t ht using (h t ⟨ht.1.le, ht.2⟩).le
  rw [integral_const, smul_eq_mul, integral_integral_swap hi] at hlo
  have hv : ν.real univ = 3*s/4 := by
    simp [ν, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by positivity : 0 ≤ 3*s/4)]
  rw [hv] at hlo
  have he : Integrable (fun p => Real.exp (-s * |time p|)) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
    · unfold time
      fun_prop
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (by positivity)
  have hc : Integrable (fun p => 1/3 + 13/5 * Real.exp (-s * |time p|)) μ :=
    (integrable_const _).add (he.const_mul _)
  have hhi := integral_mono hi.integral_prod_right (hc.const_mul (3*s/4))
    (fun p => one_frequency hs (time p))
  rw [integral_const_mul, integral_add (integrable_const _) (he.const_mul _),
    integral_const, smul_eq_mul, integral_const_mul] at hhi
  have hk := le_of_mul_le_mul_left (hlo.trans hhi) (by positivity : 0 < 3*s/4)
  linarith

end YMAverage

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro μ _ s hs hl
  obtain ⟨t, ht, ht'⟩ := YMAverage.short_test μ hs hl
  exact ⟨t, ⟨ht.1, ht.2.trans (by linarith)⟩, ht'⟩
