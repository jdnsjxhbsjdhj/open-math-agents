import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2

-- Reduction wp-generalized-riemann-hypothesis-for-selberg-class.R2.H2.R2 of step wp-generalized-riemann-hypothesis-for-selberg-class.R2.H2
-- Credit: @erubboli

/-!
A prime-sum criterion. Apply Abel summation to the logarithmic derivative,
not to an inverse series. Subtract the linear main term before taking the
Mellin transform. The remainder is holomorphic to the right of the
critical line. On a disc there a primitive gives an integrating factor;
clearing powers of s - 1 lets the identity continue across the pole.

The two inputs separate prime coefficients from higher prime powers.
The square-root-scale errors are hypotheses, not consequences asserted
here. No assumption on the location of zeros is used in the transfer.
-/

namespace OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2_H2_R2

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class
open Complex Filter Set Topology Asymptotics MeasureTheory

/-- A prime number theorem with error on every scale above the square root. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ b : ℕ → ℂ, (∀ n, ¬ IsPrimePow n → b n = 0) →
    (∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = exp (LSeries b s)) →
    ∃ m : ℕ, ∀ σ : ℝ, 1/2 < σ →
      (fun t : ℝ => (∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, LSeries.logMul b n) -
        (m : ℂ) * t) =O[atTop] (fun t : ℝ => t^σ)

/-- A corresponding estimate for the terms supported on higher powers. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ b : ℕ → ℂ, (∀ n, ¬ IsPrimePow n → b n = 0) →
    (∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = exp (LSeries b s)) →
    ∀ σ : ℝ, 1/2 < σ →
      (fun t : ℝ => ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => ¬ n.Prime), LSeries.logMul b n)
        =O[atTop] (fun t : ℝ => t^σ)

lemma local_error (c : ℕ → ℂ) (m : ℕ) :
    LocallyIntegrableOn ((Ioi (1:ℝ)).indicator (fun t =>
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n) - (m : ℂ) * t)) (Ioi 0) := by
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro K _ hk
  obtain ⟨B,hB⟩ := hk.bddAbove
  let A := fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, c i
  have hm : Measurable (fun t : ℝ => A ⌊t⌋₊) := (measurable_of_countable A).comp Nat.measurable_floor
  have ha : IntegrableOn (fun t : ℝ => A ⌊t⌋₊) K := by
    refine IntegrableOn.of_bound hk.measure_lt_top hm.aestronglyMeasurable
      (∑ i ∈ Finset.Icc 1 ⌊B⌋₊, ‖c i‖) ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with t ht
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.floor_mono (hB ht))) (fun _ _ _ => norm_nonneg _))
  have hc : Continuous (fun t : ℝ => (m : ℂ) * t) := by fun_prop
  exact (ha.sub (hc.continuousOn.integrableOn_compact hk)).indicator measurableSet_Ioi

lemma transform (c : ℕ → ℂ) (m : ℕ)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable c s)
    (h : ∀ σ : ℝ, 1/2 < σ → (fun t : ℝ => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n) -
        (m : ℂ) * t) =O[atTop] (fun t : ℝ => t^σ)) :
    ∃ J : ℂ → ℂ, (∀ s : ℂ, 1/2 < s.re → DifferentiableAt ℂ J s) ∧
      ∀ s : ℂ, 1 < s.re → LSeries c s = J s + (m : ℂ) / (s-1) := by
  let A (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n
  let R : ℝ → ℂ := (Ioi (1:ℝ)).indicator (fun t => A t - (m:ℂ)*t)
  have hloc : LocallyIntegrableOn R (Ioi 0) := local_error c m
  have top (σ : ℝ) (hσ : 1/2 < σ) : R =O[atTop] (fun t : ℝ => t^(-(-σ))) := by
    rw [neg_neg]
    apply (h σ hσ).congr'
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
      exact (indicator_of_mem (show t ∈ Ioi (1:ℝ) from ht) (fun t => A t - (m:ℂ)*t)).symm
    · exact EventuallyEq.rfl
  have bot (b : ℝ) : R =O[𝓝[>] 0] (fun t : ℝ => t^(-b)) := by
    apply IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht
    rw [show R t = 0 from indicator_of_notMem (show t ∉ Ioi (1:ℝ) from not_lt.mpr (le_of_lt ht)) _]
    simp
  have integral (s : ℂ) (hz : 1/2 < s.re) :
      MellinConvergent R (-s) ∧ DifferentiableAt ℂ (mellin R) (-s) := by
    obtain ⟨σ,hσ,hσs⟩ := exists_between hz
    have h' : (-s).re < -σ := by simp [hσs]
    exact ⟨mellinConvergent_of_isBigO_rpow hloc (top σ hσ) h' (bot _) (sub_one_lt _),
      mellin_differentiableAt_of_isBigO_rpow hloc (top σ hσ) h' (bot _) (sub_one_lt _)⟩
  have growth : (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, c i) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    have hlin : (fun t : ℝ => (m:ℂ)*t) =O[atTop] (fun t : ℝ => t^(1:ℝ)) := by
      apply IsBigO.of_bound ‖(m:ℂ)‖
      exact Eventually.of_forall fun t => by simp
    have ha := ((h 1 (by norm_num)).add hlin).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Nat.floor_natCast, sub_add_cancel] using ha
  refine ⟨fun s => m + s * mellin R (-s), ?_, ?_⟩
  · intro s hz
    exact (differentiableAt_const _).add (differentiableAt_id.mul
      ((integral s hz).2.comp s differentiableAt_id.neg))
  intro s hz
  have hz0 : s ≠ 1 := by rintro rfl; simp at hz
  have hneg : (-s).re < -1 := by simpa using hz
  let g (t : ℝ) := (t:ℂ)^(-s-1) * R t
  have hi : IntegrableOn g (Ioi 1) := by
    have h0 := (integral s (by linarith)).1
    simp only [MellinConvergent, smul_eq_mul] at h0
    exact h0.mono_set (Ioi_subset_Ioi (by norm_num))
  have hid : (∫ t in Ioi (1:ℝ), g t) = mellin R (-s) := by
    have he : g = (Ioi (1:ℝ)).indicator g := by
      ext t
      by_cases ht : t ∈ Ioi (1:ℝ)
      · rw [indicator_of_mem ht]
      · simp only [indicator_of_notMem ht, g, R, mul_zero]
    change _ = ∫ t in Ioi (0:ℝ), g t
    conv_rhs => rw [he, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  rw [LSeries_eq_mul_integral _ zero_le_one hz (hs s hz) growth]
  have hmain : IntegrableOn (fun t : ℝ => (m:ℂ) * (t:ℂ)^(-s)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hneg zero_lt_one).const_mul _
  have eq : (∫ t in Ioi (1:ℝ), A t * (t:ℂ)^(-(s+1))) =
      ∫ t in Ioi (1:ℝ), g t + (m:ℂ) * (t:ℂ)^(-s) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht' : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by have : 1 < t := ht; linarith)
    have hpow : (t:ℂ)^(-s) = (t:ℂ)^(-s-1) * t := by
      simpa using (cpow_add (-s-1) 1 ht')
    dsimp only [g,R]
    rw [indicator_of_mem ht, show -(s+1) = -s-1 by ring, hpow]
    ring
  change s * (∫ t in Ioi (1:ℝ), A t * (t:ℂ)^(-(s+1))) = _
  rw [eq, integral_add hi hmain, hid, integral_const_mul, integral_Ioi_cpow_of_lt hneg zero_lt_one]
  rw [ofReal_one, one_cpow, show -s+1 = -(s-1) by ring]
  field_simp [sub_ne_zero.mpr hz0]
  ring

lemma continue_nonzero (F : ℂ → ℂ) (b : ℕ → ℂ)
    (euler : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = exp (LSeries b s))
    (k : ℕ) (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (hF : ∀ s : ℂ, s ≠ 1 → G s = (s-1)^k * F s)
    (m : ℕ) (J : ℂ → ℂ) (hJ : ∀ s : ℂ, 1/2 < s.re → DifferentiableAt ℂ J s)
    (eq : ∀ s : ℂ, 1 < s.re → LSeries (LSeries.logMul b) s = J s + (m:ℂ)/(s-1))
    (z : ℂ) (hz : 1/2 < z.re) (hz' : z.re < 1) : F z ≠ 0 := by
  let c := z + 1
  let r := (z.re + 3/2)/2
  let D := Metric.ball c r
  have hr : 1 < r := by unfold r; linarith
  have hzc : 1 < c.re := by simp [c]; linarith
  have hc : c ∈ D := Metric.mem_ball_self (by linarith : 0 < r)
  have hzD : z ∈ D := by simpa [D,c,Metric.mem_ball,dist_eq_norm] using hr
  have inside (s : ℂ) (hs : s ∈ D) : 1/2 < s.re := by
    have hd : ‖s-c‖ < r := by simpa [D,Metric.mem_ball,dist_eq_norm] using hs
    have ha := (abs_lt.mp ((abs_re_le_norm (s-c)).trans_lt hd)).1
    dsimp [r,c,sub_re] at ha
    linarith
  have diff : DifferentiableOn ℂ J D := fun s hs => (hJ s (inside s hs)).differentiableWithinAt
  obtain ⟨P,hP⟩ := diff.isExactOn_ball
  have hPo : DifferentiableOn ℂ P D := fun s hs => (hP s hs).differentiableAt.differentiableWithinAt
  let A (s : ℂ) := (s-1)^m * exp (LSeries b s + P s)
  have hσ : LSeries.abscissaOfAbsConv b ≤ ((1:ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => (euler y hy).1
  have hd (s : ℂ) (hs : s ∈ D) (hs1 : 1 < s.re) : HasDerivAt A 0 s := by
    have he : s ≠ 1 := by rintro rfl; simp at hs1
    have hs0 : s-1 ≠ 0 := sub_ne_zero.mpr he
    have hL := LSeries_hasDerivAt (f := b) (s := s) (hσ.trans_lt (EReal.coe_lt_coe_iff.mpr hs1))
    have H := (((hasDerivAt_id' s).sub_const 1).pow m).mul ((hL.add (hP s hs)).cexp)
    rw [eq s hs1] at H
    convert H using 1 <;> try rfl
    simp only [Pi.pow_apply, Pi.add_apply, mul_one]
    cases m with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp
      ring
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.isOpen_ball.mem_nhds hc) ((isOpen_re_gt 1).mem_nhds hzc))
  have hdc (s : ℂ) (hs : s ∈ Metric.ball c δ) : HasDerivAt A 0 s := hd s (sub hs).1 (sub hs).2
  have hconst (s : ℂ) (hs : s ∈ Metric.ball c δ) : A s = A c :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c δ).isPreconnected
      (fun t ht => (hdc t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hdc t ht).deriv) hs (Metric.mem_ball_self hδ)
  let lhs (s : ℂ) := (s-1)^m * G s * exp (P s)
  let rhs (s : ℂ) := (s-1)^k * A c
  have ha : AnalyticOnNhd ℂ lhs D := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    unfold lhs
    fun_prop
  have hb : AnalyticOnNhd ℂ rhs D := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    unfold rhs
    fun_prop
  have near : lhs =ᶠ[𝓝 c] rhs := by
    filter_upwards [Metric.ball_mem_nhds c hδ] with s hs
    have hs1 : 1 < s.re := (sub hs).2
    have he : s ≠ 1 := by rintro rfl; simp at hs1
    unfold lhs rhs
    rw [hF s he, (euler s hs1).2, ← hconst s hs]
    unfold A
    rw [exp_add]
    ring
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
  have hc1 : c ≠ 1 := fun he => by rw [he] at hzc; simp at hzc
  have h := ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball c r).isPreconnected hc near hzD
  intro hzero
  unfold lhs rhs A at h
  rw [hF z hz1, hzero, mul_zero, mul_zero, zero_mul] at h
  exact (mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr hz1))
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hc1)) (exp_ne_zero _))) h.symm

theorem main : H1 → H2 → OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2.H2 := by
  intro hp hpp a F hF _ z hz hz'
  obtain ⟨k,G,hG,he,_⟩ := hF.2.2.1
  obtain ⟨b,_,_,hsupport,_,euler⟩ := hF.2.2.2.2.2
  obtain ⟨m,hprime⟩ := hp a F hF b hsupport euler
  have hpow := hpp a F hF b hsupport euler
  have hσ : LSeries.abscissaOfAbsConv b ≤ ((1:ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => (euler y hy).1
  have hs (s : ℂ) (ht : 1 < s.re) : LSeriesSummable (LSeries.logMul b) s :=
    LSeriesSummable_logMul_of_lt_re (hσ.trans_lt (EReal.coe_lt_coe_iff.mpr ht))
  have hsum (σ : ℝ) (h : 1/2 < σ) :
      (fun t : ℝ => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, LSeries.logMul b n) -
        (m:ℂ)*t) =O[atTop] (fun t : ℝ => t^σ) := by
    apply ((hprime σ h).add (hpow σ h)).congr_left
    intro t
    rw [sub_add_eq_add_sub, Finset.sum_filter_add_sum_filter_not]
  obtain ⟨J,hJ,eq⟩ := transform _ m hs hsum
  exact continue_nonzero F b euler k G hG he m J hJ eq z hz hz'

end OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R2_H2_R2
