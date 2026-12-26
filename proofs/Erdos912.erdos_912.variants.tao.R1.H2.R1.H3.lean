import OMAReductions.R_Erdos912_erdos_912_variants_tao_R1_H2_R1
/-! The quotient occupancy integral via a Gaussian primitive. -/
open Filter Finset MeasureTheory Real
noncomputable section

private def g (x : ℝ) := exp (-2 * x ^ 2)
private def f (x : ℝ) := 1 - g x⁻¹
private def G (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
private def F (x : ℝ) := x * f x - 4 * G x⁻¹

private lemma dG (x : ℝ) : HasDerivAt G (g x) x := by
  have hc : Continuous g := by unfold g; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma dF (x : ℝ) (hx : 0 < x) : HasDerivAt F (f x) x := by
  have hi := (hasDerivAt_id' x).inv hx.ne'
  have he := (((hi.pow 2).const_mul (-2 : ℝ)).exp).const_sub 1
  convert! ((hasDerivAt_id' x).mul he).sub (((dG x⁻¹).comp x hi).const_mul 4) using 1
  all_goals try rfl
  simp [f, g]
  field_simp
  <;> ring

private lemma bounds (x : ℝ) : 0 ≤ f x ∧ f x ≤ 1 ∧ f x ≤ 2 * x⁻¹ ^ 2 := by
  unfold f g
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x⁻¹])),
    sub_le_self _ (exp_pos _).le, by linarith [add_one_le_exp (-2 * x⁻¹ ^ 2)]⟩

private lemma compareSum (n : ℕ) (hn : 1 ≤ n) (w : ℝ) (hw : 0 < w) :
    F (n * w) - F w ≤ (∑ k ∈ Icc 1 n, f (k * w)) * w ∧
    (∑ k ∈ Icc 1 n, f (k * w)) * w ≤ F (n * w) - F w + w := by
  let h (x : ℝ) := f (x * w)
  have ha : AntitoneOn h (Set.Icc (↑(1 : ℕ) : ℝ) n) := by
    intro x hx y hy hxy
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    unfold h f g
    apply sub_le_sub_left
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by norm_num)
    exact pow_le_pow_left₀ (by have : 0 < y := hx'.trans_le hxy; positivity)
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hxy hw.le)) _
  have hi : (∫ x in (↑(1 : ℕ) : ℝ)..n, h x) * w = F (n * w) - F w := by
    unfold h
    rw [intervalIntegral.integral_comp_mul_right f hw.ne', smul_eq_mul, Nat.cast_one,
      one_mul, mul_comm _ w, mul_inv_cancel_left₀ hw.ne']
    have hw' : w ≤ n * w := le_mul_of_one_le_left hw.le (by exact_mod_cast hn)
    have hp : ∀ x ∈ Set.uIcc w (n * w), 0 < x := by
      rw [Set.uIcc_of_le hw']
      exact fun x hx => hw.trans_le hx.1
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => dF x (hp x hx))
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx' := hp x hx
    unfold f g
    fun_prop (disch := positivity)
  have hl := ha.integral_le_sum_Ico hn
  have hu := ha.sum_le_integral_Ico hn
  have eq : Icc 1 n = Ico 1 (n+1) := by ext; simp
  rw [eq, ← hi]
  change _ ≤ (∑ k ∈ Ico 1 (n+1), h k) * w ∧ (∑ k ∈ Ico 1 (n+1), h k) * w ≤ _
  constructor
  · rw [sum_Ico_succ_top hn]
    exact mul_le_mul_of_nonneg_right (hl.trans (le_add_of_nonneg_right (bounds _).1)) hw.le
  · rw [sum_eq_sum_Ico_succ_bot (show 1 < n+1 by omega), ← sum_Ico_add (fun k : ℕ => h k) 1 n 1]
    simp only [Nat.add_comm 1]
    have hh : h 1 ≤ 1 := (bounds _).2.1
    rw [Nat.cast_one] at hu
    rw [Nat.cast_one, add_mul]
    linarith [mul_le_mul_of_nonneg_right hu hw.le, mul_le_mul_of_nonneg_right hh hw.le]

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1.H3 := by
  let w (n : ℕ) := √(log n / n)
  let b (n : ℕ) := n * w n
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hw : Tendsto w atTop (nhds 0) := by
    simpa [w] using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn).sqrt
  have hp : ∀ᶠ n in atTop, 0 < w n := by
    filter_upwards [eventually_gt_atTop 1] with n h
    have h' : (1 : ℝ) < n := by exact_mod_cast h
    have := log_pos h'
    unfold w
    positivity
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_sqrt_atTop.comp hn)
    filter_upwards [(tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1),
      eventually_gt_atTop 0] with n hl hn'
    change 1 ≤ log (n : ℝ) at hl
    change √(n : ℝ) ≤ n * √(log n / n)
    have h : (0 : ℝ) < n := by exact_mod_cast hn'
    rw [sqrt_div (by linarith), ← mul_div_assoc, le_div_iff₀ (by positivity),
      mul_self_sqrt h.le]
    exact le_mul_of_one_le_right h.le (one_le_sqrt.mpr hl)
  have small : Tendsto (fun n => w n * f (w n)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw ?_ ?_
    · exact hp.mono fun n h => mul_nonneg h.le (bounds _).1
    · exact hp.mono fun n h => mul_le_of_le_one_right h.le (bounds _).2.1
  have big : Tendsto (fun n => b n * f (b n)) atTop (nhds 0) := by
    have ht := (tendsto_const_nhds (x := (2 : ℝ))).mul hb.inv_tendsto_atTop
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact (hb.eventually (eventually_gt_atTop 0)).mono fun n h => mul_nonneg h.le (bounds _).1
    · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n h
      apply (mul_le_mul_of_nonneg_left (bounds (b n)).2.2 h.le).trans
      change b n * (2 * (b n)⁻¹ ^ 2) ≤ 2 * (b n)⁻¹
      exact le_of_eq (by field_simp)
  have hg : Tendsto (fun n => G (w n)⁻¹) atTop (nhds (√(π / 2) / 2)) := by
    rw [← integral_gaussian_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).integrableOn
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hw, hp⟩))
  have hz : Tendsto (fun n => G (b n)⁻¹) atTop (nhds 0) := by
    simpa [Function.comp_def, G] using (dG 0).continuousAt.tendsto.comp hb.inv_tendsto_atTop
  have lim : Tendsto (fun n => F (b n) - F (w n)) atTop (nhds (√(2 * π))) := by
    have e : 0 - 4 * (0 : ℝ) - (0 - 4 * (√(π / 2) / 2)) = √(2 * π) := by
      rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num),
        sqrt_sq (by norm_num)]
      ring
    rw [← e]
    exact (big.sub (hz.const_mul 4)).sub (small.sub (hg.const_mul 4))
  have upper := lim.add hw
  rw [add_zero] at upper
  unfold OMA.R_Erdos912_erdos_912_variants_tao_R1_H2_R1.H3
  simp only [div_eq_mul_inv (-2 : ℝ), ← inv_pow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim upper ?_ ?_
  · filter_upwards [hp, eventually_ge_atTop 1] with n h hn'
    exact (compareSum n hn' _ h).1
  · filter_upwards [hp, eventually_ge_atTop 1] with n h hn'
    exact (compareSum n hn' _ h).2
