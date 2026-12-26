import OMAReductions.R_oeis_a215970_R1_H2_R1

open Filter Real OMA.S_oeis_a215970
open scoped Topology

private lemma li_deriv {x : ℝ} (hx : 2 < x) : HasDerivAt Li (1 / log x) x := by
  have hc : ContinuousOn (fun t : ℝ => 1 / log t) (Set.Icc 2 x) :=
    continuousOn_const.div (continuousOn_id.log fun t ht => by
      change t ≠ 0; linarith [ht.1]) (fun t ht => (log_pos (by linarith [ht.1] : 1 < t)).ne')
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (show ContinuousOn (fun t : ℝ => 1 / log t) (Set.uIcc 2 x) by
      rwa [Set.uIcc_of_le hx.le]).intervalIntegrable
  · exact (measurable_const.div measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact continuousAt_const.div (continuousAt_log (by linarith)) (log_pos (by linarith : 1 < x)).ne'

-- A positive leading coefficient makes a Li(x) + b x/log x eventually increasing.
-- Its constant lower bound disappears after multiplication by log x / x.
private lemma compare_li (a b : ℝ) (h : 0 < a + b) :
    ∀ᶠ x : ℝ in atTop, 0 < a * (log x * Li x / x) + b := by
  let c := b - (a + b) / 2
  let F (x : ℝ) := a * Li x + c * (x / log x)
  have ht : Tendsto (fun x => (a + c) * log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by unfold c; linarith)
  obtain ⟨r, hr⟩ := eventually_atTop.1 ((eventually_gt_atTop (2 : ℝ)).and
    (ht.eventually (eventually_gt_atTop c)))
  have hd (x : ℝ) (hx : r ≤ x) : HasDerivAt F (((a + c) * log x - c) / (log x)^2) x := by
    have hx' := (hr x hx).1
    have hn : x ≠ 0 := by linarith
    have hl := (log_pos (by linarith : 1 < x)).ne'
    convert ((li_deriv hx').const_mul a).add (((hasDerivAt_id' x).div (hasDerivAt_log hn) hl).const_mul c) using 1
    all_goals first | rfl | (field_simp <;> ring)
  have hm : MonotoneOn F (Set.Ici r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' : r ≤ x := interior_subset hx
    rw [(hd x hx').deriv]
    exact div_nonneg (sub_nonneg.mpr (hr x hx').2.le) (sq_nonneg _)
  have hz : Tendsto (fun x => F r * (log x / x)) atTop (𝓝 0) := by
    simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (F r)
  filter_upwards [eventually_ge_atTop r, hz.eventually (lt_mem_nhds (show c - b < 0 by unfold c; linarith))] with x hx he
  have hx' := (hr x hx).1
  have hp : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  have hu := mul_le_mul_of_nonneg_right (hm (Set.mem_Ici.mpr le_rfl) hx hx) (div_pos hl hp).le
  have heq : F x * (log x / x) = a * (log x * Li x / x) + c := by
    unfold F; field_simp
  change c - b < F r * (log x / x) at he
  linarith

theorem OMA.solution : OMA.R_oeis_a215970_R1_H2_R1.H3 := by
  have ht : Tendsto (fun x : ℝ => log x * Li x / x) atTop (𝓝 1) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      filter_upwards [compare_li 1 (-b) (by linarith)] with x hx using by linarith
    · intro b hb
      filter_upwards [compare_li (-1) b (by linarith)] with x hx using by linarith
  refine ((ht.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10))).div_const (log 10)).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, log_pow]
  have hl := log_pos (by norm_num : (1 : ℝ) < 10)
  field_simp
