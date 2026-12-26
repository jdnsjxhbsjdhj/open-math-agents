import OMAStatements.S_mo_491064
import Mathlib

-- Problem: mo-491064
-- Upstream: https://mathoverflow.net/questions/491064
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter Topology OMA.S_mo_491064

theorem OMA.solution : type_of% @OMA.S_mo_491064.main := by
  intro f hf z hz
  change ‖z‖ < 1 at hz
  obtain ⟨r, hr, hr1⟩ := exists_between hz
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  change Integrable f μ at hf
  let u := fun t : ℝ => Complex.exp (Complex.I * (t : ℂ))
  have hu (t : ℝ) : ‖u t‖ = 1 := by simp [u, Complex.norm_exp]
  have um : AEStronglyMeasurable u μ := by
    have hc : Continuous u := by unfold u; fun_prop
    exact hc.aestronglyMeasurable
  let s := {w : ℂ | ‖w‖ < r}
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds hr
  have hd (w : ℂ) (hw : w ∈ s) (t : ℝ) : 1 - r ≤ ‖u t - w‖ := by
    change ‖w‖ < r at hw
    linarith [norm_sub_norm_le (u t) w, hu t]
  let F := fun w : ℂ => fun t : ℝ => f t / (u t - w) * (Complex.I * u t)
  let D := fun w : ℂ => fun t : ℝ => f t / (u t - w)^2 * (Complex.I * u t)
  have hm (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    (hf.aemeasurable.div (um.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable.mul
      (aestronglyMeasurable_const.mul um)
  have hi : Integrable (F z) μ := by
    refine (hf.norm.div_const (1 - r)).mono' (hm z) (Eventually.of_forall fun t => ?_)
    simp only [F, norm_mul, norm_div, Complex.norm_I, hu, mul_one]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hr1) (hd z hr t)
  have dm : AEStronglyMeasurable (D z) μ :=
    (hf.aemeasurable.div ((um.aemeasurable.sub aemeasurable_const).pow_const (2 : ℕ))).aestronglyMeasurable.mul
      (aestronglyMeasurable_const.mul um)
  have hb : ∀ᵐ t ∂μ, ∀ w ∈ s, ‖D w t‖ ≤ ‖f t‖ / (1 - r)^2 := by
    refine Eventually.of_forall fun t w hw => ?_
    simp only [D, norm_mul, norm_div, norm_pow, Complex.norm_I, hu, mul_one]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (sub_nonneg.mpr hr1.le) (hd w hw t) 2)
  have hdiff : ∀ᵐ t ∂μ, ∀ w ∈ s, HasDerivAt (F · t) (D w t) w := by
    refine Eventually.of_forall fun t w hw => ?_
    have hn := norm_pos_iff.mp ((sub_pos.mpr hr1).trans_le (hd w hw t))
    simpa [F, D] using (((hasDerivAt_const w (f t)).div
      ((hasDerivAt_id' w).const_sub (u t)) hn).mul_const (Complex.I * u t))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall hm) hi dm hb (hf.norm.div_const ((1 - r)^2)) hdiff).2
  unfold cauchyTransform
  simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  exact (h.differentiableAt.const_mul _).differentiableWithinAt
