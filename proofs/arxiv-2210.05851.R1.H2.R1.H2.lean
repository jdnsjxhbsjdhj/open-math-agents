import OMAReductions.R_arxiv_2210_05851_R1_H2_R1

namespace OMA.P_arxiv_2210_05851_R1_H2_R1_H2

open MeasureTheory Set OMA.S_arxiv_2210_05851
open scoped ContDiff ENNReal

private lemma integrable_integrand {m : ℕ} {φ a : Domain m → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (unitDomain m)) (ha : ContDiff ℝ ∞ a)
    (hsupp : tsupport a ⊆ unitDomain m) (N : ℝ)
    {f : Space m → ℂ} (hf_meas : AEStronglyMeasurable f volume) (hf_norm : ∀ z, ‖f z‖ = 1)
    (x : Space (m + 1)) :
    Integrable (fun z => Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ))
      volume := by
  by_cases hx : x ∈ Metric.ball (0 : Space (m + 1)) 1
  · have h_open : IsOpen (Metric.ball (0 : Space m) 1) := Metric.isOpen_ball
    have h_a_cont : Continuous (fun z : Space m => a (x, z)) :=
      ha.continuous.comp (continuous_const.prodMk continuous_id)
    have h_a_supp : Function.support (fun z : Space m => a (x, z)) ⊆ Metric.ball (0 : Space m) 1 := by
      intro z hz
      have : (x, z) ∈ tsupport a := subset_tsupport a (by simpa [Function.mem_support] using hz)
      exact (hsupp this).2
    have h_a_int : Integrable (fun z : Space m => ‖a (x, z)‖) volume := by
      refine (h_a_cont.norm.integrable_of_hasCompactSupport ?_)
      have hts : tsupport (fun z : Space m => ‖a (x, z)‖) ⊆ Metric.closedBall (0 : Space m) 1 := by
        refine closure_minimal (fun z hz => Metric.ball_subset_closedBall (h_a_supp ?_))
          Metric.isClosed_closedBall
        simpa [Function.mem_support] using hz
      exact (isCompact_closedBall (0 : Space m) 1).of_isClosed_subset isClosed_closure hts
    have h_meas : AEStronglyMeasurable
        (fun z : Space m => Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ))
        volume := by
      have h_eq : (fun z : Space m =>
          Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)) =
          (Metric.ball (0 : Space m) 1).indicator (fun z =>
            Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)) := by
        funext z
        by_cases hz : z ∈ Metric.ball (0 : Space m) 1
        · simp [hz]
        · have haz : a (x, z) = 0 := by
            by_contra hne
            exact hz (h_a_supp (by simpa [Function.mem_support] using hne))
          simp [hz, haz]
      rw [h_eq]
      have hφ_cont : ContinuousOn (fun z : Space m => φ (x, z)) (Metric.ball (0 : Space m) 1) := by
        refine hφ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn ?_
        intro z hz
        exact ⟨hx, hz⟩
      have hexp_cont : ContinuousOn
          (fun z : Space m => Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)))
          (Metric.ball (0 : Space m) 1) :=
        Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))
      have h_eq2 : (Metric.ball (0 : Space m) 1).indicator (fun z =>
          Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)) =
          fun z => (Metric.ball (0 : Space m) 1).indicator
            (fun w => Complex.exp (Complex.I * (N : ℂ) * (φ (x, w) : ℂ))) z * f z * (a (x, z) : ℂ) := by
        funext z
        by_cases hz : z ∈ Metric.ball (0 : Space m) 1 <;> simp [hz]
      rw [h_eq2]
      exact (((aestronglyMeasurable_indicator_iff h_open.measurableSet).mpr
        (hexp_cont.aestronglyMeasurable h_open.measurableSet)).mul hf_meas).mul
        (Complex.continuous_ofReal.comp h_a_cont).aestronglyMeasurable
    refine Integrable.mono' h_a_int h_meas (Filter.Eventually.of_forall fun z => ?_)
    have he : ‖Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ))‖ = 1 := by
      rw [show Complex.I * (N : ℂ) * (φ (x, z) : ℂ) = ((N * φ (x, z) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [he, hf_norm z]
  · have hzero : (fun z : Space m =>
        Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ)) = 0 := by
      funext z
      have haz : a (x, z) = 0 := by
        by_contra hne
        have : (x, z) ∈ tsupport a := subset_tsupport a (by simpa [Function.mem_support] using hne)
        exact hx (hsupp this).1
      simp [haz]
    rw [hzero]
    exact integrable_zero _ _ _

private theorem h2_proof : OMA.R_arxiv_2210_05851_R1_H2_R1.H2 := by
  intro m φ a hφ ha hsupp N q hq B u v hu_meas hv_meas hu_norm hv_norm huB hvB
  have hfun : oscillatory φ a N (fun z => (u z + v z) / 2) =
      (2 : ℂ)⁻¹ • (oscillatory φ a N u + oscillatory φ a N v) := by
    funext x
    have hi_u := integrable_integrand hφ ha hsupp N hu_meas hu_norm x
    have hi_v := integrable_integrand hφ ha hsupp N hv_meas hv_norm x
    simp only [Pi.smul_apply, Pi.add_apply, oscillatory, smul_eq_mul]
    rw [← integral_add hi_u hi_v, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  have h_aem_osc : ∀ (f : Space m → ℂ), AEStronglyMeasurable f volume → (∀ z, ‖f z‖ = 1) →
      AEStronglyMeasurable (oscillatory φ a N f) volume := by
    intro f hf_m _hf_n
    change AEStronglyMeasurable
      (fun x : Space (m + 1) => ∫ z : Space m,
        Complex.exp (Complex.I * (N : ℂ) * (φ (x, z) : ℂ)) * f z * (a (x, z) : ℂ) ∂volume)
      (volume : Measure (Space (m + 1)))
    have hprod_m : AEStronglyMeasurable
        (fun p : Domain m => Complex.exp (Complex.I * (N : ℂ) * (φ p : ℂ)) * f p.2 * (a p : ℂ))
        ((volume : Measure (Space (m + 1))).prod (volume : Measure (Space m))) := by
      have h_eq : (fun p : Domain m =>
          Complex.exp (Complex.I * (N : ℂ) * (φ p : ℂ)) * f p.2 * (a p : ℂ)) =
          (unitDomain m).indicator (fun p : Domain m =>
            Complex.exp (Complex.I * (N : ℂ) * (φ p : ℂ)) * f p.2 * (a p : ℂ)) := by
        funext p
        by_cases hp : p ∈ unitDomain m
        · simp [hp]
        · have hap : a p = 0 := by
            by_contra hne
            exact hp (hsupp (subset_tsupport a (by simpa [Function.mem_support] using hne)))
          simp [hp, hap]
      rw [h_eq]
      have h_eq2 : (unitDomain m).indicator (fun p : Domain m =>
          Complex.exp (Complex.I * (N : ℂ) * (φ p : ℂ)) * f p.2 * (a p : ℂ)) =
          fun p => (unitDomain m).indicator
            (fun q => Complex.exp (Complex.I * (N : ℂ) * (φ q : ℂ))) p * f p.2 * (a p : ℂ) := by
        funext p
        by_cases hp : p ∈ unitDomain m <;> simp [hp]
      rw [h_eq2]
      have hexp_on : ContinuousOn
          (fun p : Domain m => Complex.exp (Complex.I * (N : ℂ) * (φ p : ℂ))) (unitDomain m) :=
        Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ.continuousOn))
      have hm_u : MeasurableSet (unitDomain m) :=
        (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
      exact (((aestronglyMeasurable_indicator_iff hm_u).mpr
        (hexp_on.aestronglyMeasurable hm_u)).mul hf_m.comp_snd).mul
        (Complex.continuous_ofReal.comp ha.continuous).aestronglyMeasurable
    exact hprod_m.integral_prod_right'
  rw [hfun]
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  calc eLpNorm ((2 : ℂ)⁻¹ • (oscillatory φ a N u + oscillatory φ a N v))
        (ENNReal.ofReal q) volume
      = ‖(2 : ℂ)⁻¹‖ₑ * eLpNorm (oscillatory φ a N u + oscillatory φ a N v)
          (ENNReal.ofReal q) volume := eLpNorm_const_smul (2 : ℂ)⁻¹ _ _ _
    _ ≤ ‖(2 : ℂ)⁻¹‖ₑ * (eLpNorm (oscillatory φ a N u) (ENNReal.ofReal q) volume +
          eLpNorm (oscillatory φ a N v) (ENNReal.ofReal q) volume) := by
        exact mul_le_mul_of_nonneg_left
          (eLpNorm_add_le (h_aem_osc u hu_meas hu_norm) (h_aem_osc v hv_meas hv_norm) hq1) zero_le
    _ ≤ ‖(2 : ℂ)⁻¹‖ₑ * (B + B) := by
        exact mul_le_mul_of_nonneg_left (add_le_add huB hvB) zero_le
    _ = B := by
        have h2 : ‖(2 : ℂ)⁻¹‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
          simp [enorm_eq_nnnorm]
        rw [h2, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end OMA.P_arxiv_2210_05851_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2210_05851_R1_H2_R1.H2 :=
  OMA.P_arxiv_2210_05851_R1_H2_R1_H2.h2_proof
