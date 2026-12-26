import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H2

open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
open MeasureTheory Set Filter Complex
open scoped Topology Interval ArithmeticFunction

noncomputable section

private lemma measurable_zeta : Measurable riemannZeta := by
  apply measurable_of_measurable_on_compl_singleton (a := 1)
  exact (continuousOn_iff_continuous_domRestrict.mp differentiableOn_riemannZeta.continuousOn).measurable

private lemma measurable_logDeriv_zeta : Measurable (logDeriv riemannZeta) :=
  (measurable_deriv riemannZeta).div measurable_zeta

private lemma near_point {z : ℂ} (hz : z ≠ 1) :
    IntegrableAtFilter (logDeriv riemannZeta) (𝓝 z) volume := by
  have ha : AnalyticAt ℂ riemannZeta z := analyticOn_riemannZeta z (by simpa using hz)
  have ht : analyticOrderAt riemannZeta z ≠ ⊤ := by
    apply analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (x := 2) (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (by norm_num) (by simpa using hz)
    rw [analyticOrderAt_eq_zero.mpr (Or.inr <| riemannZeta_ne_zero_of_one_le_re (by simp))]
    simp
  obtain ⟨g, hg, hgz, heq⟩ := ha.analyticOrderAt_ne_top.mp ht
  let n := analyticOrderNatAt riemannZeta z
  have hcont : ContinuousAt (logDeriv g) z := hg.deriv.continuousAt.div hg.continuousAt hgz
  have hgn : ∀ᶠ w in 𝓝 z, g w ≠ 0 := hg.continuousAt.eventually_ne hgz
  have hgd : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w := hg.eventually_analyticAt
  have hbound : ∀ᶠ w in 𝓝 z, ‖logDeriv g w‖ < ‖logDeriv g z‖ + 1 :=
    hcont.norm (Iio_mem_nhds (lt_add_one _))
  have hpt : ∀ᶠ w in 𝓝 z, (∀ᶠ v in 𝓝 w, riemannZeta v = (v-z)^n * g v) := by
    exact eventually_eventually_nhds.mpr heq
  have hball : ∀ᶠ w in 𝓝 z, ‖w - z‖ < 1 := by
    filter_upwards [show ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z 1 from
      Metric.ball_mem_nhds z (by norm_num)] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  obtain ⟨r, hr, hlocal⟩ := Metric.eventually_nhds_iff.mp (hgn.and (hgd.and (hbound.and (hpt.and hball))))
  have hrewrite (w : ℂ) (hw : w ∈ Metric.ball z r) (hwn : w ≠ z) :
      logDeriv riemannZeta w = (n : ℂ) / (w - z) + logDeriv g w := by
    obtain ⟨hn, hd, _, he, _⟩ := hlocal hw
    calc
      _ = logDeriv (fun v : ℂ => (v - z) ^ n * g v) w := (logDeriv_congr_nhds he).self_of_nhds
      _ = logDeriv (fun v : ℂ => (v - z) ^ n) w + logDeriv g w :=
        logDeriv_mul w (pow_ne_zero _ (sub_ne_zero.mpr hwn)) hn (by fun_prop) hd.differentiableAt
      _ = _ := by
        rw [logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v - z) w)]
        simp [logDeriv_apply, div_eq_mul_inv]
  let e : MeasurableEquiv ℂ ℂ := MeasurableEquiv.addRight z
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume z
  have hpre : e ⁻¹' Metric.ball z r = Metric.ball 0 r := by
    ext w
    simp [e, Metric.mem_ball, dist_eq_norm]
  have hI : IntegrableOn (fun w : ℂ => logDeriv riemannZeta (w + z)) (Metric.ball 0 r) := by
    apply integrableOn_ball_of_norm_le_rpow (C := (n : ℝ) + ‖logDeriv g z‖ + 1)
      (α := 1) (by simp) (by simp)
    · have hne := ae_restrict_of_ae (volume.ae_ne (0 : ℂ)) (s := Metric.ball (0 : ℂ) r)
      filter_upwards [ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet, hne] with w hw hn
      have hwz : w + z ∈ Metric.ball z r := by simpa [e, hpre] using (show w ∈ e ⁻¹' Metric.ball z r by simpa only [hpre])
      have hneq : w + z ≠ z := by simpa using hn
      rw [hrewrite _ hwz hneq, add_sub_cancel_right, Real.rpow_neg (norm_nonneg _), Real.rpow_one]
      have hw1 : ‖w‖ < 1 := by simpa using (hlocal hwz).2.2.2.2
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hn
      calc
        _ ≤ ‖(n : ℂ) / w‖ + ‖logDeriv g (w + z)‖ := norm_add_le _ _
        _ ≤ n / ‖w‖ + (‖logDeriv g z‖ + 1) := by
          rw [norm_div, Complex.norm_natCast]
          exact add_le_add_right (hlocal hwz).2.2.1.le _
        _ ≤ _ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hpos]
          have hh := mul_le_mul_of_nonneg_left hw1.le (by positivity : 0 ≤ ‖logDeriv g z‖ + 1)
          calc
            _ = n + (‖logDeriv g z‖ + 1) * ‖w‖ := by field_simp
            _ ≤ _ := by linarith
    · exact (measurable_logDeriv_zeta.comp (by fun_prop)).aestronglyMeasurable
  have hf := (he.integrableOn_comp_preimage e.measurableEmbedding
    (f := logDeriv riemannZeta) (s := Metric.ball z r)).mp (by simpa [e, hpre, Function.comp_def] using hI)
  exact ⟨_, Metric.ball_mem_nhds _ hr, hf⟩

private lemma near_all :
    LocallyIntegrableOn (logDeriv riemannZeta) ({1}ᶜ : Set ℂ) volume :=
  fun z hz => (near_point (by simpa using hz)).filter_mono nhdsWithin_le_nhds

private lemma norm_logDeriv_zeta_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖logDeriv riemannZeta s‖ ≤ C * Real.exp ((2 - s.re) * Real.log 2) := by
  let g (n : ℕ) := Λ (n + 2) * ((n : ℝ) + 2) ^ (-(2 : ℝ))
  let C := ∑' n, g n
  have hg : Summable g := by
    have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    have hsn := hs.norm.comp_injective (show Function.Injective (fun n : ℕ => n + 2) from
      fun _ _ h => Nat.add_right_cancel h)
    apply hsn.congr
    intro n
    simp only [Function.comp_apply, LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0)]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Complex.cpow_two, norm_pow, Complex.norm_natCast]
    simp [g, Nat.cast_add, div_eq_mul_inv]
  refine ⟨C, tsum_nonneg (fun _ => by dsimp [g]; positivity), ?_⟩
  intro s hs
  let c := Real.exp ((2 - s.re) * Real.log 2)
  let f (n : ℕ) : ℂ := (Λ (n + 2) : ℂ) / ((n : ℂ) + 2) ^ s
  have h1 : 1 < s.re := by linarith
  have hsg := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  rw [neg_div, ← logDeriv_apply] at hsg
  rw [← norm_neg, ← hsg, LSeries_def₀ (by simp)]
  have hS : Summable (fun n : ℕ => (Λ n : ℂ) / (n : ℂ) ^ s) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt h1
    exact h.congr (by intro n; by_cases h0 : n = 0 <;> simp [h0, LSeries.term_of_ne_zero])
  have hF : Summable f := by
    simpa [f, Nat.cast_add] using (summable_nat_add_iff 2).mpr hS
  rw [hS.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hS).tsum_eq_zero_add]
  have hz : (Λ 0 : ℝ) = 0 := by simp
  simp only [hz, ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_div,
    zero_add, show ∀ n : ℕ, n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
  change ‖∑' n, f n‖ ≤ C * c
  have hle (n : ℕ) : ‖f n‖ ≤ c * g n := by
    let x : ℝ := n + 2
    have hx : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx0 : 0 < x := by linarith
    have hb : x ^ (2 - s.re) ≤ c := by
      dsimp [c]
      rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
      simpa only [mul_comm (Real.log 2)] using
        mul_le_mul_of_nonpos_right (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx) (by linarith : 2 - s.re ≤ 0)
    have hz : ((n : ℂ) + 2) = (x : ℂ) := by simp [x]
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hz,
      norm_cpow_eq_rpow_re_of_nonneg hx0.le (by linarith)]
    calc
      _ = x ^ (2 - s.re) * g n := by
        change Λ (n + 2) / x ^ s.re = x ^ (2 - s.re) * (Λ (n + 2) * x ^ (-(2 : ℝ)))
        rw [mul_left_comm, ← Real.rpow_add hx0, show 2 - s.re + -(2 : ℝ) = -s.re by ring,
          Real.rpow_neg hx0.le, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by dsimp [g]; positivity)
  have hcg := hg.mul_left c
  have hfnorm : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hle hcg
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' n, c * g n := hfnorm.tsum_le_tsum hle hcg
    _ = _ := by rw [tsum_mul_left, mul_comm c C]

private lemma joint_integrability {a b : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ =>
      -(logDeriv riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I)).im)
      ((volume.restrict (Ioi (1 / 2 : ℝ))).prod (volume.restrict (Ioc a b))) := by
  let f (p : ℝ × ℝ) := -(logDeriv riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I)).im
  have hm : Measurable f := by
    have h := measurable_logDeriv_zeta
    unfold f
    fun_prop
  rw [Measure.prod_restrict]
  change IntegrableOn f _ _
  have hS : Ioi (1 / 2 : ℝ) = Ioc (1 / 2 : ℝ) 2 ∪ Ioi 2 := by
    ext x
    simp only [mem_Ioi, mem_Ioc, mem_union]
    constructor
    · intro hx
      exact (le_or_gt x 2).imp (fun h => ⟨hx, h⟩) id
    · rintro (h | h)
      · exact h.1
      · linarith
  rw [hS, union_prod]
  apply IntegrableOn.union
  · let K : Set ℂ := Icc (1 / 2 : ℝ) 2 ×ℂ Icc a b
    have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hsub : K ⊆ ({1}ᶜ : Set ℂ) := by
      intro s hs
      have hh : a ≤ s.im := hs.2.1
      intro h
      have he : s = 1 := h
      simp [he] at hh
      linarith
    have hKC : IntegrableOn (logDeriv riemannZeta) K := near_all.integrableOn_compact_subset hsub hK
    let e := Complex.measurableEquivRealProd.symm
    have he : MeasurePreserving e (volume.prod volume) volume := Complex.volume_preserving_equiv_real_prod.symm
    have hcomp := (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hKC
    have hcomp' : IntegrableOn (fun p : ℝ × ℝ => logDeriv riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (Icc (1 / 2 : ℝ) 2 ×ˢ Icc a b) (volume.prod volume) := by
      have he_apply (p : ℝ × ℝ) : e p = (p.1 : ℂ) + (p.2 : ℂ) * I :=
        Complex.equivRealProdCLM_symm_apply p
      have hpre : e ⁻¹' K = Icc (1 / 2 : ℝ) 2 ×ˢ Icc a b := by
        ext p
        simp only [K, mem_preimage, he_apply, mem_reProdIm, mem_prod, add_re,
          ofReal_re, ofReal_im, mul_I_re, mul_I_im, neg_zero, add_zero, add_im, zero_add]
      rw [hpre] at hcomp
      have hfun : logDeriv riemannZeta ∘ e =
          (fun p : ℝ × ℝ => logDeriv riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
        funext p
        exact congrArg (logDeriv riemannZeta) (he_apply p)
      rwa [hfun] at hcomp
    apply (hcomp'.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).integrable.mono
    · exact hm.aestronglyMeasurable
    · filter_upwards with p
      simpa [f] using Complex.abs_im_le_norm (logDeriv riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I))
  · rcases norm_logDeriv_zeta_tail with ⟨C, hC, hc⟩
    let g (x : ℝ) := C * Real.exp ((2 - x) * Real.log 2)
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hg : IntegrableOn g (Ioi 2) := by
      have haux (x : ℝ) : g x = (C * Real.exp (2 * Real.log 2)) * Real.exp (-(Real.log 2) * x) := by
        dsimp [g]
        rw [show (2 - x) * Real.log 2 = 2 * Real.log 2 + -(Real.log 2) * x by ring,
          Real.exp_add]
        ring
      rw [show g = _ from funext haux]
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 2).const_mul _
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) := integrableOn_const (by simp)
    have hG : IntegrableOn (fun p : ℝ × ℝ => g p.1) (Ioi 2 ×ˢ Ioc a b) (volume.prod volume) := by
      simp only [IntegrableOn, ← Measure.prod_restrict] at hg hconst ⊢
      simpa using hg.mul_prod hconst
    apply hG.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume.prod volume) (measurableSet_Ioi.prod measurableSet_Ioc)]
      with p hp
    have hpe : 2 ≤ p.1 := le_of_lt hp.1
    have hh := hc ((p.1 : ℂ) + (p.2 : ℂ) * I) (by simpa using hpe)
    have hnorm : ‖f p‖ ≤ ‖logDeriv riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ := by
      simpa [f] using Complex.abs_im_le_norm (logDeriv riemannZeta ((p.1 : ℂ) + (p.2 : ℂ) * I))
    exact hnorm.trans (by simpa [g] using hh)

end

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H2

open OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro a b ha _
  exact joint_integrability (ha := by linarith)
