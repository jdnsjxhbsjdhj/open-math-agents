import OMAStatements.S_mo_303892
import Mathlib

namespace OMA_Helpers
open MeasureTheory ProbabilityTheory OMA.S_mo_303892

lemma lam_pos (k : ℤ × ℤ) : 0 < lam k := by unfold lam; positivity

lemma sv_coe (k : ℤ × ℤ) : (stationaryVar k : ℝ) = 1 / (2 * lam k) :=
  Real.coe_toNNReal _ (by have := lam_pos k; positivity)

lemma sv_ne (k : ℤ × ℤ) : stationaryVar k ≠ 0 := by
  intro h
  have h1 := sv_coe k
  have := lam_pos k
  rw [h] at h1
  have : 0 < 1 / (2 * lam k) := by positivity
  simp at h1
  linarith

lemma nv_coe (t : ℝ) (ht : 0 ≤ t) (k : ℤ × ℤ) :
    (noiseVar t k : ℝ) = (1 - Real.exp (-(2 * lam k * t))) / (2 * lam k) := by
  have := lam_pos k
  refine Real.coe_toNNReal _ (div_nonneg ?_ (by positivity))
  have : Real.exp (-(2 * lam k * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 2 * lam k * t := by positivity
    linarith)
  linarith

lemma mode (t : ℝ) (ht : 0 ≤ t) (k : ℤ × ℤ) :
    Measure.map (fun p : ℝ × ℝ => Real.exp (-(lam k * t)) * p.1 + p.2)
      ((gaussianReal 0 (stationaryVar k)).prod (gaussianReal 0 (noiseVar t k)))
      = gaussianReal 0 (stationaryVar k) := by
  have h : (fun p : ℝ × ℝ => Real.exp (-(lam k * t)) * p.1 + p.2)
      = (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map (fun x => Real.exp (-(lam k * t)) * x) id := by
    ext p; simp
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    Measure.map_id]
  change Measure.conv _ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · apply NNReal.eq
    have := lam_pos k
    rw [NNReal.coe_add, NNReal.coe_mul, nv_coe t ht, sv_coe]
    have e : Real.exp (-(2 * lam k * t)) = Real.exp (-(lam k * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    simp only [NNReal.coe_mk]
    field_simp
    ring

lemma sq_int (v : NNReal) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := fun x => x)
    (by fun_prop) (by simp)
  rw [variance_fun_id_gaussianReal] at h
  exact h.symm

lemma sq_integrable (v : NNReal) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

lemma lam_summable (α : ℝ) (hα : 0 < α) :
    Summable fun k : ℤ × ℤ => lam k ^ (-α) * (1 / (2 * lam k)) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 2 * (1 + α)) (by linarith)
  rw [← (finTwoArrowEquiv _).symm.summable_iff] at h
  refine Summable.of_norm_bounded_eventually h ?_
  have : ∀ᶠ k : ℤ × ℤ in Filter.cofinite, k ≠ 0 := by
    simp [Filter.eventually_cofinite]
  filter_upwards [this] with k hk
  have hl := lam_pos k
  rw [Real.norm_of_nonneg (by positivity)]
  set x : Fin 2 → ℤ := (finTwoArrowEquiv ℤ).symm k with hx
  have hx0 : x ≠ 0 := by
    intro h0
    apply hk
    have := congrArg (finTwoArrowEquiv ℤ) h0
    rw [hx, Equiv.apply_symm_apply] at this
    rw [this]; rfl
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hle : ‖x‖ ^ 2 ≤ lam k := by
    have : ‖x‖ ≤ √(lam k) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Int.norm_eq_abs]
      apply Real.abs_le_sqrt
      unfold lam
      fin_cases i
      · change (k.1 : ℝ) ^ 2 ≤ _
        nlinarith [sq_nonneg (k.2 : ℝ)]
      · change (k.2 : ℝ) ^ 2 ≤ _
        nlinarith [sq_nonneg (k.1 : ℝ)]
    exact (Real.le_sqrt' hn).1 this
  calc lam k ^ (-α) * (1 / (2 * lam k)) ≤ lam k ^ (-α) * (lam k) ^ (-1 : ℝ) := by
        gcongr
        rw [Real.rpow_neg_one, one_div]
        gcongr
        linarith
    _ = lam k ^ (-(1 + α)) := by rw [← Real.rpow_add hl]; congr 1; ring
    _ ≤ (‖x‖ ^ 2) ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = ‖x‖ ^ (-(2 * (1 + α))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring

lemma lam_not_summable : ¬ Summable fun k : ℤ × ℤ => 1 / lam k := by
  intro h
  have hinj : Function.Injective (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) := by
    intro p q hpq; simp at hpq; exact Prod.ext hpq.1 hpq.2
  have h1 := h.comp_injective hinj
  have h2 := h1.prod
  have h3 : Summable fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
    refine le_trans ?_ ((h1.prod_factor n).sum_le_tsum (Finset.range (n + 1))
      (fun i _ => (one_div_pos.2 (lam_pos _)).le))
    have : ∀ i ∈ Finset.range (n + 1), 1 / (1 + 2 * (n : ℝ) ^ 2) ≤
        ((fun k : ℤ × ℤ => 1 / lam k) ∘ fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) (n, i) := by
      intro i hi
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      simp only [Function.comp, lam, Int.cast_natCast]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    refine le_trans ?_ (Finset.sum_le_sum this)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [div_mul_div_comm, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [summable_mul_left_iff (by norm_num)] at h3
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3)

lemma exp_int (k : ℤ × ℤ) :
    ∫ x, Real.exp (-x ^ 2) ∂(gaussianReal 0 (stationaryVar k)) = √(1 / (1 + 1 / lam k)) := by
  have hl := lam_pos k
  rw [integral_gaussianReal_eq_integral_smul (sv_ne k)]
  have : ∀ x : ℝ, gaussianPDFReal 0 (stationaryVar k) x • Real.exp (-x ^ 2)
      = (√(2 * Real.pi * (1 / (2 * lam k))))⁻¹ * Real.exp (-(lam k + 1) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, sv_coe, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [this]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

lemma prod_ge (F : Finset (ℤ × ℤ)) : 1 + ∑ k ∈ F, 1 / lam k ≤ ∏ k ∈ F, (1 + 1 / lam k) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 0 < 1 / lam a := one_div_pos.2 (lam_pos a)
    have h2 : 0 ≤ ∑ k ∈ s, 1 / lam k := Finset.sum_nonneg fun k _ => (one_div_pos.2 (lam_pos k)).le
    nlinarith

instance : IsProbabilityMeasure mu := by unfold mu; infer_instance

lemma exp_F (F : Finset (ℤ × ℤ)) :
    ∫ x, Real.exp (-∑ k ∈ F, x k ^ 2) ∂mu ≤ √(1 / (1 + ∑ k ∈ F, 1 / lam k)) := by
  have hi : iIndepFun (fun (k : ℤ × ℤ) (x : ℤ × ℤ → ℝ) => Real.exp (-(x k) ^ 2)) mu :=
    iIndepFun_infinitePi (X := fun _ y => Real.exp (-y ^ 2)) (by fun_prop)
  have hF : iIndepFun (fun (k : F) (x : ℤ × ℤ → ℝ) => Real.exp (-(x k) ^ 2)) mu :=
    hi.precomp Subtype.val_injective
  have h := hF.integral_fun_prod_eq_prod_integral
    (fun k => (by fun_prop : Measurable _).aestronglyMeasurable)
  have e1 : ∀ x : ℤ × ℤ → ℝ, Real.exp (-∑ k ∈ F, x k ^ 2) = ∏ k : F, Real.exp (-(x k) ^ 2) := by
    intro x
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_coe_sort]
  have e2 : ∀ k : ℤ × ℤ, ∫ x, Real.exp (-(x k) ^ 2) ∂mu = √(1 / (1 + 1 / lam k)) := by
    intro k
    rw [← exp_int, ← Measure.infinitePi_map_eval (fun k => gaussianReal 0 (stationaryVar k)) k,
      integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
    rfl
  simp_rw [e1]
  rw [h]
  simp_rw [e2]
  rw [Finset.prod_coe_sort F (fun k => √(1 / (1 + 1 / lam k))),
    ← Real.sqrt_prod _ (fun k _ => by have := lam_pos k; positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have h2 : 0 ≤ ∑ k ∈ F, 1 / lam k := Finset.sum_nonneg fun k _ => (one_div_pos.2 (lam_pos k)).le
  exact one_div_le_one_div_of_le (by linarith) (prod_ge F)

lemma part2 (α : ℝ) (hα : 0 < α) : ∀ᵐ x ∂mu, Summable fun k => lam k ^ (-α) * x k ^ 2 := by
  have hint : ∀ k, Integrable (fun x : ℤ × ℤ → ℝ => lam k ^ (-α) * x k ^ 2) mu := fun k =>
    ((measurePreserving_eval_infinitePi (fun k => gaussianReal 0 (stationaryVar k)) k).integrable_comp_of_integrable
      (sq_integrable _)).const_mul _
  have hnn : ∀ k (x : ℤ × ℤ → ℝ), 0 ≤ lam k ^ (-α) * x k ^ 2 := fun k x => by
    have := lam_pos k; positivity
  have hm : ∀ k, Measurable (fun x : ℤ × ℤ → ℝ => ENNReal.ofReal (lam k ^ (-α) * x k ^ 2)) :=
    fun k => (((measurable_pi_apply k).pow_const 2).const_mul _).ennreal_ofReal
  have hval : ∀ k, ∫⁻ x, ENNReal.ofReal (lam k ^ (-α) * x k ^ 2) ∂mu
      = ENNReal.ofReal (lam k ^ (-α) * (1 / (2 * lam k))) := by
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all _ (hnn k)), integral_const_mul,
      ← sv_coe, ← sq_int, ← Measure.infinitePi_map_eval (fun k => gaussianReal 0 (stationaryVar k)) k,
      integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
    rfl
  have hfin : ∫⁻ x, ∑' k, ENNReal.ofReal (lam k ^ (-α) * x k ^ 2) ∂mu ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    simp_rw [hval]
    exact (lam_summable α hα).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hfin] with x hx
  have := ENNReal.summable_toReal hx.ne
  simpa only [ENNReal.toReal_ofReal (hnn _ x)] using this

lemma part3 : ∀ᵐ x ∂mu, ¬ Summable fun k => x k ^ 2 := by
  have hF : ∀ n : ℕ, ∃ F : Finset (ℤ × ℤ), (n : ℝ) < ∑ k ∈ F, 1 / lam k := by
    by_contra! hc
    obtain ⟨n, hn⟩ := hc
    exact lam_not_summable (summable_of_sum_le (fun k => (one_div_pos.2 (lam_pos k)).le) hn)
  choose F hF using hF
  have hm : ∀ n, Measurable (fun x : ℤ × ℤ → ℝ => Real.exp (-∑ k ∈ F n, x k ^ 2)) :=
    fun n => by fun_prop
  have hz : ∫⁻ x, ⨅ n, ENNReal.ofReal (Real.exp (-∑ k ∈ F n, x k ^ 2)) ∂mu = 0 := by
    have hb : ∀ n : ℕ, ∫⁻ x, ⨅ n, ENNReal.ofReal (Real.exp (-∑ k ∈ F n, x k ^ 2)) ∂mu
        ≤ ENNReal.ofReal (√(1 / ((n : ℝ) + 1))) := by
      intro n
      refine (lintegral_mono fun x => iInf_le _ n).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun x => (Real.exp_pos _).le)]
      · refine ENNReal.ofReal_le_ofReal ((exp_F (F n)).trans (Real.sqrt_le_sqrt ?_))
        exact one_div_le_one_div_of_le (by positivity) (by linarith [hF n])
      · refine Integrable.of_bound (hm n).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        positivity
    have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (√(1 / ((n : ℝ) + 1)))) Filter.atTop
        (nhds 0) := by
      have := ENNReal.tendsto_ofReal
        ((Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa using this
    exact le_antisymm (ge_of_tendsto' ht hb) bot_le
  rw [lintegral_eq_zero_iff (Measurable.iInf fun n => (hm n).ennreal_ofReal)] at hz
  filter_upwards [hz] with x hx hs
  have : ENNReal.ofReal (Real.exp (-∑' k, x k ^ 2)) ≤
      ⨅ n, ENNReal.ofReal (Real.exp (-∑ k ∈ F n, x k ^ 2)) :=
    le_iInf fun n => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
      (hs.sum_le_tsum _ fun k _ => sq_nonneg _)))
  rw [show (⨅ n, ENNReal.ofReal (Real.exp (-∑ k ∈ F n, x k ^ 2))) = 0 from hx] at this
  have h2 := ENNReal.ofReal_eq_zero.1 (le_antisymm this bot_le)
  linarith [Real.exp_pos (-∑' k, x k ^ 2)]

end OMA_Helpers

open MeasureTheory ProbabilityTheory OMA.S_mo_303892 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_303892.main := by
  refine ⟨fun t ht => ?_, part2, part3⟩
  rw [Measure.infinitePi_map_pi (f := fun k (p : ℝ × ℝ) => Real.exp (-(lam k * t)) * p.1 + p.2) _
    (fun k => by fun_prop)]
  unfold mu
  congr 1
  funext k
  exact mode t ht k
