import OMAStatements.S_mo_439915

open OMA.S_mo_439915 MeasureTheory ProbabilityTheory
open scoped Topology

lemma stein1 (g g' : ℝ → ℝ) (M : ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (hg'c : Continuous g')
    (hb : ∀ x, |g x| ≤ M) (hb' : ∀ x, |g' x| ≤ M) :
    ∫ x, x * g x ∂gaussianReal 0 1 = ∫ x, g' x ∂gaussianReal 0 1 := by
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul h1, integral_gaussianReal_eq_integral_smul h1]
  simp only [smul_eq_mul]
  set P := gaussianPDFReal 0 1 with hP
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have hPd : ∀ x, HasDerivAt P (-x * P x) x := by
    intro x
    have e : P = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
      funext y; simp [hP, gaussianPDFReal]
    rw [e]
    have := ((((hasDerivAt_pow 2 x).neg).div_const 2).exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]; push_cast; ring_nf
  have hPi : Integrable P := integrable_gaussianPDFReal 0 1
  have hxP : Integrable (fun x => x * P x) := by
    have := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hP, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]; ring
  have bd : ∀ (q w : ℝ → ℝ), Continuous q → (∀ x, |q x| ≤ M) → Integrable w →
      Integrable (fun x => q x * w x) := by
    intro q w hq hqb hw
    exact hw.bdd_mul (c := M) hq.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hqb x)
  have i1 : Integrable (g * fun x => -x * P x) := by
    refine (bd g (fun x => -(x * P x)) hgc hb hxP.neg).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have i2 : Integrable (g' * P) := bd g' P hg'c hb' hPi
  have i3 : Integrable (g * P) := bd g P hgc hb hPi
  have ibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := P) (u' := g')
    (v' := fun x => -x * P x) (fun x _ => hg x) (fun x _ => hPd x) i1 i2 i3
  have e1 : (∫ x, g x * (-x * P x)) = -∫ x, P x * (x * g x) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have e2 : (∫ x, g' x * P x) = ∫ x, P x * g' x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [e1, e2] at ibp
  linarith

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (γ ι) := by
  unfold γ; infer_instance

lemma mp_update (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1)
      ((gaussianReal 0 1).prod (γ ι)) (γ ι) := by
  have hm : Measurable (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1) ⁻¹' (Set.univ.pi s)
      = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext ⟨x, ξ⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · have := h j
        rw [Function.update_of_ne hj] at this
        rwa [Function.update_of_ne hj]
    · rintro ⟨hx, h⟩ j
      by_cases hj : j = i
      · subst hj; simpa using hx
      · have := h j
        rw [Function.update_of_ne hj] at this
        rwa [Function.update_of_ne hj]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, γ, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => gaussianReal 0 1 (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => gaussianReal 0 1 (Function.update s i Set.univ j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem OMA.solution : type_of% @OMA.S_mo_439915.main := by
  intro ι E _ _ _ e f M c c' t0 hf hpos hb hc hc' hmode φ
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0).1
  set χ : (ι → ℝ) → (ι → ℝ) → E := fun s ξ => ∑ i, (s i * ξ i) • e i with hχ
  have hχc : ∀ s, Continuous (χ s) := fun s =>
    continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_apply i)).smul continuous_const
  have int_bd : ∀ (F : (ι → ℝ) → ℝ) (C : ℝ), Continuous F → (∀ ξ, |F ξ| ≤ C) →
      Integrable F (γ ι) := by
    intro F C hF hC
    exact Integrable.of_bound hF.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using hC ξ)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) := hfd.differentiable (by norm_num)
  have hfdc : Continuous (fderiv ℝ f) := hfd.continuous
  have hf2c : Continuous (fderiv ℝ (fderiv ℝ f)) := hfd.continuous_fderiv (by norm_num)
  -- the three functions
  set f1 : E → E → ℝ := fun v y => fderiv ℝ f y v with hf1def
  set f2 : E → E → ℝ := fun v y => fderiv ℝ (fderiv ℝ f) y v v with hf2def
  have hf1c : ∀ v, Continuous (f1 v) := fun v => hfdc.clm_apply continuous_const
  have hf2cc : ∀ v, Continuous (f2 v) := fun v =>
    (hf2c.clm_apply continuous_const).clm_apply continuous_const
  have hf1b : ∀ v y, |f1 v y| ≤ M * ‖v‖ := by
    intro v y
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb y).2.1 (norm_nonneg _))
  have hf2b : ∀ v y, |f2 v y| ≤ M * ‖v‖ * ‖v‖ := by
    intro v y
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb y).2.2 (norm_nonneg _))
  have hline : ∀ (v y : E) (s : ℝ), HasDerivAt (fun s : ℝ => y + s • v) v s := by
    intro v y s
    simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have hd1 : ∀ v y (s : ℝ), HasDerivAt (fun s : ℝ => f (y + s • v)) (f1 v (y + s • v)) s :=
    fun v y s => (hf1 _).hasFDerivAt.comp_hasDerivAt s (hline v y s)
  have hd2 : ∀ v y (s : ℝ), HasDerivAt (fun s : ℝ => f1 v (y + s • v)) (f2 v (y + s • v)) s := by
    intro v y s
    have h := (hf2 _).hasFDerivAt.comp_hasDerivAt s (hline v y s)
    have h' := h.clm_apply (hasDerivAt_const s v)
    simp only [map_zero, add_zero] at h'
    exact h'
  set s0 : ι → ℝ := fun i => Real.sqrt (c t0 i) with hs0
  set z : E → ℝ := fun y => ∫ ξ, f (y + χ s0 ξ) ∂γ ι with hz
  set z1 : E → E → ℝ := fun v y => ∫ ξ, f1 v (y + χ s0 ξ) ∂γ ι with hz1
  set z2 : E → E → ℝ := fun v y => ∫ ξ, f2 v (y + χ s0 ξ) ∂γ ι with hz2
  have hZ : Z e f c t0 = z := rfl
  -- spatial derivatives
  have spatial : ∀ (F F' : E → ℝ) (C C' : ℝ) (v : E), Continuous F → Continuous F' →
      (∀ y, |F y| ≤ C) → (∀ y, |F' y| ≤ C') →
      (∀ y (s : ℝ), HasDerivAt (fun s : ℝ => F (y + s • v)) (F' (y + s • v)) s) → ∀ y,
      HasDerivAt (fun s : ℝ => ∫ ξ, F (y + s • v + χ s0 ξ) ∂γ ι)
        (∫ ξ, F' (y + χ s0 ξ) ∂γ ι) 0 := by
    intro F F' C C' v hF hF' hC hC' hD y
    have cont : ∀ (H : E → ℝ), Continuous H → ∀ s : ℝ,
        Continuous (fun ξ => H (y + s • v + χ s0 ξ)) := fun H hH s =>
      hH.comp (continuous_const.add (hχc s0))
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ ι)
      (F := fun (s : ℝ) ξ => F (y + s • v + χ s0 ξ))
      (F' := fun (s : ℝ) ξ => F' (y + s • v + χ s0 ξ)) (x₀ := (0 : ℝ)) (s := Set.univ)
      (bound := fun _ => C') Filter.univ_mem
      (Filter.Eventually.of_forall fun s => (cont F hF s).aestronglyMeasurable)
      (int_bd _ C (cont F hF 0) fun _ => hC _)
      (cont F' hF' 0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ s _ => by simpa [Real.norm_eq_abs] using hC' _)
      (integrable_const _)
      (Filter.Eventually.of_forall fun ξ s _ => by
        have h := hD (y + χ s0 ξ) s
        simp only [add_right_comm y (χ s0 ξ)] at h
        exact h)
    have := key.2
    simpa using this
  have Dz : ∀ v, D v z = z1 v := by
    intro v
    funext y
    exact (spatial f (f1 v) M (M * ‖v‖) v hf.continuous (hf1c v) (fun y => (hb y).1) (hf1b v)
      (hd1 v) y).deriv
  have Dz1 : ∀ v y, HasDerivAt (fun s : ℝ => z1 v (y + s • v)) (z2 v y) 0 := by
    intro v y
    exact spatial (f1 v) (f2 v) (M * ‖v‖) (M * ‖v‖ * ‖v‖) v (hf1c v) (hf2cc v) (hf1b v) (hf2b v)
      (hd2 v) y
  have DDz : ∀ v y, D v (D v z) y = z2 v y := by
    intro v y
    rw [Dz]
    exact (Dz1 v y).deriv
  -- Stein identity
  have stein : ∀ i, ∫ ξ, ξ i * f1 (e i) (φ + χ s0 ξ) ∂γ ι = s0 i * z2 (e i) φ := by
    intro i
    have hmp := mp_update ι i
    have split : ∀ F : (ι → ℝ) → ℝ, Integrable F (γ ι) →
        ∫ ξ, F ξ ∂γ ι = ∫ ξ, (∫ x, F (Function.update ξ i x) ∂gaussianReal 0 1) ∂γ ι := by
      intro F hF
      have h1 : ∫ ξ, F ξ ∂γ ι
          = ∫ q, F (Function.update q.2 i q.1) ∂(gaussianReal 0 1).prod (γ ι) := by
        conv_lhs => rw [← hmp.map_eq]
        rw [integral_map hmp.measurable.aemeasurable]
        rw [hmp.map_eq]; exact hF.aestronglyMeasurable
      have h2 : Integrable (fun q : ℝ × (ι → ℝ) => F (Function.update q.2 i q.1))
          ((gaussianReal 0 1).prod (γ ι)) := (hmp.integrable_comp hF.aestronglyMeasurable).2 hF
      rw [h1]
      exact integral_prod_symm _ h2
    have hχu : ∀ (ξ : ι → ℝ) (x : ℝ),
        χ s0 (Function.update ξ i x) = χ s0 (Function.update ξ i 0) + (s0 i * x) • e i := by
      intro ξ x
      simp only [hχ]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [Function.update_self, mul_zero, zero_smul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hint : Integrable (fun ξ => ξ i * f1 (e i) (φ + χ s0 ξ)) (γ ι) := by
      have hξ : Integrable (fun ξ : ι → ℝ => ξ i) (γ ι) := by
        have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
        exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
          h
      refine hξ.mul_bdd (c := M * ‖e i‖)
        ((hf1c (e i)).comp (continuous_const.add (hχc s0))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using hf1b _ _)
    have hint2 : Integrable (fun ξ => s0 i * f2 (e i) (φ + χ s0 ξ)) (γ ι) :=
      (int_bd _ (M * ‖e i‖ * ‖e i‖) ((hf2cc (e i)).comp (continuous_const.add (hχc s0)))
        fun _ => hf2b _ _).const_mul _
    rw [split _ hint]
    have e2 : s0 i * z2 (e i) φ = ∫ ξ, s0 i * f2 (e i) (φ + χ s0 ξ) ∂γ ι := by
      rw [integral_const_mul]
    rw [e2, split _ hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    set a : E := φ + χ s0 (Function.update ξ i 0) with ha
    have hA : ∀ x, φ + χ s0 (Function.update ξ i x) = a + (s0 i * x) • e i := by
      intro x; rw [hχu ξ x, ha, add_assoc]
    simp only [Function.update_self, hA]
    refine stein1 (fun x => f1 (e i) (a + (s0 i * x) • e i))
      (fun x => s0 i * f2 (e i) (a + (s0 i * x) • e i)) (M * ‖e i‖ + |s0 i| * (M * ‖e i‖ * ‖e i‖))
      (fun x => ?_) ?_ (fun x => ?_) (fun x => ?_)
    · have h1 : HasDerivAt (fun x : ℝ => s0 i * x) (s0 i) x := by
        simpa using (hasDerivAt_id x).const_mul (s0 i)
      exact (hd2 (e i) a (s0 i * x)).comp x h1 |>.congr_deriv (mul_comm _ _)
    · exact continuous_const.mul ((hf2cc (e i)).comp (continuous_const.add
        ((continuous_const.mul continuous_id).smul continuous_const)))
    · refine (hf1b _ _).trans (le_add_of_nonneg_right ?_)
      exact mul_nonneg (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (hf2b _ _) (abs_nonneg _)).trans (le_add_of_nonneg_left ?_)
      positivity
  -- derivative of the square roots
  have roots : ∀ i, ∃ (σ : ℝ → ℝ) (B : ℝ), (∀ᶠ t in 𝓝 t0,
      HasDerivAt (fun s => Real.sqrt (c s i)) (σ t) t ∧ |σ t| ≤ B) ∧
      σ t0 * s0 i = c' t0 i / 2 := by
    intro i
    rcases hmode i with hp | hzero
    · set σ : ℝ → ℝ := fun t => c' t i / (2 * Real.sqrt (c t i)) with hσ
      have hci : ContinuousAt (fun t => c t i) t0 := (hc i).self_of_nhds.continuousAt
      have hs : 0 < Real.sqrt (c t0 i) := Real.sqrt_pos.2 hp
      have hσc : ContinuousAt σ t0 :=
        (hc' i).div (continuousAt_const.mul hci.sqrt) (mul_ne_zero two_ne_zero hs.ne')
      refine ⟨σ, |σ t0| + 1, ?_, ?_⟩
      · have h1 : ∀ᶠ t in 𝓝 t0, 0 < c t i := hci.eventually_const_lt hp
        have h2 : ∀ᶠ t in 𝓝 t0, |σ t| < |σ t0| + 1 := hσc.abs.eventually_lt_const (lt_add_one _)
        filter_upwards [hc i, h1, h2] with t a b d
        exact ⟨a.sqrt b.ne', d.le⟩
      · simp only [hσ, hs0]
        field_simp
    · refine ⟨fun _ => 0, 0, ?_, ?_⟩
      · filter_upwards [hzero.eventually_nhds] with t ht
        refine ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_, by simp⟩
        filter_upwards [ht] with s hs
        rw [hs, Real.sqrt_zero]
      · have h1 : HasDerivAt (fun s => c s i) 0 t0 :=
          (hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hzero
        have : c' t0 i = 0 := (hc i).self_of_nhds.unique h1
        rw [this]; simp
  choose σ B hσ hσ0 using roots
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 hσ)
  have hzt : HasDerivAt (fun t => Z e f c t φ) ((1 / 2) * ∑ i, c' t0 i * z2 (e i) φ) t0 := by
    set χ' : ℝ → (ι → ℝ) → E := fun t ξ => ∑ i, (σ i t * ξ i) • e i with hχ'
    set Fp : ℝ → (ι → ℝ) → ℝ := fun t ξ =>
      fderiv ℝ f (φ + χ (fun i => Real.sqrt (c t i)) ξ) (χ' t ξ) with hFp
    have cont : ∀ t, Continuous (fun ξ => f (φ + χ (fun i => Real.sqrt (c t i)) ξ)) := fun t =>
      hf.continuous.comp (continuous_const.add (hχc _))
    have hbound : Integrable (fun ξ : ι → ℝ => M * ∑ i, B i * |ξ i| * ‖e i‖) (γ ι) := by
      refine (integrable_finsetSum _ fun i _ => ?_).const_mul M
      have hξ : Integrable (fun ξ : ι → ℝ => ξ i) (γ ι) := by
        have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
        exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
          h
      exact (hξ.abs.const_mul (B i)).mul_const _
    have hχ'c : Continuous (χ' t0) := continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (continuous_apply i)).smul continuous_const
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ ι)
      (F := fun t ξ => f (φ + χ (fun i => Real.sqrt (c t i)) ξ)) (F' := Fp) (x₀ := t0)
      (s := Metric.ball t0 δ) (bound := fun ξ => M * ∑ i, B i * |ξ i| * ‖e i‖)
      (Metric.ball_mem_nhds _ hδ)
      (Filter.Eventually.of_forall fun t => (cont t).aestronglyMeasurable)
      (int_bd _ M (cont t0) fun _ => (hb _).1)
      ((hfdc.comp (continuous_const.add (hχc _))).clm_apply hχ'c).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ t ht => by
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hb _).2.1 ?_ (norm_nonneg _) hM)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hball t ht i).2 (abs_nonneg _)) (norm_nonneg _))
      hbound
      (Filter.Eventually.of_forall fun ξ t ht => by
        have h : HasDerivAt (fun t => φ + χ (fun i => Real.sqrt (c t i)) ξ) (χ' t ξ) t := by
          refine HasDerivAt.const_add φ ?_
          exact HasDerivAt.fun_sum fun i _ => (((hball t ht i).1).mul_const (ξ i)).smul_const (e i)
        exact (hf1 _).hasFDerivAt.comp_hasDerivAt t h)
    refine key.2.congr_deriv ?_
    have hint : ∀ i, Integrable (fun ξ => ξ i * f1 (e i) (φ + χ s0 ξ)) (γ ι) := by
      intro i
      have hξ : Integrable (fun ξ : ι → ℝ => ξ i) (γ ι) := by
        have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
        exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
          h
      exact hξ.mul_bdd (c := M * ‖e i‖)
        ((hf1c (e i)).comp (continuous_const.add (hχc s0))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using hf1b _ _)
    have e1 : ∀ ξ, Fp t0 ξ = ∑ i, σ i t0 * (ξ i * f1 (e i) (φ + χ s0 ξ)) := by
      intro ξ
      simp only [hFp, hχ', map_sum, map_smul, smul_eq_mul, hf1def, hs0, mul_assoc]
    rw [integral_congr_ae (Filter.Eventually.of_forall e1),
      integral_finsetSum _ fun i _ => (hint i).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, stein i, ← mul_assoc, hσ0 i]
    ring
  refine ⟨?_, ?_⟩
  · rw [hZ]
    simp only [DDz]
    exact hzt
  have zpos : ∀ y, 0 < z y := by
    intro y
    have hi : Integrable (fun ξ => f (y + χ s0 ξ)) (γ ι) :=
      int_bd _ M (hf.continuous.comp (continuous_const.add (hχc s0))) fun _ => (hb _).1
    refine (integral_pos_iff_support_of_nonneg (fun ξ => (hpos _).le) hi).2 ?_
    have : Function.support (fun ξ => f (y + χ s0 ξ)) = Set.univ :=
      Set.eq_univ_of_forall fun ξ => (hpos _).ne'
    rw [this, measure_univ]
    exact one_pos
  have hG : G e f c t0 = fun y => Real.log (z y) := rfl
  have hzline : ∀ v y, HasDerivAt (fun s : ℝ => z (y + s • v)) (z1 v y) 0 := fun v y =>
    spatial f (f1 v) M (M * ‖v‖) v hf.continuous (hf1c v) (fun y => (hb y).1) (hf1b v) (hd1 v) y
  have DG : ∀ v y, D v (G e f c t0) y = z1 v y / z y := by
    intro v y
    have h := (hzline v y).log (zpos _).ne'
    simp only [zero_smul, add_zero] at h
    rw [hG]
    exact h.deriv
  have DDG : ∀ v y, D v (D v (G e f c t0)) y = (z2 v y * z y - z1 v y * z1 v y) / z y ^ 2 := by
    intro v y
    have e1 : D v (G e f c t0) = fun y => z1 v y / z y := funext (DG v)
    rw [e1]
    have h := (Dz1 v y).div (hzline v y) (by simpa using (zpos y).ne')
    simp only [zero_smul, add_zero] at h
    exact h.deriv
  have h := hzt.log (by rw [show Z e f c t0 φ = z φ from rfl]; exact (zpos φ).ne')
  refine h.congr_deriv ?_
  rw [show Z e f c t0 φ = z φ from rfl]
  have hz0 := (zpos φ).ne'
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DDG, DG]
  field_simp
  ring
