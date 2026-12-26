import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H2

open OMA.S_mo_294500 MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology

private lemma fourier_toLp_ae_eq {d : ℕ} {f : Space d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) =ᵐ[volume] 𝓕 f := by
  have hloc1 : LocallyIntegrable
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) volume :=
    (Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable (by norm_num)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hf1
  have hloc2 : LocallyIntegrable (𝓕 f) volume := hcont.locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hloc1 hloc2 fun g hg_diff hg_cpt => ?_
  have hg_cptC : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hg_diffC : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_diff
  let gs : SchwartzMap (Space d) ℂ := hg_cptC.toSchwartzMap hg_diffC
  have hgs_apply : ∀ x : Space d, gs x = (g x : ℂ) := fun _ => rfl
  have h1 : ∫ x : Space d, g x • ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space d → ℂ) x =
      ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution (Space d) ℂ) gs := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hgs_apply, Complex.real_smul, smul_eq_mul]
  have h2 : ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : TemperedDistribution (Space d) ℂ) gs =
      ∫ t : Space d, (𝓕 gs) t • f t := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with t ht
    rw [ht]
  have h3 : ∫ t : Space d, (𝓕 gs) t • f t = ∫ ξ : Space d, gs ξ • (𝓕 f) ξ := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := (volume : Measure (Space d)))
      (ν := (volume : Measure (Space d))) (L := innerₗ (Space d))
      Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hf1 gs.integrable
    have hflip : (innerₗ (Space d)).flip = innerₗ (Space d) := by
      ext u v; change ⟪v, u⟫ = ⟪u, v⟫; exact real_inner_comm u v
    rw [hflip] at hswap
    have hgs_eq : ∀ t : Space d, (𝓕 gs) t = 𝓕 (gs : Space d → ℂ) t := fun _ => rfl
    calc ∫ t : Space d, (𝓕 gs) t • f t
        = ∫ t : Space d, f t • (𝓕 (gs : Space d → ℂ)) t := by
            congr 1; ext t; rw [hgs_eq, smul_eq_mul, smul_eq_mul, mul_comm]
      _ = ∫ ξ : Space d, (𝓕 f) ξ • gs ξ := hswap.symm
      _ = ∫ ξ : Space d, gs ξ • (𝓕 f) ξ := by
            congr 1; ext ξ; rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h1, h2, h3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hgs_apply, Complex.real_smul, smul_eq_mul]

private lemma plancherel_lintegral {d : ℕ} {f : Space d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ x : Space d, ‖𝓕 f x‖ₑ ^ (2 : ℝ) = ∫⁻ y : Space d, ‖f y‖ₑ ^ (2 : ℝ) := by
  have heLp : eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
    have h1 : eLpNorm (𝓕 f) 2 volume =
        eLpNorm ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space d → ℂ) 2 volume :=
      eLpNorm_congr_ae (fourier_toLp_ae_eq hf1 hf2).symm
    have h2 : eLpNorm ((𝓕 (hf2.toLp f) : Lp ℂ 2 volume) : Space d → ℂ) 2 volume =
        ENNReal.ofReal ‖𝓕 (hf2.toLp f)‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have h3 : ‖𝓕 (hf2.toLp f)‖ = ‖hf2.toLp f‖ := MeasureTheory.Lp.norm_fourier_eq (hf2.toLp f)
    have h4 : ENNReal.ofReal ‖hf2.toLp f‖ = eLpNorm f 2 volume := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae hf2.coeFn_toLp
    rw [h1, h2, h3, h4]
  have hsq := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) heLp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hsq
  simp only [ENNReal.toReal_ofNat] at hsq
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  exact hsq

private lemma lintegral_Ioo_rpow_of_pos {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (r ^ p / p) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hp.ne']
  · have hIoc : Ioc (0 : ℝ) r = Ioo (0 : ℝ) r ∪ {r} := by
      ext t
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨ht0, htr⟩
        rcases htr.eq_or_lt with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨ht0, hlt⟩
      · rintro (⟨ht0, hlt⟩ | rfl)
        · exact ⟨ht0, hlt.le⟩
        · exact ⟨hr_pos, le_rfl⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) r) {r} := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      rw [mem_singleton_iff] at ht2
      linarith [ht1.2]
    have heq : ∫⁻ t in Ioc (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) =
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) := by
      rw [hIoc, lintegral_union (measurableSet_singleton r) hdisj,
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, add_zero]
    rw [← heq]
    have h1 : -1 < p - 1 := by linarith
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' h1
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] fun t : ℝ => t ^ (p - 1) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hr,
      integral_rpow (Or.inl h1)]
    simp [Real.zero_rpow hp.ne']

private lemma ennreal_rpow_eq_lintegral (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t := by
  by_cases ha : a = ⊤
  · subst ha
    rw [ENNReal.top_rpow_of_pos hp]
    have hinf : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ⊤ := by
      have hind : ∀ t : ℝ, {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ENNReal.ofReal (t ^ (p - 1)) := by
        intro t; simp [ENNReal.ofReal_lt_top]
      simp_rw [hind]
      rw [eq_top_iff]
      refine le_of_forall_lt fun b hb => ?_
      have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb
      let R : ℝ := (max (b.toReal * p + 1) 1) ^ (1 / p)
      have hR_pos : 0 < R := by positivity
      have hle : ENNReal.ofReal (R ^ p / p) ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
        rw [← lintegral_Ioo_rpow_of_pos hp hR_pos.le]
        exact lintegral_mono_set fun t ht => ht.1
      have hRp : R ^ p / p = max (b.toReal * p + 1) 1 / p := by
        dsimp [R]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      have hblt : b < ENNReal.ofReal (R ^ p / p) := by
        have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb_ne_top).symm
        rw [hRp]
        conv_lhs => rw [hb_eq]
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        have hmax : b.toReal * p + 1 ≤ max (b.toReal * p + 1) 1 := le_max_left _ _
        rw [lt_div_iff₀ hp]; linarith
      exact hblt.trans_le hle
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  · let r : ℝ := a.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ha).symm
    have hset : Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < a} = Ioo 0 r := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo, ha_eq]
      constructor
      · rintro ⟨ht0, htlt⟩; exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp htlt⟩
      · rintro ⟨ht0, htr⟩; exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htr)).mpr htr⟩
    have hmeas_lt : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    rw [lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt, Set.inter_comm, hset,
      lintegral_Ioo_rpow_of_pos hp hr, ← ENNReal.ofReal_mul hp.le,
      mul_div_cancel₀ _ hp.ne', ha_eq, ENNReal.ofReal_rpow_of_nonneg hr hp.le]

private lemma lintegral_rpow_eq_layercake {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : α, f x ^ p ∂μ =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), μ {x : α | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  simp_rw [ennreal_rpow_eq_lintegral _ hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas_prod : Measurable (Function.uncurry fun (x : α) (t : ℝ) =>
      {t : ℝ | ENNReal.ofReal t < f x}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t) := by
    have hset : MeasurableSet {q : α × ℝ | ENNReal.ofReal q.2 < f q.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
    have hfun : Measurable (fun q : α × ℝ => ENNReal.ofReal (q.2 ^ (p - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)
    convert hfun.indicator hset using 1
    ext ⟨x, t⟩
    by_cases h : ENNReal.ofReal t < f x <;> simp [Function.uncurry, h]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hsetx : MeasurableSet {x : α | ENNReal.ofReal t < f x} :=
    measurableSet_lt measurable_const hf
  have hrew : (fun x : α =>
      {t' : ℝ | ENNReal.ofReal t' < f x}.indicator (fun u => ENNReal.ofReal (u ^ (p - 1))) t) =
      {x : α | ENNReal.ofReal t < f x}.indicator (fun _ => ENNReal.ofReal (t ^ (p - 1))) := by
    ext x
    by_cases h : ENNReal.ofReal t < f x <;> simp [h]
  rw [hrew, lintegral_indicator hsetx, setLIntegral_const, mul_comm]

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H1_R1.H2 := by
  open OMA.S_mo_294500 OMA.P_mo_294500_R1_H4_R1_H4_R1_H1_R1_H2 MeasureTheory Set Filter in
  open scoped ENNReal NNReal RealInnerProductSpace FourierTransform in
  intro r' hr'1 hr'2
  dsimp only
  let r : ℝ := r' / (r' - 1)
  have hr'_pos : 0 < r' := by linarith
  have hr'm1_pos : 0 < r' - 1 := by linarith
  have hr_gt2 : 2 < r := by dsimp [r]; rw [lt_div_iff₀ hr'm1_pos]; linarith
  have hr_pos : 0 < r := by linarith
  have hrm2_pos : 0 < r - 2 := by linarith
  have hrm1_pos : 0 < r - 1 := by linarith
  let C : ℝ := r * (2 : ℝ) ^ r / (r - 2)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun H hH_meas hH1 hH2 => ?_⟩
  let M : ℝ≥0∞ := ∫⁻ y : Space 2, ‖H y‖ₑ ^ r'
  change ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r ≤ ENNReal.ofReal C * M ^ (r - 1)
  by_cases hM0 : M = 0
  · have hae0 : (fun y => ‖H y‖ₑ) =ᵐ[volume] 0 :=
      ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hr'_pos.le
        (continuous_enorm.measurable.comp hH_meas).aemeasurable hM0
    have hH0 : H =ᵐ[volume] 0 := by
      filter_upwards [hae0] with y hy
      simpa using hy
    have hFH0 : ∀ x : Space 2, 𝓕 H x = 0 := by
      intro x
      rw [Real.fourier_congr_ae hH0 x]
      simp [Real.fourier_eq]
    simp [hFH0, ENNReal.zero_rpow_of_pos hr_pos]
  by_cases hMtop : M = ⊤
  · rw [hMtop, ENNReal.top_rpow_of_pos hrm1_pos, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  let m : ℝ := M.toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hM0 hMtop
  have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hMtop).symm
  have hFH_cont : Continuous (𝓕 H) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hH1
  have hFH_meas : Measurable (fun x : Space 2 => ‖𝓕 H x‖ₑ) :=
    (continuous_enorm.comp hFH_cont).measurable
  -- For each t > 0, split H = H₁ + H₂ at threshold α(t) = (t / (2 m)) ^ (-(1 / (r' - 1)))
  let α : ℝ → ℝ := fun t => (t / (2 * m)) ^ (-(1 / (r' - 1)))
  have htail_bound : ∀ t : ℝ, 0 < t →
      volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} ≤
        ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ y : Space 2, {y : Space 2 | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by
    intro t ht
    have hα_pos : 0 < α t := Real.rpow_pos_of_pos (div_pos ht (by positivity)) _
    let S1 : Set (Space 2) := {y | ‖H y‖ ≤ α t}
    let S2 : Set (Space 2) := {y | α t < ‖H y‖}
    have hS1_meas : MeasurableSet S1 := measurableSet_le hH_meas.norm measurable_const
    have hS2_meas : MeasurableSet S2 := measurableSet_lt measurable_const hH_meas.norm
    let H₁ : Space 2 → ℂ := S1.indicator H
    let H₂ : Space 2 → ℂ := S2.indicator H
    have hH₁_meas : Measurable H₁ := hH_meas.indicator hS1_meas
    have hH₂_meas : Measurable H₂ := hH_meas.indicator hS2_meas
    have hH₁_int : Integrable H₁ := hH1.indicator hS1_meas
    have hH₂_int : Integrable H₂ := hH1.indicator hS2_meas
    have hH₁_L2 : MemLp H₁ 2 := hH2.indicator hS1_meas
    have hsplit : ∀ y : Space 2, H y = H₁ y + H₂ y := by
      intro y
      by_cases hy : ‖H y‖ ≤ α t
      · have hnot : ¬ (α t < ‖H y‖) := not_lt.mpr hy
        simp [H₁, H₂, S1, S2, hy, hnot]
      · have hgt : α t < ‖H y‖ := lt_of_not_ge hy
        simp [H₁, H₂, S1, S2, hy, hgt]
    have hFsplit : ∀ x : Space 2, 𝓕 H x = 𝓕 H₁ x + 𝓕 H₂ x := by
      intro x
      have hchar_cont : Continuous (fun y : Space 2 => (Real.fourierChar (-⟪y, x⟫) : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg)
      have h1 : Integrable (fun y : Space 2 => Real.fourierChar (-⟪y, x⟫) • H₁ y) := by
        refine hH₁_int.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · have hm : Measurable (fun y : Space 2 => (Real.fourierChar (-⟪y, x⟫) : ℂ) * H₁ y) :=
            hchar_cont.measurable.mul hH₁_meas
          refine hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Circle.smul_def, smul_eq_mul]
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      have h2 : Integrable (fun y : Space 2 => Real.fourierChar (-⟪y, x⟫) • H₂ y) := by
        refine hH₂_int.norm.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
        · have hm : Measurable (fun y : Space 2 => (Real.fourierChar (-⟪y, x⟫) : ℂ) * H₂ y) :=
            hchar_cont.measurable.mul hH₂_meas
          refine hm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Circle.smul_def, smul_eq_mul]
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_add h1 h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hsplit y, smul_add]
    have hFH₂_le : ∀ x : Space 2, ‖𝓕 H₂ x‖ ≤ t / 2 := by
      intro x
      have h1 : ‖𝓕 H₂ x‖ ≤ ∫ y : Space 2, ‖H₂ y‖ :=
        VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
          (innerₗ (Space 2)) H₂ x
      have hα_pow : (α t) ^ (1 - r') = t / (2 * m) := by
        dsimp [α]
        rw [← Real.rpow_mul (by positivity : 0 ≤ t / (2 * m))]
        have hexp : -(1 / (r' - 1)) * (1 - r') = 1 := by
          field_simp [hr'm1_pos.ne']; ring
        rw [hexp, Real.rpow_one]
      have hpt : ∀ y : Space 2, ‖H₂ y‖ₑ ≤ ENNReal.ofReal (t / (2 * m)) * ‖H y‖ₑ ^ r' := by
        intro y
        by_cases hy : α t < ‖H y‖
        · have hy2 : H₂ y = H y := Set.indicator_of_mem (show y ∈ S2 from hy) H
          rw [hy2]
          have hy_pos : 0 < ‖H y‖ := hα_pos.trans hy
          have hreal : ‖H y‖ ≤ (t / (2 * m)) * ‖H y‖ ^ r' := by
            have hpow : ‖H y‖ ^ (1 - r') ≤ (α t) ^ (1 - r') :=
              Real.rpow_le_rpow_of_nonpos hα_pos hy.le (by linarith)
            rw [hα_pow] at hpow
            calc ‖H y‖ = ‖H y‖ ^ (1 - r') * ‖H y‖ ^ r' := by
                  rw [← Real.rpow_add hy_pos, sub_add_cancel, Real.rpow_one]
              _ ≤ (t / (2 * m)) * ‖H y‖ ^ r' := mul_le_mul_of_nonneg_right hpow (by positivity)
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hreal
        · simp [H₂, S2, hy]
      have hlint : ∫⁻ y : Space 2, ‖H₂ y‖ₑ ≤ ENNReal.ofReal (t / 2) := by
        calc ∫⁻ y : Space 2, ‖H₂ y‖ₑ
            ≤ ∫⁻ y : Space 2, ENNReal.ofReal (t / (2 * m)) * ‖H y‖ₑ ^ r' := lintegral_mono hpt
          _ = ENNReal.ofReal (t / (2 * m)) * M := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (t / (2 * m)) * ENNReal.ofReal m := by rw [hM_eq]
          _ = ENNReal.ofReal (t / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hm_pos.ne']
      have hint_eq : ENNReal.ofReal (∫ y : Space 2, ‖H₂ y‖) = ∫⁻ y : Space 2, ‖H₂ y‖ₑ :=
        ofReal_integral_norm_eq_lintegral_enorm hH₂_int
      have hint_le : ∫ y : Space 2, ‖H₂ y‖ ≤ t / 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ t / 2), hint_eq]
        exact hlint
      exact h1.trans hint_le
    have hsub : {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} ⊆
        {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} := by
      intro x hx
      simp only [mem_ofPred_eq] at hx ⊢
      rw [← ofReal_norm] at hx ⊢
      have hgt : t < ‖𝓕 H x‖ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hx
      have htri : ‖𝓕 H x‖ ≤ ‖𝓕 H₁ x‖ + ‖𝓕 H₂ x‖ := by rw [hFsplit x]; exact norm_add_le _ _
      exact ENNReal.ofReal_le_ofReal (by linarith [hFH₂_le x])
    have hFH₁_meas : Measurable (fun x : Space 2 => ‖𝓕 H₁ x‖ₑ) :=
      (continuous_enorm.comp (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hH₁_int)).measurable
    have hmarkov :
        ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} ≤
        ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) := by
      have hset : {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} ⊆
          {x : Space 2 | ENNReal.ofReal ((t / 2) ^ 2) ≤ ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ)} := by
        intro x hx
        simp only [mem_ofPred_eq] at hx ⊢
        have hsq := ENNReal.rpow_le_rpow hx (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at hsq
        exact hsq
      calc ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ}
          ≤ ENNReal.ofReal ((t / 2) ^ 2) *
              volume {x : Space 2 | ENNReal.ofReal ((t / 2) ^ 2) ≤ ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ)} := by
              gcongr
        _ ≤ ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) :=
              mul_meas_ge_le_lintegral₀ (hFH₁_meas.pow_const _).aemeasurable _
    have hplanch : ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) =
        ∫⁻ y : Space 2, S1.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by
      rw [plancherel_lintegral hH₁_int hH₁_L2]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ S1
      · simp [H₁, hy]
      · simp [H₁, hy, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcancel : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal ((t / 2) ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h1 : (4 / t ^ 2) * (t / 2) ^ 2 = 1 := by field_simp [ht.ne']; ring
      rw [h1, ENNReal.ofReal_one]
    calc volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ}
        ≤ volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ} := measure_mono hsub
      _ = ENNReal.ofReal (4 / t ^ 2) *
            (ENNReal.ofReal ((t / 2) ^ 2) * volume {x : Space 2 | ENNReal.ofReal (t / 2) ≤ ‖𝓕 H₁ x‖ₑ}) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x : Space 2, ‖𝓕 H₁ x‖ₑ ^ (2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (4 / t ^ 2) *
            ∫⁻ y : Space 2, S1.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by rw [hplanch]
  -- Layer-cake + Tonelli
  have hlayer := lintegral_rpow_eq_layercake (μ := (volume : Measure (Space 2))) hFH_meas hr_pos
  have hstep1 :
      ∫⁻ t in Ioi (0 : ℝ),
        volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} * ENNReal.ofReal (t ^ (r - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ y : Space 2,
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := ht
    have hmul : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal (t ^ (r - 1)) =
        ENNReal.ofReal (4 * t ^ (r - 3)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : t ^ (r - 1) / t ^ 2 = t ^ (r - 3) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]
        congr 1; push_cast; ring
      linarith [show (4 / t ^ 2) * t ^ (r - 1) = 4 * (t ^ (r - 1) / t ^ 2) by ring]
    calc volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} * ENNReal.ofReal (t ^ (r - 1))
        ≤ (ENNReal.ofReal (4 / t ^ 2) *
            ∫⁻ y : Space 2, {y | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y) *
            ENNReal.ofReal (t ^ (r - 1)) := by gcongr; exact htail_bound t ht_pos
      _ = ENNReal.ofReal (4 * t ^ (r - 3)) *
            ∫⁻ y : Space 2, {y | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y := by
            rw [mul_right_comm, hmul]
      _ = ∫⁻ y : Space 2,
            ENNReal.ofReal (4 * t ^ (r - 3)) *
              {y | ‖H y‖ ≤ α t}.indicator (fun y => ‖H y‖ₑ ^ (2 : ℝ)) y :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ y : Space 2,
            {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
              (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) := by
            refine lintegral_congr fun y => ?_
            by_cases hy : ‖H y‖ ≤ α t <;> simp [hy]
  have hmeas_F : Measurable (fun q : ℝ × Space 2 =>
      {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
        (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) q) := by
    have hα_meas : Measurable α := (measurable_id.div_const _).pow_const _
    have hset : MeasurableSet {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} :=
      measurableSet_le (hH_meas.norm.comp measurable_snd) (hα_meas.comp measurable_fst)
    have hfun : Measurable (fun q : ℝ × Space 2 =>
        ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) :=
      (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_fst.pow_const _))).mul
        (((continuous_enorm.measurable.comp hH_meas).comp measurable_snd).pow_const _)
    exact hfun.indicator hset
  have htonelli :
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ y : Space 2,
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) =
      ∫⁻ y : Space 2,
        ∫⁻ t in Ioi (0 : ℝ),
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) :=
    lintegral_lintegral_swap hmeas_F.aemeasurable
  have hinner : ∀ y : Space 2,
      ∫⁻ t in Ioi (0 : ℝ),
        {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
          (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ₑ ^ r' := by
    intro y
    by_cases hy0 : H y = 0
    · have hzero : ∀ t : ℝ,
          {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
            (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) = 0 := by
        intro t
        by_cases ht : ‖H y‖ ≤ α t
        · simp [Set.indicator_of_mem (show (t, y) ∈ {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} from ht), hy0]
        · simp [Set.indicator_of_notMem (show (t, y) ∉ {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} from ht)]
      simp_rw [hzero]
      simp
    · have hy_pos : 0 < ‖H y‖ := norm_pos_iff.mpr hy0
      let T : ℝ := 2 * m * ‖H y‖ ^ (-(r' - 1))
      have hT_pos : 0 < T := by dsimp [T]; positivity
      have hiff : ∀ t : ℝ, 0 < t → (‖H y‖ ≤ α t ↔ t ≤ T) := by
        intro t ht
        have ht2m : 0 < t / (2 * m) := div_pos ht (by positivity)
        constructor
        · intro hle
          have hpow := Real.rpow_le_rpow_of_nonpos hy_pos hle (show -(r' - 1) ≤ 0 by linarith)
          have hα_inv : (α t) ^ (-(r' - 1)) = t / (2 * m) := by
            dsimp [α]
            rw [← Real.rpow_mul ht2m.le,
              show -(1 / (r' - 1)) * -(r' - 1) = 1 by field_simp [hr'm1_pos.ne'], Real.rpow_one]
          rw [hα_inv] at hpow
          have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 * m by positivity)
          rw [mul_div_cancel₀ _ (by positivity : (2 * m) ≠ 0)] at hmul
          exact hmul
        · intro hle
          have hdiv : t / (2 * m) ≤ ‖H y‖ ^ (-(r' - 1)) := by
            rw [div_le_iff₀ (by positivity)]; linarith
          have hpow := Real.rpow_le_rpow_of_nonpos ht2m hdiv
            (show -(1 / (r' - 1)) ≤ 0 by rw [neg_nonpos]; positivity)
          have hrhs : (‖H y‖ ^ (-(r' - 1))) ^ (-(1 / (r' - 1))) = ‖H y‖ := by
            rw [← Real.rpow_mul hy_pos.le,
              show -(r' - 1) * -(1 / (r' - 1)) = 1 by field_simp [hr'm1_pos.ne'], Real.rpow_one]
          rwa [hrhs] at hpow
      have hsubI : Ioi (0 : ℝ) ∩ {t : ℝ | ‖H y‖ ≤ α t} = Ioc (0 : ℝ) T := by
        ext t
        simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioc]
        exact ⟨fun ⟨ht, hle⟩ => ⟨ht, (hiff t ht).mp hle⟩, fun ⟨ht, hle⟩ => ⟨ht, (hiff t ht).mpr hle⟩⟩
      have hIoc_eq : ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ ((r - 2) - 1)) =
          ENNReal.ofReal (T ^ (r - 2) / (r - 2)) := by
        have hIoc : Ioc (0 : ℝ) T = Ioo (0 : ℝ) T ∪ {T} := by
          ext t; simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
          constructor
          · rintro ⟨ht0, htT⟩; rcases htT.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨ht0, hlt⟩
          · rintro (⟨ht0, hlt⟩ | rfl)
            · exact ⟨ht0, hlt.le⟩
            · exact ⟨hT_pos, le_rfl⟩
        have hdisj : Disjoint (Ioo (0 : ℝ) T) {T} := by
          rw [Set.disjoint_left]; intro t ht1 ht2; rw [mem_singleton_iff] at ht2; linarith [ht1.2]
        rw [hIoc, lintegral_union (measurableSet_singleton T) hdisj,
          Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, add_zero]
        exact lintegral_Ioo_rpow_of_pos hrm2_pos hT_pos.le
      have hmeas_set : MeasurableSet {t : ℝ | ‖H y‖ ≤ α t} :=
        measurableSet_le measurable_const ((measurable_id.div_const _).pow_const _)
      have hrewrite :
          ∫⁻ t in Ioi (0 : ℝ),
            {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
              (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) =
          ENNReal.ofReal 4 * ‖H y‖ₑ ^ (2 : ℝ) *
            ∫⁻ t in Ioc (0 : ℝ) T, ENNReal.ofReal (t ^ ((r - 2) - 1)) := by
        have hind : ∀ t : ℝ,
            {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1}.indicator
              (fun q => ENNReal.ofReal (4 * q.1 ^ (r - 3)) * ‖H q.2‖ₑ ^ (2 : ℝ)) (t, y) =
            {t : ℝ | ‖H y‖ ≤ α t}.indicator
              (fun t => ENNReal.ofReal 4 * ‖H y‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (t ^ ((r - 2) - 1))) t := by
          intro t
          by_cases ht : ‖H y‖ ≤ α t
          · rw [Set.indicator_of_mem (show (t, y) ∈ {q : ℝ × Space 2 | ‖H q.2‖ ≤ α q.1} from ht),
              Set.indicator_of_mem (show t ∈ {t : ℝ | ‖H y‖ ≤ α t} from ht),
              show (r - 2) - 1 = r - 3 by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            ring
          · simp [ht]
        simp_rw [hind]
        rw [lintegral_indicator hmeas_set, Measure.restrict_restrict hmeas_set, Set.inter_comm, hsubI]
        have hne : ENNReal.ofReal 4 * ‖H y‖ₑ ^ (2 : ℝ) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
        exact lintegral_const_mul' _ _ hne
      rw [hrewrite, hIoc_eq]
      have halg : 4 * ‖H y‖ ^ 2 * (T ^ (r - 2) / (r - 2)) =
          ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ ^ r' := by
        have hTpow : T ^ (r - 2) = (2 : ℝ) ^ (r - 2) * m ^ (r - 2) * ‖H y‖ ^ (-(r' - 1) * (r - 2)) := by
          dsimp [T]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) hm_pos.le, ← Real.rpow_mul hy_pos.le]
        have h2pow : (4 : ℝ) * (2 : ℝ) ^ (r - 2) = (2 : ℝ) ^ r := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        have hexp_y : (2 : ℝ) + -(r' - 1) * (r - 2) = r' := by
          dsimp [r]; field_simp [hr'm1_pos.ne']; ring
        have hypow : ‖H y‖ ^ 2 * ‖H y‖ ^ (-(r' - 1) * (r - 2)) = ‖H y‖ ^ r' := by
          rw [← Real.rpow_two ‖H y‖, ← Real.rpow_add hy_pos, hexp_y]
        rw [hTpow]
        calc 4 * ‖H y‖ ^ 2 * ((2 : ℝ) ^ (r - 2) * m ^ (r - 2) * ‖H y‖ ^ (-(r' - 1) * (r - 2)) / (r - 2))
            = (4 * (2 : ℝ) ^ (r - 2)) / (r - 2) * m ^ (r - 2) *
                (‖H y‖ ^ 2 * ‖H y‖ ^ (-(r' - 1) * (r - 2))) := by ring
          _ = ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ ^ r' := by rw [h2pow, hypow]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), halg]
  calc ∫⁻ x : Space 2, ‖𝓕 H x‖ₑ ^ r
      = ENNReal.ofReal r *
          ∫⁻ t in Ioi (0 : ℝ),
            volume {x : Space 2 | ENNReal.ofReal t < ‖𝓕 H x‖ₑ} * ENNReal.ofReal (t ^ (r - 1)) :=
        hlayer
    _ ≤ ENNReal.ofReal r *
          ∫⁻ y : Space 2,
            ENNReal.ofReal ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * ‖H y‖ₑ ^ r' := by
        gcongr
        exact hstep1.trans (htonelli ▸ lintegral_mono hinner)
    _ = ENNReal.ofReal r *
          (ENNReal.ofReal ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * M) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal C * M ^ (r - 1) := by
        rw [hM_eq, ← mul_assoc, ← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hm_pos.le hrm1_pos.le,
          ← ENNReal.ofReal_mul hC_pos.le]
        congr 1
        dsimp [C]
        have hmpow : m ^ (r - 2) * m = m ^ (r - 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one m]
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        calc r * ((2 : ℝ) ^ r / (r - 2) * m ^ (r - 2)) * m
            = (r * (2 : ℝ) ^ r / (r - 2)) * (m ^ (r - 2) * m) := by ring
          _ = (r * (2 : ℝ) ^ r / (r - 2)) * m ^ (r - 1) := by rw [hmpow]
