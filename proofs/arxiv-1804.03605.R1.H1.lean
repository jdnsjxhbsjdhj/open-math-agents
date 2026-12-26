-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_1804_03605_R1

open MeasureTheory Real Set
open scoped ENNReal FourierTransform

section Helpers

private lemma norm_paraboloid_phase {d : ℕ}
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ))‖ = 1 := by
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_I_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_paraboloidExtension {d : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    Continuous (OMA.S_arxiv_1804_03605.paraboloidExtension f) := by
  unfold OMA.S_arxiv_1804_03605.paraboloidExtension
  refine continuous_of_dominated (bound := fun ξ => ‖f ξ‖) ?_ ?_ f.integrable.norm ?_
  · intro z
    exact ((show Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ))) by
      fun_prop).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
  · intro z
    filter_upwards with ξ
    rw [norm_mul, norm_paraboloid_phase, one_mul]
  · filter_upwards with ξ
    fun_prop

private lemma memLp_two_of_integrable_of_bound {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {g : V → ℂ} (hg : Integrable g μ) {B : ℝ} (hbound : ∀ x, ‖g x‖ ≤ B) :
    MemLp g 2 μ := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hle : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal B * ∫⁻ x, ‖g x‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbound x)
  exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)).ne

private lemma lintegral_enorm_sq_eq_eLpNorm_sq {V : Type*} [MeasurableSpace V] {μ : Measure V}
    (g : V → ℂ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = (eLpNorm g 2 μ) ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end Helpers

section PlancherelL1L2

private lemma fourier_toLp_ae_eq_fourier
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {g : V → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ((𝓕 (hg2.toLp g) : Lp ℂ 2 volume) : V → ℂ) =ᵐ[volume] 𝓕 g := by
  let F₂ : Lp ℂ 2 volume := 𝓕 (hg2.toLp g)
  refine ae_eq_of_integral_contDiff_smul_eq ?_ ?_ ?_
  · exact (Lp.memLp F₂).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg1).locallyIntegrable
  · intro φ hφ_smooth hφ_cpt
    have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
    have hψ_smooth := Complex.ofRealCLM.contDiff.comp hφ_smooth
    let ψ : SchwartzMap V ℂ := hψ_cpt.toSchwartzMap hψ_smooth
    have hψ_eq : ∀ x, (ψ x : ℂ) = (φ x : ℂ) := fun _ => rfl
    have hlhs : ∫ x, φ x • (F₂ : V → ℂ) x = (Lp.toTemperedDistribution F₂) ψ := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hψ_eq, Complex.real_smul, smul_eq_mul]
    have hrhs : ∫ x, φ x • 𝓕 g x = ∫ x, ψ x • 𝓕 g x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hψ_eq, Complex.real_smul, smul_eq_mul]
    rw [hlhs, hrhs]
    dsimp only [F₂]
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    have hswap : ∫ x, (𝓕 ψ) x • (hg2.toLp g : V → ℂ) x = ∫ x, (𝓕 (ψ : V → ℂ)) x • g x := by
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx, SchwartzMap.fourier_coe]
    rw [hswap]
    have hflip : (innerₗ V).flip = innerₗ V := by
      ext u v
      exact real_inner_comm u v
    have hbilin := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (μ := (volume : Measure V)) (ν := (volume : Measure V)) (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner ψ.integrable hg1
    rw [hflip] at hbilin
    exact hbilin

private lemma lintegral_enorm_sq_fourier_of_integrable_of_memLp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {g : V → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫⁻ w, ‖𝓕 g w‖ₑ ^ 2 = ∫⁻ v, ‖g v‖ₑ ^ 2 := by
  let F₂ : Lp ℂ 2 volume := 𝓕 (hg2.toLp g)
  have hae : (F₂ : V → ℂ) =ᵐ[volume] 𝓕 g := fourier_toLp_ae_eq_fourier hg1 hg2
  have hnorm : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
    have h1 : ‖F₂‖ₑ = ‖hg2.toLp g‖ₑ := by
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
      congr 1
      exact NNReal.eq (Lp.norm_fourier_eq (hg2.toLp g))
    rw [Lp.enorm_toLp hg2] at h1
    rw [← eLpNorm_congr_ae hae, ← Lp.enorm_def]
    exact h1
  rw [lintegral_enorm_sq_eq_eLpNorm_sq (𝓕 g), lintegral_enorm_sq_eq_eLpNorm_sq g, hnorm]

private lemma lintegral_enorm_sq_fourierInv_of_integrable_of_memLp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {g : V → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫⁻ w, ‖𝓕⁻ g w‖ₑ ^ 2 = ∫⁻ v, ‖g v‖ₑ ^ 2 := by
  have hneg : ∫⁻ w : V, ‖𝓕⁻ g w‖ₑ ^ 2 = ∫⁻ w : V, ‖𝓕 g (-w)‖ₑ ^ 2 := by
    refine lintegral_congr fun w => ?_
    rw [Real.fourierInv_eq_fourier_neg]
  rw [hneg]
  have hmp : MeasurePreserving (fun w : V => -w) volume volume := Measure.measurePreserving_neg _
  rw [hmp.lintegral_comp_emb (MeasurableEquiv.neg V).measurableEmbedding (fun w => ‖𝓕 g w‖ₑ ^ 2)]
  exact lintegral_enorm_sq_fourier_of_integrable_of_memLp hg1 hg2

private lemma lintegral_comp_smul_of_pos
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]
    {R : ℝ} (hR : 0 < R) (f : V → ℝ≥0∞) :
    ∫⁻ x : V, f (R • x) = ENNReal.ofReal ((R ^ Module.finrank ℝ V)⁻¹) * ∫⁻ y : V, f y := by
  let e : V ≃ᵐ V := (Homeomorph.smul (Units.mk0 R hR.ne')).toMeasurableEquiv
  have he_fun : (e : V → V) = fun x => R • x := rfl
  have hmap : Measure.map e (volume : Measure V) =
      ENNReal.ofReal |(R ^ Module.finrank ℝ V)⁻¹| • (volume : Measure V) := by
    rw [he_fun]
    exact Measure.map_addHaar_smul (volume : Measure V) hR.ne'
  have hle : ∫⁻ x : V, f (R • x) = ∫⁻ y : V, f y ∂Measure.map e volume := by
    rw [lintegral_map_equiv f e]
    rfl
  rw [hle, hmap, lintegral_smul_measure, smul_eq_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _))]

private lemma lintegral_enorm_sq_exp_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {g : V → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫⁻ x : V, ‖∫ v : V, Complex.exp (Complex.I * ((inner ℝ x v : ℝ) : ℂ)) * g v‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * Real.pi) ^ Module.finrank ℝ V) * ∫⁻ v : V, ‖g v‖ₑ ^ 2 := by
  have heq : ∀ x : V,
      (∫ v : V, Complex.exp (Complex.I * ((inner ℝ x v : ℝ) : ℂ)) * g v) =
        𝓕⁻ g ((2 * Real.pi)⁻¹ • x) := by
    intro x
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 1
    rw [mul_comm Complex.I]
    congr 1
    have hinner : 2 * Real.pi * inner ℝ v ((2 * Real.pi)⁻¹ • x) = inner ℝ x v := by
      rw [inner_smul_right, real_inner_comm v x]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [h2pi]
    congr 1
    exact_mod_cast hinner.symm
  simp_rw [heq]
  have hpos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  rw [lintegral_comp_smul_of_pos hpos (fun y => ‖𝓕⁻ g y‖ₑ ^ 2)]
  rw [inv_pow, inv_inv]
  rw [lintegral_enorm_sq_fourierInv_of_integrable_of_memLp hg1 hg2]

private lemma lintegral_enorm_sq_exp_mul
    {α : ℝ} (hα : 0 < α) {h : ℝ → ℂ} (hh1 : Integrable h volume) (hh2 : MemLp h 2 volume) :
    ∫⁻ t : ℝ, ‖∫ r : ℝ, Complex.exp (Complex.I * ((α * t * r : ℝ) : ℂ)) * h r‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi / α) * ∫⁻ r : ℝ, ‖h r‖ₑ ^ 2 := by
  have heq : ∀ t : ℝ,
      (∫ r : ℝ, Complex.exp (Complex.I * ((α * t * r : ℝ) : ℂ)) * h r) =
        𝓕⁻ h ((α / (2 * Real.pi)) • t) := by
    intro t
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 1
    rw [mul_comm Complex.I]
    congr 1
    have hinner : 2 * Real.pi * inner ℝ r ((α / (2 * Real.pi)) • t) = α * t * r := by
      rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [h2pi]
    congr 1
    exact_mod_cast hinner.symm
  simp_rw [heq]
  have hpos : (0 : ℝ) < α / (2 * Real.pi) := by positivity
  rw [lintegral_comp_smul_of_pos hpos (fun y => ‖𝓕⁻ h y‖ₑ ^ 2)]
  rw [Module.finrank_self, pow_one, inv_div]
  rw [lintegral_enorm_sq_fourierInv_of_integrable_of_memLp hh1 hh2]

end PlancherelL1L2

section PolarAndCauchySchwarz

private lemma integral_eq_half_integral_Ioi_polarSq
    {φ : ℝ × ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume) :
    ∫ w : ℝ × ℝ, φ w =
      (1 / 2 : ℂ) * ∫ r in Set.Ioi (0 : ℝ),
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ) := by
  rw [← integral_comp_polarCoord_symm φ]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => p.1 • φ (polarCoord.symm p))
      polarCoord.target volume := by
    refine ⟨?_, ?_⟩
    · exact (continuous_fst.smul (hφ_cont.comp continuous_polarCoord_symm)).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_enorm]
      calc
        ∫⁻ p in polarCoord.target, ‖p.1 • φ (polarCoord.symm p)‖ₑ
            = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * ‖φ (polarCoord.symm p)‖ₑ := by
              refine setLIntegral_congr_fun polarCoord.open_target.measurableSet (fun p hp => ?_)
              rw [enorm_smul, Real.enorm_eq_ofReal (le_of_lt hp.1)]
        _ = ∫⁻ w : ℝ × ℝ, ‖φ w‖ₑ := lintegral_comp_polarCoord_symm (fun w => ‖φ w‖ₑ)
        _ < ⊤ := hφ_int.2
  rw [polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hpull :
      ∫ ρ in Set.Ioi (0 : ℝ),
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, ρ • φ (polarCoord.symm (ρ, θ)) =
        (1 / 2 : ℝ) • ∫ ρ in Set.Ioi (0 : ℝ),
          ((2 : ℝ) * ρ ^ ((2 : ℝ) - 1)) •
            ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              φ (Real.sqrt (ρ ^ (2 : ℝ)) * Real.cos θ, Real.sqrt (ρ ^ (2 : ℝ)) * Real.sin θ) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
    have hρpos : 0 < ρ := hρ
    rw [integral_smul, smul_smul]
    have hcoef : (1 / 2 : ℝ) * (2 * ρ ^ ((2 : ℝ) - 1)) = ρ := by
      have hpow : ρ ^ ((2 : ℝ) - 1) = ρ := by norm_num
      rw [hpow]
      ring
    rw [hcoef]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    have hsq : Real.sqrt (ρ ^ (2 : ℝ)) = ρ := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sqrt_sq hρpos.le]
    simp only [polarCoord_symm_apply, hsq]
  rw [hpull]
  rw [integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)
    (g := fun r => ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ))]
  rw [Complex.real_smul]
  push_cast
  rfl

private lemma lintegral_Ioi_polarSq_eq_two_mul
    {ψ : ℝ × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ r in Set.Ioi (0 : ℝ),
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ψ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ) =
      ENNReal.ofReal 2 * ∫⁻ w : ℝ × ℝ, ψ w := by
  have himg : (fun ρ : ℝ => ρ ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact sq_pos_of_pos hρ
    · intro hr
      exact ⟨Real.sqrt r, Real.sqrt_pos.mpr hr, Real.sq_sqrt hr.le⟩
  have hinj : Set.InjOn (fun ρ : ℝ => ρ ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : 0 ≤ x := le_of_lt hx
    have hy' : 0 ≤ y := le_of_lt hy
    nlinarith
  have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * ρ) (Set.Ioi (0 : ℝ)) ρ := by
    intro ρ _
    simpa using (hasDerivAt_pow 2 ρ).hasDerivWithinAt
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun r => ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
      ψ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ))
  rw [himg] at h1
  rw [h1]
  have h2 :
      ∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |2 * ρ| *
            ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ψ (Real.sqrt (ρ ^ 2) * Real.cos θ, Real.sqrt (ρ ^ 2) * Real.sin θ) =
        ENNReal.ofReal 2 *
          ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal ρ * ψ (polarCoord.symm (ρ, θ)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
    have hρpos : 0 < ρ := hρ
    rw [abs_of_pos (by positivity : 0 < 2 * ρ), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
      mul_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
    simp only [polarCoord_symm_apply, Real.sqrt_sq hρpos.le]
  rw [h2]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ψ (polarCoord.symm p)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact hψ.comp continuous_polarCoord_symm.measurable
  rw [← setLIntegral_prod _ hmeas.aemeasurable]
  rw [← Measure.volume_eq_prod, ← polarCoord_target]
  have hpol := lintegral_comp_polarCoord_symm ψ
  simpa only [smul_eq_mul] using congrArg (ENNReal.ofReal 2 * ·) hpol

private lemma enorm_sq_setIntegral_Ioo_le
    {g : ℝ → ℂ} (hg_cont : Continuous g) :
    ‖∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖ₑ ^ 2 := by
  have hIoo_sub : Set.Ioo (-Real.pi) Real.pi ⊆ Set.Icc (-Real.pi) Real.pi := Set.Ioo_subset_Icc_self
  have hg_int : IntegrableOn g (Set.Ioo (-Real.pi) Real.pi) volume :=
    (hg_cont.integrableOn_Icc).mono_set hIoo_sub
  have hgnorm_int : IntegrableOn (fun θ => ‖g θ‖) (Set.Ioo (-Real.pi) Real.pi) volume :=
    hg_int.norm
  have hgsq_int : IntegrableOn (fun θ => ‖g θ‖ ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume :=
    ((hg_cont.norm.pow 2).integrableOn_Icc).mono_set hIoo_sub
  have hvol : (volume (Set.Ioo (-Real.pi) Real.pi)).toReal = 2 * Real.pi := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hcs :
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖) ^ 2 ≤
        (2 * Real.pi) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖ ^ 2 := by
    set I₁ : ℝ := ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖
    set I₂ : ℝ := ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖ ^ 2
    set c : ℝ := I₁ / (2 * Real.pi)
    have hconst_int : IntegrableOn (fun _ : ℝ => c ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hcmul_int : IntegrableOn (fun θ : ℝ => (2 * c) * ‖g θ‖) (Set.Ioo (-Real.pi) Real.pi) volume :=
      hgnorm_int.const_mul (2 * c)
    have hdiff_int : IntegrableOn (fun θ : ℝ => ‖g θ‖ ^ 2 - (2 * c) * ‖g θ‖)
        (Set.Ioo (-Real.pi) Real.pi) volume :=
      hgsq_int.sub hcmul_int
    have hnonneg : 0 ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi, (‖g θ‖ - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo (fun θ _ => sq_nonneg _)
    have hexpand :
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, (‖g θ‖ - c) ^ 2 =
          I₂ - 2 * c * I₁ + c ^ 2 * (2 * Real.pi) := by
      have hsub : (fun θ => (‖g θ‖ - c) ^ 2) =
          fun θ => (‖g θ‖ ^ 2 - (2 * c) * ‖g θ‖) + c ^ 2 := by
        ext θ; ring
      rw [hsub, integral_add hdiff_int hconst_int, integral_sub hgsq_int hcmul_int,
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def, hvol,
        mul_comm (2 * Real.pi) (c ^ 2)]
    rw [hexpand] at hnonneg
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hc_eq : c * (2 * Real.pi) = I₁ := div_mul_cancel₀ I₁ h2pi.ne'
    have hmul : 0 ≤ (2 * Real.pi) * (I₂ - 2 * c * I₁ + c ^ 2 * (2 * Real.pi)) :=
      mul_nonneg h2pi.le hnonneg
    nlinarith
  have hnorm_le :
      ‖∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ‖ ^ 2 ≤
        (2 * Real.pi) * ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖ ^ 2 := by
    have h1 : ‖∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ‖ ≤
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖ :=
      norm_integral_le_integral_norm _
    have h2 : ‖∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ‖ ^ 2 ≤
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖g θ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans hcs
  have hofReal := ENNReal.ofReal_le_ofReal hnorm_le
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hofReal
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hofReal
  refine hofReal.trans_eq ?_
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hgsq_int (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma lintegral_enorm_sq_radial_osc_le
    {α : ℝ} (hα : 0 < α) {φ : ℝ × ℝ → ℂ} (hφ_cont : Continuous φ) (hφ_int : Integrable φ volume)
    {B : ℝ} (hB : 0 ≤ B) (hφ_bdd : ∀ w : ℝ × ℝ, ‖φ w‖ ≤ B) :
    ∫⁻ t : ℝ, ‖∫ w : ℝ × ℝ,
        Complex.exp (Complex.I * ((α * t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) * φ w‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi ^ 2 / α) * ∫⁻ w : ℝ × ℝ, ‖φ w‖ₑ ^ 2 := by
  let H : ℝ → ℂ := fun r =>
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)
  let h : ℝ → ℂ := Set.Ioi (0 : ℝ) |>.indicator H
  have hH_meas : StronglyMeasurable H := by
    have hc : Continuous (fun p : ℝ × ℝ =>
        φ (Real.sqrt p.1 * Real.cos p.2, Real.sqrt p.1 * Real.sin p.2)) :=
      hφ_cont.comp
        ((Real.continuous_sqrt.comp continuous_fst |>.mul (Real.continuous_cos.comp continuous_snd)).prodMk
          (Real.continuous_sqrt.comp continuous_fst |>.mul (Real.continuous_sin.comp continuous_snd)))
    exact hc.stronglyMeasurable.integral_prod_right'
  have hh_int : Integrable h volume := by
    refine ⟨(hH_meas.indicator measurableSet_Ioi).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have h1 : ∫⁻ r : ℝ, ‖h r‖ₑ = ∫⁻ r in Set.Ioi (0 : ℝ), ‖H r‖ₑ := by
      dsimp only [h]
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr]
    rw [h1]
    have h2 : ∫⁻ r in Set.Ioi (0 : ℝ), ‖H r‖ₑ ≤
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ‖φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)‖ₑ :=
      setLIntegral_mono' measurableSet_Ioi (fun r _ => enorm_integral_le_lintegral_enorm _)
    refine h2.trans_lt ?_
    rw [lintegral_Ioi_polarSq_eq_two_mul hφ_cont.enorm.measurable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_int.2
  have hh_bdd : ∀ r : ℝ, ‖h r‖ ≤ (2 * Real.pi) * B := by
    intro r
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · simp only [h, Set.indicator_of_mem hr, H]
      calc
        ‖∫ θ in Set.Ioo (-Real.pi) Real.pi,
            φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)‖
            ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi,
                ‖φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _θ in Set.Ioo (-Real.pi) Real.pi, B := by
              have hcont_r : Continuous (fun θ : ℝ =>
                  ‖φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)‖) :=
                hφ_cont.norm.comp
                  ((continuous_const.mul Real.continuous_cos).prodMk
                    (continuous_const.mul Real.continuous_sin))
              refine setIntegral_mono_on
                (hcont_r.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
                (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
                measurableSet_Ioo (fun θ _ => hφ_bdd _)
        _ = (2 * Real.pi) * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
                ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
              ring
    · simp only [h, Set.indicator_of_notMem hr, norm_zero]
      positivity
  have hh_mem2 : MemLp h 2 volume := memLp_two_of_integrable_of_bound hh_int hh_bdd
  have hpolar : ∀ t : ℝ,
      ‖∫ w : ℝ × ℝ, Complex.exp (Complex.I * ((α * t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) * φ w‖ₑ =
        ENNReal.ofReal (1 / 2) *
          ‖∫ r : ℝ, Complex.exp (Complex.I * ((α * t * r : ℝ) : ℂ)) * h r‖ₑ := by
    intro t
    have hφt_cont : Continuous (fun w : ℝ × ℝ =>
        Complex.exp (Complex.I * ((α * t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) * φ w) :=
      (by fun_prop : Continuous (fun w : ℝ × ℝ =>
        Complex.exp (Complex.I * ((α * t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)))).mul hφ_cont
    have hφt_int : Integrable (fun w : ℝ × ℝ =>
        Complex.exp (Complex.I * ((α * t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) * φ w) volume := by
      refine hφ_int.norm.mono' hφt_cont.aestronglyMeasurable ?_
      filter_upwards with w
      rw [norm_mul, norm_exp_I_ofReal, one_mul]
    have hpol := integral_eq_half_integral_Ioi_polarSq hφt_cont hφt_int
    have hinner_eq :
        ∫ r in Set.Ioi (0 : ℝ),
            ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              Complex.exp (Complex.I * ((α * t * ((Real.sqrt r * Real.cos θ) ^ 2 +
                (Real.sqrt r * Real.sin θ) ^ 2) : ℝ) : ℂ)) *
              φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ) =
          ∫ r : ℝ, Complex.exp (Complex.I * ((α * t * r : ℝ) : ℂ)) * h r := by
      rw [← integral_indicator measurableSet_Ioi]
      have hcongr : ∀ r : ℝ,
          Set.indicator (Set.Ioi (0 : ℝ))
            (fun r => ∫ θ in Set.Ioo (-Real.pi) Real.pi,
              Complex.exp (Complex.I * ((α * t * ((Real.sqrt r * Real.cos θ) ^ 2 +
                (Real.sqrt r * Real.sin θ) ^ 2) : ℝ) : ℂ)) *
              φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)) r =
          Complex.exp (Complex.I * ((α * t * r : ℝ) : ℂ)) * h r := by
        intro r
        by_cases hr : r ∈ Set.Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem hr, h, H]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
          have htrig : (Real.sqrt r * Real.cos θ) ^ 2 + (Real.sqrt r * Real.sin θ) ^ 2 = r := by
            have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (le_of_lt hr)
            have hsc := Real.cos_sq_add_sin_sq θ
            nlinarith
          rw [htrig]
        · simp only [Set.indicator_of_notMem hr, h, mul_zero]
      simp_rw [hcongr]
    rw [hinner_eq] at hpol
    rw [← ofReal_norm, hpol, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2), ofReal_norm]
  simp_rw [hpolar, mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  rw [lintegral_enorm_sq_exp_mul hα hh_int hh_mem2]
  have hcoeff1 : ENNReal.ofReal (1 / 2) ^ 2 * ENNReal.ofReal (2 * Real.pi / α) =
      ENNReal.ofReal (Real.pi / (2 * α)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hα.ne']
  rw [← mul_assoc, hcoeff1]
  have hh_lint : ∫⁻ r : ℝ, ‖h r‖ₑ ^ 2 = ∫⁻ r in Set.Ioi (0 : ℝ), ‖H r‖ₑ ^ 2 := by
    dsimp only [h]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr]
  rw [hh_lint]
  have hcs_r : ∫⁻ r in Set.Ioi (0 : ℝ), ‖H r‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ‖φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi (fun r _ => ?_)
    refine enorm_sq_setIntegral_Ioo_le ?_
    exact hφ_cont.comp
      ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
  calc
    ENNReal.ofReal (Real.pi / (2 * α)) * ∫⁻ r in Set.Ioi (0 : ℝ), ‖H r‖ₑ ^ 2
        ≤ ENNReal.ofReal (Real.pi / (2 * α)) * (ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ r in Set.Ioi (0 : ℝ),
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                ‖φ (Real.sqrt r * Real.cos θ, Real.sqrt r * Real.sin θ)‖ₑ ^ 2) := by
          gcongr
    _ = ENNReal.ofReal (Real.pi / (2 * α)) * (ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal 2 * ∫⁻ w : ℝ × ℝ, ‖φ w‖ₑ ^ 2)) := by
          congr 2
          exact lintegral_Ioi_polarSq_eq_two_mul (hφ_cont.enorm.measurable.pow_const 2)
    _ = ENNReal.ofReal (2 * Real.pi ^ 2 / α) * ∫⁻ w : ℝ × ℝ, ‖φ w‖ₑ ^ 2 := by
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hα.ne']

end PolarAndCauchySchwarz

section DensityExtension

private lemma exists_extension_of_lintegral_bound {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq0 : q ≠ 0) (hqt : q ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d),
        ‖OMA.S_arxiv_1804_03605.paraboloidExtension f z‖ₑ ^ q.toReal ≤
      ENNReal.ofReal (C ^ q.toReal) *
        (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖f ξ‖ₑ ^ 2) ^ (q.toReal / 2)) :
    ∃ E : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ q (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
        (fun z => E (f.toLp 2 volume) z) =ᵐ[volume]
          OMA.S_arxiv_1804_03605.paraboloidExtension f := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hmem : ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      MemLp (OMA.S_arxiv_1804_03605.paraboloidExtension f) q volume := by
    intro f
    refine ⟨(continuous_paraboloidExtension f).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hf2 : ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖f ξ‖ₑ ^ 2 < ⊤ := by
      rw [lintegral_enorm_sq_eq_eLpNorm_sq]
      exact ENNReal.pow_lt_top (f.memLp 2 volume).2
    have hlt : ENNReal.ofReal (C ^ q.toReal) *
        (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖f ξ‖ₑ ^ 2) ^ (q.toReal / 2) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf2.ne)
    exact ((hbound f).trans_lt hlt).ne
  have hnorm_bound : ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      ‖(hmem f).toLp (OMA.S_arxiv_1804_03605.paraboloidExtension f)‖ ≤ C * ‖f.toLp 2 volume‖ := by
    intro f
    rw [Lp.norm_toLp _ (hmem f), SchwartzMap.norm_toLp]
    have heLp_le :
        eLpNorm (OMA.S_arxiv_1804_03605.paraboloidExtension f) q volume ≤
          ENNReal.ofReal C * eLpNorm f 2 volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt]
      have h1 := ENNReal.rpow_le_rpow (hbound f) (show (0 : ℝ) ≤ 1 / q.toReal by positivity)
      refine h1.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hCpow : (ENNReal.ofReal (C ^ q.toReal)) ^ (1 / q.toReal) = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hC hq_pos.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      rw [hCpow]
      congr 1
      rw [← ENNReal.rpow_mul]
      have hexp : q.toReal / 2 * (1 / q.toReal) = 1 / 2 := by
        field_simp [hq_pos.ne']
      rw [hexp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun ξ => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    have hf2_ne : eLpNorm f 2 volume ≠ ⊤ := (f.memLp 2 volume).2.ne
    have hmul_ne : ENNReal.ofReal C * eLpNorm f 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf2_ne
    exact (ENNReal.toReal_mono hmul_ne heLp_le).trans_eq (by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])
  let T : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ →ₗ[ℂ]
      Lp ℂ q (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun f => (hmem f).toLp (OMA.S_arxiv_1804_03605.paraboloidExtension f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp] with z hfg hadd hf hg
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        unfold OMA.S_arxiv_1804_03605.paraboloidExtension
        have hint_f : Integrable (fun ξ =>
            Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * f ξ) volume := by
          refine f.integrable.norm.mono' ?_ ?_
          · exact ((show Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
              Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ))) by
              fun_prop).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
          · filter_upwards with ξ
            rw [norm_mul, norm_paraboloid_phase, one_mul]
        have hint_g : Integrable (fun ξ =>
            Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * g ξ) volume := by
          refine g.integrable.norm.mono' ?_ ?_
          · exact ((show Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
              Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ))) by
              fun_prop).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
          · filter_upwards with ξ
            rw [norm_mul, norm_paraboloid_phase, one_mul]
        rw [← integral_add hint_f hint_g]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _), (hmem f).coeFn_toLp] with z hcf hsmul hf
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, smul_eq_mul]
        unfold OMA.S_arxiv_1804_03605.paraboloidExtension
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [smul_apply, smul_eq_mul, mul_left_comm] }
  let e : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
  have hdense : DenseRange e := SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine ⟨T.extendOfNorm e, fun f => ?_⟩
  have heq : T.extendOfNorm e (f.toLp 2 volume) = T f :=
    LinearMap.extendOfNorm_eq hdense ⟨C, hnorm_bound⟩ f
  rw [heq]
  exact (hmem f).coeFn_toLp

end DensityExtension

section CaseD2Q4

private noncomputable def toE2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma volume_preserving_toE2 : MeasurePreserving toE2 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma continuous_toE2 : Continuous toE2 := by
  have h1 : Continuous (fun p : ℝ × ℝ => (Fin.cons p.1 (Fin.cons p.2 finZeroElim) : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> fun_prop
  have h2 : (toE2 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p => WithLp.toLp 2 (Fin.cons p.1 (Fin.cons p.2 finZeroElim)) := by
    ext p i
    fin_cases i <;> rfl
  rw [h2]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h1

private lemma norm_sq_toE2 (p : ℝ × ℝ) : ‖toE2 p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_add_sub_half {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ζ w : V) :
    ‖(1 / 2 : ℝ) • ζ + w‖ ^ 2 + ‖(1 / 2 : ℝ) • ζ - w‖ ^ 2 =
      (1 / 2 : ℝ) * ‖ζ‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  ring

private noncomputable def halfAddSubEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : (V × V) ≃ᵐ (V × V) :=
  { toFun := fun p => ((1 / 2 : ℝ) • p.1 + p.2, (1 / 2 : ℝ) • p.1 - p.2)
    invFun := fun q => (q.1 + q.2, (1 / 2 : ℝ) • (q.1 - q.2))
    left_inv := fun ⟨ζ, w⟩ => by
      ext <;> dsimp only
      · rw [add_add_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
      · rw [add_sub_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
    right_inv := fun ⟨ξ, η⟩ => by
      ext <;> dsimp only
      · rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num
      · rw [smul_add, smul_sub, add_sub_sub_cancel, ← add_smul]; norm_num
    measurable_toFun :=
      ((continuous_const.smul continuous_fst |>.add continuous_snd).prodMk
        (continuous_const.smul continuous_fst |>.sub continuous_snd)).measurable
    measurable_invFun :=
      ((continuous_fst.add continuous_snd).prodMk
        (continuous_const.smul (continuous_fst.sub continuous_snd))).measurable }

private lemma measurePreserving_halfAddSubEquiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)] :
    MeasurePreserving (halfAddSubEquiv V) volume volume := by
  refine ⟨(halfAddSubEquiv V).measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  let g : V × V → ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  change ∫⁻ x, g x ∂Measure.map (halfAddSubEquiv V) volume = ∫⁻ x, g x
  rw [lintegral_map hg (halfAddSubEquiv V).measurable]
  rw [Measure.volume_eq_prod,
    lintegral_prod (f := fun a : V × V => g (halfAddSubEquiv V a))
      (hg.comp (halfAddSubEquiv V).measurable).aemeasurable]
  have h1 : ∀ ζ : V,
      ∫⁻ w : V, g ((1 / 2 : ℝ) • ζ + w, (1 / 2 : ℝ) • ζ - w) =
        ∫⁻ u : V, g (u, ζ - u) := by
    intro ζ
    have hshift := lintegral_add_left_eq_self
      (fun u : V => g (u, ζ - u)) ((1 / 2 : ℝ) • ζ) (μ := (volume : Measure V))
    rw [← hshift]
    refine lintegral_congr fun w => ?_
    congr 2
    rw [sub_add_eq_sub_sub]
    have hhalf : ζ - (1 / 2 : ℝ) • ζ = (1 / 2 : ℝ) • ζ := by module
    rw [hhalf]
  simp_rw [halfAddSubEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, h1]
  rw [lintegral_lintegral_swap (by
    exact (hg.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))).aemeasurable)]
  have h2 : ∀ u : V, ∫⁻ ζ : V, g (u, ζ - u) = ∫⁻ v : V, g (u, v) := fun u =>
    lintegral_sub_right_eq_self (fun v : V => g (u, v)) u (μ := (volume : Measure V))
  simp_rw [h2]
  rw [← lintegral_prod _ hg.aemeasurable]

private lemma sq_paraboloidExtension_d2
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (OMA.S_arxiv_1804_03605.paraboloidExtension f (t, x)) ^ 2 =
      ∫ ζ : EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * ((inner ℝ x ζ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((t * ‖ζ‖ ^ 2 / 2 : ℝ) : ℂ)) *
            ∫ w : EuclideanSpace ℝ (Fin 2),
              Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) *
                (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w))) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  rw [sq]
  unfold OMA.S_arxiv_1804_03605.paraboloidExtension
  rw [← integral_prod_mul, ← Measure.volume_eq_prod]
  have hmp : MeasurePreserving (halfAddSubEquiv E2) volume volume :=
    measurePreserving_halfAddSubEquiv
  rw [← hmp.integral_comp (halfAddSubEquiv E2).measurableEmbedding]
  have hint_prod : Integrable (fun p : E2 × E2 =>
      (Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • p.1 + p.2‖ ^ 2 +
        inner ℝ x ((1 / 2 : ℝ) • p.1 + p.2) : ℝ) : ℂ)) * f ((1 / 2 : ℝ) • p.1 + p.2)) *
      (Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • p.1 - p.2‖ ^ 2 +
        inner ℝ x ((1 / 2 : ℝ) • p.1 - p.2) : ℝ) : ℂ)) * f ((1 / 2 : ℝ) • p.1 - p.2))) volume := by
    have hbase : Integrable (fun q : E2 × E2 =>
        (Complex.exp (Complex.I * ((t * ‖q.1‖ ^ 2 + inner ℝ x q.1 : ℝ) : ℂ)) * f q.1) *
        (Complex.exp (Complex.I * ((t * ‖q.2‖ ^ 2 + inner ℝ x q.2 : ℝ) : ℂ)) * f q.2)) volume := by
      have hf1 : Integrable (fun ξ : E2 =>
          Complex.exp (Complex.I * ((t * ‖ξ‖ ^ 2 + inner ℝ x ξ : ℝ) : ℂ)) * f ξ) volume := by
        refine f.integrable.norm.mono' ?_ ?_
        · exact ((show Continuous (fun ξ : E2 =>
            Complex.exp (Complex.I * ((t * ‖ξ‖ ^ 2 + inner ℝ x ξ : ℝ) : ℂ))) by
            fun_prop).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
        · filter_upwards with ξ
          rw [norm_mul, norm_exp_I_ofReal, one_mul]
      exact hf1.mul_prod hf1
    exact (hmp.integrable_comp_emb (halfAddSubEquiv E2).measurableEmbedding).mpr hbase
  dsimp only [halfAddSubEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have hsum : ((1 / 2 : ℝ) • ζ + w) + ((1 / 2 : ℝ) • ζ - w) = ζ := by
    rw [add_add_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
  have hsq := norm_sq_add_sub_half ζ w
  have hexp :
      Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • ζ + w‖ ^ 2 +
          inner ℝ x ((1 / 2 : ℝ) • ζ + w) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • ζ - w‖ ^ 2 +
          inner ℝ x ((1 / 2 : ℝ) • ζ - w) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((inner ℝ x ζ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((t * ‖ζ‖ ^ 2 / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hreal :
        (t * ‖(1 / 2 : ℝ) • ζ + w‖ ^ 2 + inner ℝ x ((1 / 2 : ℝ) • ζ + w)) +
        (t * ‖(1 / 2 : ℝ) • ζ - w‖ ^ 2 + inner ℝ x ((1 / 2 : ℝ) • ζ - w)) =
        inner ℝ x ζ + (t * ‖ζ‖ ^ 2 / 2 + 2 * t * ‖w‖ ^ 2) := by
      have hinn : inner ℝ x ((1 / 2 : ℝ) • ζ + w) + inner ℝ x ((1 / 2 : ℝ) • ζ - w) =
          inner ℝ x ζ := by
        rw [← inner_add_right, hsum]
      linarith [congrArg (t * ·) hsq]
    have hC : ((t * ‖(1 / 2 : ℝ) • ζ + w‖ ^ 2 + inner ℝ x ((1 / 2 : ℝ) • ζ + w) : ℝ) : ℂ) +
        ((t * ‖(1 / 2 : ℝ) • ζ - w‖ ^ 2 + inner ℝ x ((1 / 2 : ℝ) • ζ - w) : ℝ) : ℂ) =
        ((inner ℝ x ζ : ℝ) : ℂ) +
        (((t * ‖ζ‖ ^ 2 / 2 : ℝ) : ℂ) + ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) := by
      exact_mod_cast hreal
    linear_combination Complex.I * hC
  calc
    (Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • ζ + w‖ ^ 2 +
        inner ℝ x ((1 / 2 : ℝ) • ζ + w) : ℝ) : ℂ)) * f ((1 / 2 : ℝ) • ζ + w)) *
      (Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • ζ - w‖ ^ 2 +
        inner ℝ x ((1 / 2 : ℝ) • ζ - w) : ℝ) : ℂ)) * f ((1 / 2 : ℝ) • ζ - w))
        = (Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • ζ + w‖ ^ 2 +
            inner ℝ x ((1 / 2 : ℝ) • ζ + w) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * ‖(1 / 2 : ℝ) • ζ - w‖ ^ 2 +
            inner ℝ x ((1 / 2 : ℝ) • ζ - w) : ℝ) : ℂ))) *
          (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w)) := by ring
    _ = (Complex.exp (Complex.I * ((inner ℝ x ζ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((t * ‖ζ‖ ^ 2 / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)))) *
          (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w)) := by rw [hexp]
    _ = Complex.exp (Complex.I * ((inner ℝ x ζ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((t * ‖ζ‖ ^ 2 / 2 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) *
              (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w)))) := by ring

private lemma lintegral_bound_d2_q4
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ) :
    ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin 2),
      ‖OMA.S_arxiv_1804_03605.paraboloidExtension f z‖ₑ ^ (4 : ℝ) ≤
    ENNReal.ofReal ((Real.sqrt 2 * Real.pi) ^ (4 : ℝ)) *
      (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ‖f ξ‖ₑ ^ 2) ^ ((4 : ℝ) / 2) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hM_nonneg : 0 ≤ M := apply_nonneg _ f
  have hf_bdd : ∀ ξ : E2, ‖f ξ‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ f
  let G : ℝ → E2 → ℂ := fun t ζ =>
    Complex.exp (Complex.I * ((t * ‖ζ‖ ^ 2 / 2 : ℝ) : ℂ)) *
      ∫ w : E2, Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) *
        (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w))
  have hG_meas : StronglyMeasurable (Function.uncurry G) := by
    have h1 : Continuous (fun p : ℝ × E2 =>
        Complex.exp (Complex.I * ((p.1 * ‖p.2‖ ^ 2 / 2 : ℝ) : ℂ))) := by fun_prop
    have h2 : Continuous (fun q : (ℝ × E2) × E2 =>
        Complex.exp (Complex.I * ((2 * q.1.1 * ‖q.2‖ ^ 2 : ℝ) : ℂ)) *
          (f ((1 / 2 : ℝ) • q.1.2 + q.2) * f ((1 / 2 : ℝ) • q.1.2 - q.2))) := by fun_prop
    exact h1.stronglyMeasurable.mul h2.stronglyMeasurable.integral_prod_right'
  have hG_bound : ∀ t ζ, ‖G t ζ‖ ≤ M * ∫ η : E2, ‖f η‖ := by
    intro t ζ
    dsimp only [G]
    rw [norm_mul, norm_exp_I_ofReal, one_mul]
    calc
      ‖∫ w : E2, Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) *
          (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w))‖
          ≤ ∫ w : E2, ‖Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) *
              (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w))‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ w : E2, M * ‖f ((1 / 2 : ℝ) • ζ - w)‖ := by
            have hdom : Integrable (fun w : E2 => M * ‖f ((1 / 2 : ℝ) • ζ - w)‖) volume :=
              (f.integrable.norm.comp_sub_left ((1 / 2 : ℝ) • ζ)).const_mul M
            have hleft : Integrable (fun w : E2 =>
                ‖Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) *
                  (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w))‖) volume := by
              refine hdom.mono' ?_ ?_
              · exact (by fun_prop : Continuous (fun w : E2 =>
                  ‖Complex.exp (Complex.I * ((2 * t * ‖w‖ ^ 2 : ℝ) : ℂ)) *
                    (f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w))‖)).aestronglyMeasurable
              · filter_upwards with w
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_exp_I_ofReal,
                  one_mul, norm_mul]
                exact mul_le_mul_of_nonneg_right (hf_bdd _) (norm_nonneg _)
            refine integral_mono hleft hdom fun w => ?_
            rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right (hf_bdd _) (norm_nonneg _)
      _ = M * ∫ η : E2, ‖f η‖ := by
            rw [integral_const_mul]
            congr 1
            exact integral_sub_left_eq_self (fun η => ‖f η‖) volume ((1 / 2 : ℝ) • ζ)
  have hG_int : ∀ t : ℝ, Integrable (G t) volume := by
    intro t
    refine ⟨(hG_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∫⁻ ζ : E2, ‖G t ζ‖ₑ ≤
        ∫⁻ ζ : E2, ∫⁻ w : E2, ‖f ((1 / 2 : ℝ) • ζ + w)‖ₑ * ‖f ((1 / 2 : ℝ) • ζ - w)‖ₑ := by
      refine lintegral_mono fun ζ => ?_
      dsimp only [G]
      rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
      rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul, enorm_mul]
    refine hle.trans_lt ?_
    have hmeas_prod : Measurable (fun p : E2 × E2 =>
        ‖f ((1 / 2 : ℝ) • p.1 + p.2)‖ₑ * ‖f ((1 / 2 : ℝ) • p.1 - p.2)‖ₑ) := by fun_prop
    rw [← lintegral_prod _ hmeas_prod.aemeasurable, ← Measure.volume_eq_prod]
    have hmp : MeasurePreserving (halfAddSubEquiv E2) volume volume :=
      measurePreserving_halfAddSubEquiv
    change ∫⁻ a : E2 × E2, ‖f (halfAddSubEquiv E2 a).1‖ₑ * ‖f (halfAddSubEquiv E2 a).2‖ₑ < ⊤
    rw [hmp.lintegral_comp_emb (halfAddSubEquiv E2).measurableEmbedding
      (fun q : E2 × E2 => ‖f q.1‖ₑ * ‖f q.2‖ₑ)]
    rw [Measure.volume_eq_prod,
      lintegral_prod_mul (f := fun a : E2 => ‖f a‖ₑ) (g := fun b : E2 => ‖f b‖ₑ)
        (by fun_prop) (by fun_prop)]
    exact ENNReal.mul_lt_top f.integrable.2 f.integrable.2
  have hG_mem2 : ∀ t : ℝ, MemLp (G t) 2 volume := fun t =>
    memLp_two_of_integrable_of_bound (hG_int t) (hG_bound t)
  have hstep1 : ∀ t : ℝ,
      ∫⁻ x : E2, ‖OMA.S_arxiv_1804_03605.paraboloidExtension f (t, x)‖ₑ ^ 4 =
        ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ ζ : E2, ‖G t ζ‖ₑ ^ 2 := by
    intro t
    have hrew : ∀ x : E2,
        ‖OMA.S_arxiv_1804_03605.paraboloidExtension f (t, x)‖ₑ ^ 4 =
          ‖∫ ζ : E2, Complex.exp (Complex.I * ((inner ℝ x ζ : ℝ) : ℂ)) * G t ζ‖ₑ ^ 2 := by
      intro x
      rw [← sq_paraboloidExtension_d2 f t x, enorm_pow, ← pow_mul]
    simp_rw [hrew]
    have hpl := lintegral_enorm_sq_exp_inner (hG_int t) (hG_mem2 t)
    have hfinrank : Module.finrank ℝ E2 = 2 := by simp [E2]
    simpa only [hfinrank] using hpl
  have hstep2 : ∀ ζ : E2,
      ∫⁻ t : ℝ, ‖G t ζ‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.pi ^ 2) *
          ∫⁻ w : E2, ‖f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w)‖ₑ ^ 2 := by
    intro ζ
    let φ : ℝ × ℝ → ℂ := fun w => f ((1 / 2 : ℝ) • ζ + toE2 w) * f ((1 / 2 : ℝ) • ζ - toE2 w)
    have hφ_cont : Continuous φ :=
      (f.continuous.comp (continuous_const.add continuous_toE2)).mul
        (f.continuous.comp (continuous_const.sub continuous_toE2))
    have hφ_int : Integrable φ volume := by
      have hdom : Integrable (fun w : E2 => f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w)) volume := by
        have hshift : Integrable (fun w : E2 => M * ‖f ((1 / 2 : ℝ) • ζ - w)‖) volume :=
          (f.integrable.norm.comp_sub_left ((1 / 2 : ℝ) • ζ)).const_mul M
        refine hshift.mono' (by fun_prop) ?_
        filter_upwards with w
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hf_bdd _) (norm_nonneg _)
      exact (volume_preserving_toE2.integrable_comp_emb toE2.measurableEmbedding).mpr hdom
    have hφ_bdd : ∀ w : ℝ × ℝ, ‖φ w‖ ≤ M ^ 2 := by
      intro w
      dsimp only [φ]
      rw [norm_mul, sq]
      exact mul_le_mul (hf_bdd _) (hf_bdd _) (norm_nonneg _) hM_nonneg
    have hG_eq : ∀ t : ℝ,
        ‖G t ζ‖ₑ = ‖∫ w : ℝ × ℝ,
          Complex.exp (Complex.I * ((2 * t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) * φ w‖ₑ := by
      intro t
      dsimp only [G]
      rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul]
      rw [← volume_preserving_toE2.integral_comp toE2.measurableEmbedding]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only [φ]
      rw [norm_sq_toE2]
    simp_rw [hG_eq]
    have hrad := lintegral_enorm_sq_radial_osc_le (α := 2) (by norm_num) hφ_cont hφ_int
      (sq_nonneg M) hφ_bdd
    refine hrad.trans_eq ?_
    have hpi : 2 * Real.pi ^ 2 / 2 = Real.pi ^ 2 := by ring
    rw [hpi]
    congr 1
    exact volume_preserving_toE2.lintegral_comp_emb toE2.measurableEmbedding
      (fun w : E2 => ‖f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w)‖ₑ ^ 2)
  have hrpow4 : ∀ z : ℝ × E2,
      ‖OMA.S_arxiv_1804_03605.paraboloidExtension f z‖ₑ ^ (4 : ℝ) =
        ‖OMA.S_arxiv_1804_03605.paraboloidExtension f z‖ₑ ^ 4 := fun z => by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  simp_rw [hrpow4]
  rw [Measure.volume_eq_prod,
    lintegral_prod _ ((continuous_paraboloidExtension f).enorm.measurable.pow_const 4).aemeasurable]
  rw [lintegral_congr hstep1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap ((hG_meas.enorm.pow_const 2).aemeasurable)]
  calc
    ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ ζ : E2, ∫⁻ t : ℝ, ‖G t ζ‖ₑ ^ 2
        ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2) *
            ∫⁻ ζ : E2, ENNReal.ofReal (Real.pi ^ 2) *
              ∫⁻ w : E2, ‖f ((1 / 2 : ℝ) • ζ + w) * f ((1 / 2 : ℝ) • ζ - w)‖ₑ ^ 2 := by
          gcongr
          exact hstep2 _
    _ = ENNReal.ofReal ((Real.sqrt 2 * Real.pi) ^ (4 : ℝ)) *
          ∫⁻ ζ : E2, ∫⁻ w : E2, ‖f ((1 / 2 : ℝ) • ζ + w)‖ₑ ^ 2 * ‖f ((1 / 2 : ℝ) • ζ - w)‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
          have hC4 : ENNReal.ofReal ((2 * Real.pi) ^ 2) * ENNReal.ofReal (Real.pi ^ 2) =
              ENNReal.ofReal ((Real.sqrt 2 * Real.pi) ^ (4 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, mul_pow,
              show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
            ring
          rw [hC4]
          congr 1
          refine lintegral_congr fun ζ => lintegral_congr fun w => ?_
          rw [enorm_mul, mul_pow]
    _ = ENNReal.ofReal ((Real.sqrt 2 * Real.pi) ^ (4 : ℝ)) *
          (∫⁻ ξ : E2, ‖f ξ‖ₑ ^ 2) ^ ((4 : ℝ) / 2) := by
          congr 1
          have hmeas_p : Measurable (fun p : E2 × E2 =>
              ‖f ((1 / 2 : ℝ) • p.1 + p.2)‖ₑ ^ 2 * ‖f ((1 / 2 : ℝ) • p.1 - p.2)‖ₑ ^ 2) := by
            fun_prop
          rw [← lintegral_prod _ hmeas_p.aemeasurable, ← Measure.volume_eq_prod]
          have hmp : MeasurePreserving (halfAddSubEquiv E2) volume volume :=
            measurePreserving_halfAddSubEquiv
          change ∫⁻ a : E2 × E2, ‖f (halfAddSubEquiv E2 a).1‖ₑ ^ 2 * ‖f (halfAddSubEquiv E2 a).2‖ₑ ^ 2 = _
          rw [hmp.lintegral_comp_emb (halfAddSubEquiv E2).measurableEmbedding
            (fun q : E2 × E2 => ‖f q.1‖ₑ ^ 2 * ‖f q.2‖ₑ ^ 2)]
          rw [Measure.volume_eq_prod,
            lintegral_prod_mul (f := fun a : E2 => ‖f a‖ₑ ^ 2) (g := fun b : E2 => ‖f b‖ₑ ^ 2)
              (by fun_prop) (by fun_prop)]
          rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]

private lemma exists_extension_d2_q4 [Fact (1 ≤ (4 : ℝ≥0∞))] :
    ∃ E : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℂ]
        Lp ℂ 4 (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))),
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ,
        (fun z => E (f.toLp 2 volume) z) =ᵐ[volume]
          OMA.S_arxiv_1804_03605.paraboloidExtension f := by
  refine exists_extension_of_lintegral_bound (q := 4) (by norm_num) (by norm_num)
    (C := Real.sqrt 2 * Real.pi) (by positivity) ?_
  intro f
  simpa only [ENNReal.toReal_ofNat] using lintegral_bound_d2_q4 f

end CaseD2Q4

section CaseD1Q6

private noncomputable def toE1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma volume_preserving_toE1 : MeasurePreserving toE1 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma continuous_toE1 : Continuous toE1 := by
  have h : (toE1 : ℝ → EuclideanSpace ℝ (Fin 1)) = fun x => WithLp.toLp 2 (fun _ => x) := by
    ext x i; rfl
  rw [h]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)

private lemma norm_sq_toE1 (x : ℝ) : ‖toE1 x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  change ‖x‖ ^ 2 = x ^ 2
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toE1 (x ξ : ℝ) : inner ℝ (toE1 x) (toE1 ξ) = x * ξ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  change ξ * x = x * ξ
  ring

private noncomputable def orth3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  let a : ℝ := (Real.sqrt 3)⁻¹
  let b : ℝ := (Real.sqrt 6)⁻¹
  let c : ℝ := (Real.sqrt 2)⁻¹
  have ha : a ^ 2 = 1 / 3 := by
    dsimp only [a]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  have hb : b ^ 2 = 1 / 6 := by
    dsimp only [b]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  have hc : c ^ 2 = 1 / 2 := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  let fwd : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    WithLp.toLp 2 fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => a * x 0 + 2 * b * x 1
      | ⟨1, _⟩ => a * x 0 - b * x 1 + c * x 2
      | ⟨2, _⟩ => a * x 0 - b * x 1 - c * x 2
  let bwd : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
    WithLp.toLp 2 fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => a * (y 0 + y 1 + y 2)
      | ⟨1, _⟩ => b * (2 * y 0 - y 1 - y 2)
      | ⟨2, _⟩ => c * (y 1 - y 2)
  refine
    { toFun := fwd
      invFun := bwd
      map_add' := fun x y => by
        ext i; fin_cases i <;> dsimp only [fwd, PiLp.add_apply, PiLp.toLp_apply] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;>
          dsimp only [fwd, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, RingHom.id_apply] <;> ring
      left_inv := fun x => by
        ext i
        fin_cases i
        · change a * ((a * x 0 + 2 * b * x 1) + (a * x 0 - b * x 1 + c * x 2) +
            (a * x 0 - b * x 1 - c * x 2)) = x 0
          linear_combination 3 * x 0 * ha
        · change b * (2 * (a * x 0 + 2 * b * x 1) - (a * x 0 - b * x 1 + c * x 2) -
            (a * x 0 - b * x 1 - c * x 2)) = x 1
          linear_combination 6 * x 1 * hb
        · change c * ((a * x 0 - b * x 1 + c * x 2) - (a * x 0 - b * x 1 - c * x 2)) = x 2
          linear_combination 2 * x 2 * hc
      right_inv := fun y => by
        ext i
        fin_cases i
        · change a * (a * (y 0 + y 1 + y 2)) + 2 * b * (b * (2 * y 0 - y 1 - y 2)) = y 0
          linear_combination (y 0 + y 1 + y 2) * ha + 2 * (2 * y 0 - y 1 - y 2) * hb
        · change a * (a * (y 0 + y 1 + y 2)) - b * (b * (2 * y 0 - y 1 - y 2)) +
            c * (c * (y 1 - y 2)) = y 1
          linear_combination (y 0 + y 1 + y 2) * ha - (2 * y 0 - y 1 - y 2) * hb + (y 1 - y 2) * hc
        · change a * (a * (y 0 + y 1 + y 2)) - b * (b * (2 * y 0 - y 1 - y 2)) -
            c * (c * (y 1 - y 2)) = y 2
          linear_combination (y 0 + y 1 + y 2) * ha - (2 * y 0 - y 1 - y 2) * hb - (y 1 - y 2) * hc
      norm_map' := fun x => by
        change ‖fwd x‖ = ‖x‖
        have hsq : ‖fwd x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_three, Fin.sum_univ_three]
          dsimp only [fwd, PiLp.toLp_apply]
          simp only [Real.norm_eq_abs, sq_abs]
          linear_combination 3 * (x 0) ^ 2 * ha + 6 * (x 1) ^ 2 * hb + 2 * (x 2) ^ 2 * hc
        nlinarith [norm_nonneg x, norm_nonneg (fwd x)] }

private noncomputable def prod3ToE3 : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private lemma volume_preserving_prod3ToE3 : MeasurePreserving prod3ToE3 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm))

private noncomputable def orthProd3 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (prod3ToE3.trans orth3.toMeasurableEquiv).trans prod3ToE3.symm

private lemma measurePreserving_orthProd3 : MeasurePreserving orthProd3 volume volume :=
  volume_preserving_prod3ToE3.symm.comp (orth3.measurePreserving.comp volume_preserving_prod3ToE3)

private lemma orthProd3_apply (u w₁ w₂ : ℝ) :
    orthProd3 (u, (w₁, w₂)) =
      ((Real.sqrt 3)⁻¹ * u + 2 * (Real.sqrt 6)⁻¹ * w₁,
        ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w₁ + (Real.sqrt 2)⁻¹ * w₂,
         (Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w₁ - (Real.sqrt 2)⁻¹ * w₂)) := by
  rfl

private lemma orthProd3_sum (u w₁ w₂ : ℝ) :
    let q := orthProd3 (u, (w₁, w₂))
    q.1 + q.2.1 + q.2.2 = Real.sqrt 3 * u := by
  dsimp only
  rw [orthProd3_apply]
  have h3 : (Real.sqrt 3)⁻¹ * 3 = Real.sqrt 3 := by
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num)]
  linarith [congrArg (· * u) h3]

private lemma orthProd3_sum_sq (u w₁ w₂ : ℝ) :
    let q := orthProd3 (u, (w₁, w₂))
    q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = u ^ 2 + w₁ ^ 2 + w₂ ^ 2 := by
  dsimp only
  rw [orthProd3_apply]
  have ha : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  have hb : ((Real.sqrt 6)⁻¹) ^ 2 = 1 / 6 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  have hc : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  linear_combination 3 * u ^ 2 * ha + 6 * w₁ ^ 2 * hb + 2 * w₂ ^ 2 * hc

private lemma lintegral_affine_pair_d1
    (u : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w : ℝ × ℝ,
        g ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 + (Real.sqrt 2)⁻¹ * w.2) *
        g ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 - (Real.sqrt 2)⁻¹ * w.2) =
      ENNReal.ofReal (Real.sqrt 3) * (∫⁻ y : ℝ, g y) * (∫⁻ y : ℝ, g y) := by
  let a : ℝ := (Real.sqrt 3)⁻¹
  let b : ℝ := (Real.sqrt 6)⁻¹
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have hmeas_prod : Measurable (fun w : ℝ × ℝ =>
      g (a * u - b * w.1 + c * w.2) * g (a * u - b * w.1 - c * w.2)) := by fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_prod.aemeasurable]
  have hstep_w2 : ∀ w₁ : ℝ,
      ∫⁻ w₂ : ℝ, g (a * u - b * w₁ + c * w₂) * g (a * u - b * w₁ - c * w₂) =
        ENNReal.ofReal c⁻¹ * ∫⁻ y : ℝ, g y * g (2 * (a * u - b * w₁) - y) := by
    intro w₁
    have hscale := lintegral_comp_smul_of_pos hc
      (fun y : ℝ => g (a * u - b * w₁ + y) * g (a * u - b * w₁ - y))
    simp only [smul_eq_mul, Module.finrank_self, pow_one] at hscale
    rw [hscale]
    congr 1
    have hshift := lintegral_add_left_eq_self
      (fun y : ℝ => g y * g (2 * (a * u - b * w₁) - y)) (a * u - b * w₁) (μ := (volume : Measure ℝ))
    rw [← hshift]
    refine lintegral_congr fun y => ?_
    congr 2; ring
  simp_rw [hstep_w2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas_swap : Measurable (fun p : ℝ × ℝ => g p.2 * g (2 * (a * u - b * p.1) - p.2)) := by
    fun_prop
  rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  have hstep_w1 : ∀ y : ℝ,
      ∫⁻ w₁ : ℝ, g y * g (2 * (a * u - b * w₁) - y) =
        g y * (ENNReal.ofReal (2 * b)⁻¹ * ∫⁻ s : ℝ, g s) := by
    intro y
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    have hrew : (fun w₁ : ℝ => g (2 * (a * u - b * w₁) - y)) =
        fun w₁ : ℝ => g ((2 * a * u - y) - (2 * b) * w₁) := by
      ext w₁; congr 1; ring
    rw [hrew]
    have hscale := lintegral_comp_smul_of_pos (show (0 : ℝ) < 2 * b by positivity)
      (fun s : ℝ => g ((2 * a * u - y) - s))
    simp only [smul_eq_mul, Module.finrank_self, pow_one] at hscale
    rw [hscale]
    congr 1
    exact lintegral_sub_left_eq_self g (2 * a * u - y) (μ := (volume : Measure ℝ))
  simp_rw [hstep_w1]
  rw [lintegral_mul_const _ hg]
  have hconst : ENNReal.ofReal c⁻¹ * ENNReal.ofReal (2 * b)⁻¹ = ENNReal.ofReal (Real.sqrt 3) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [b, c]
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    rw [h6]
    field_simp [h2ne, h3ne]
    nlinarith
  rw [← hconst]
  ring

private noncomputable def tripleSlice (f₁ : ℝ → ℂ) (u : ℝ) (w : ℝ × ℝ) : ℂ :=
  f₁ ((Real.sqrt 3)⁻¹ * u + 2 * (Real.sqrt 6)⁻¹ * w.1) *
    (f₁ ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 + (Real.sqrt 2)⁻¹ * w.2) *
     f₁ ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 - (Real.sqrt 2)⁻¹ * w.2))

private lemma tripleSlice_eq_orthProd3 (f₁ : ℝ → ℂ) (u : ℝ) (w : ℝ × ℝ) :
    tripleSlice f₁ u w =
      f₁ (orthProd3 (u, w)).1 * (f₁ (orthProd3 (u, w)).2.1 * f₁ (orthProd3 (u, w)).2.2) := by
  cases w with
  | mk w₁ w₂ =>
    simp only [tripleSlice, orthProd3_apply]

private lemma cube_paraboloidExtension_d1
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) (t x : ℝ) :
    let f₁ : ℝ → ℂ := fun ξ => f (toE1 ξ)
    (OMA.S_arxiv_1804_03605.paraboloidExtension f (t, toE1 x)) ^ 3 =
      ∫ u : ℝ, Complex.exp (Complex.I * ((Real.sqrt 3 * x * u : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((t * u ^ 2 : ℝ) : ℂ)) *
          ∫ w : ℝ × ℝ, Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) *
            tripleSlice f₁ u w) := by
  intro f₁
  have hE1 : OMA.S_arxiv_1804_03605.paraboloidExtension f (t, toE1 x) =
      ∫ ξ : ℝ, Complex.exp (Complex.I * ((t * ξ ^ 2 + x * ξ : ℝ) : ℂ)) * f₁ ξ := by
    unfold OMA.S_arxiv_1804_03605.paraboloidExtension
    rw [← volume_preserving_toE1.integral_comp toE1.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [f₁]
    rw [norm_sq_toE1, inner_toE1]
  rw [hE1, pow_succ, sq, mul_assoc]
  rw [← integral_prod_mul, ← integral_prod_mul, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
  rw [← measurePreserving_orthProd3.integral_comp orthProd3.measurableEmbedding]
  have hf₁_int : Integrable f₁ volume :=
    (volume_preserving_toE1.integrable_comp_emb toE1.measurableEmbedding).mpr f.integrable
  have hf₁_cont : Continuous f₁ := f.continuous.comp continuous_toE1
  have h1_int : Integrable (fun ξ : ℝ =>
      Complex.exp (Complex.I * ((t * ξ ^ 2 + x * ξ : ℝ) : ℂ)) * f₁ ξ) volume := by
    refine hf₁_int.norm.mono' ((by fun_prop : Continuous (fun ξ : ℝ =>
        Complex.exp (Complex.I * ((t * ξ ^ 2 + x * ξ : ℝ) : ℂ)))).aestronglyMeasurable.mul
        hf₁_cont.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [norm_mul, norm_exp_I_ofReal, one_mul]
  have hbase_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (Complex.exp (Complex.I * ((t * q.1 ^ 2 + x * q.1 : ℝ) : ℂ)) * f₁ q.1) *
      ((Complex.exp (Complex.I * ((t * q.2.1 ^ 2 + x * q.2.1 : ℝ) : ℂ)) * f₁ q.2.1) *
       (Complex.exp (Complex.I * ((t * q.2.2 ^ 2 + x * q.2.2 : ℝ) : ℂ)) * f₁ q.2.2))) volume :=
    h1_int.mul_prod (h1_int.mul_prod h1_int)
  have hcomp_int : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      (Complex.exp (Complex.I * ((t * (orthProd3 p).1 ^ 2 + x * (orthProd3 p).1 : ℝ) : ℂ)) *
        f₁ (orthProd3 p).1) *
      ((Complex.exp (Complex.I * ((t * (orthProd3 p).2.1 ^ 2 + x * (orthProd3 p).2.1 : ℝ) : ℂ)) *
        f₁ (orthProd3 p).2.1) *
       (Complex.exp (Complex.I * ((t * (orthProd3 p).2.2 ^ 2 + x * (orthProd3 p).2.2 : ℝ) : ℂ)) *
        f₁ (orthProd3 p).2.2))) volume :=
    (measurePreserving_orthProd3.integrable_comp_emb orthProd3.measurableEmbedding).mpr hbase_int
  rw [Measure.volume_eq_prod, integral_prod _ hcomp_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have hsum := orthProd3_sum u w.1 w.2
  have hsq := orthProd3_sum_sq u w.1 w.2
  dsimp only at hsum hsq
  set q := orthProd3 (u, w)
  have hexp :
      Complex.exp (Complex.I * ((t * q.1 ^ 2 + x * q.1 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((t * q.2.1 ^ 2 + x * q.2.1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * q.2.2 ^ 2 + x * q.2.2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((Real.sqrt 3 * x * u : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((t * u ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hreal :
        (t * q.1 ^ 2 + x * q.1) + ((t * q.2.1 ^ 2 + x * q.2.1) + (t * q.2.2 ^ 2 + x * q.2.2)) =
        Real.sqrt 3 * x * u + (t * u ^ 2 + t * (w.1 ^ 2 + w.2 ^ 2)) := by
      linarith [congrArg (t * ·) hsq, congrArg (x * ·) hsum]
    have hC :
        ((t * q.1 ^ 2 + x * q.1 : ℝ) : ℂ) +
        (((t * q.2.1 ^ 2 + x * q.2.1 : ℝ) : ℂ) + ((t * q.2.2 ^ 2 + x * q.2.2 : ℝ) : ℂ)) =
        ((Real.sqrt 3 * x * u : ℝ) : ℂ) +
        (((t * u ^ 2 : ℝ) : ℂ) + ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) := by
      exact_mod_cast hreal
    linear_combination Complex.I * hC
  rw [tripleSlice_eq_orthProd3]
  change (Complex.exp (Complex.I * ((t * q.1 ^ 2 + x * q.1 : ℝ) : ℂ)) * f₁ q.1) *
      ((Complex.exp (Complex.I * ((t * q.2.1 ^ 2 + x * q.2.1 : ℝ) : ℂ)) * f₁ q.2.1) *
       (Complex.exp (Complex.I * ((t * q.2.2 ^ 2 + x * q.2.2 : ℝ) : ℂ)) * f₁ q.2.2)) =
    Complex.exp (Complex.I * ((Real.sqrt 3 * x * u : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((t * u ^ 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) *
          (f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2))))
  calc
    (Complex.exp (Complex.I * ((t * q.1 ^ 2 + x * q.1 : ℝ) : ℂ)) * f₁ q.1) *
      ((Complex.exp (Complex.I * ((t * q.2.1 ^ 2 + x * q.2.1 : ℝ) : ℂ)) * f₁ q.2.1) *
       (Complex.exp (Complex.I * ((t * q.2.2 ^ 2 + x * q.2.2 : ℝ) : ℂ)) * f₁ q.2.2))
        = (Complex.exp (Complex.I * ((t * q.1 ^ 2 + x * q.1 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((t * q.2.1 ^ 2 + x * q.2.1 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((t * q.2.2 ^ 2 + x * q.2.2 : ℝ) : ℂ)))) *
          (f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2)) := by ring
    _ = (Complex.exp (Complex.I * ((Real.sqrt 3 * x * u : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((t * u ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)))) *
          (f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2)) := by rw [hexp]
    _ = Complex.exp (Complex.I * ((Real.sqrt 3 * x * u : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((t * u ^ 2 : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) *
              (f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2)))) := by ring

private lemma lintegral_bound_d1_q6
    (f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ) :
    ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin 1),
      ‖OMA.S_arxiv_1804_03605.paraboloidExtension f z‖ₑ ^ (6 : ℝ) ≤
    ENNReal.ofReal (((4 * Real.pi ^ 3 / Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ (6 : ℝ)) *
      (∫⁻ ξ : EuclideanSpace ℝ (Fin 1), ‖f ξ‖ₑ ^ 2) ^ ((6 : ℝ) / 2) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hM_nonneg : 0 ≤ M := apply_nonneg _ f
  have hf_bdd : ∀ ξ : E1, ‖f ξ‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ f
  let f₁ : ℝ → ℂ := fun ξ => f (toE1 ξ)
  have hf₁_cont : Continuous f₁ := f.continuous.comp continuous_toE1
  have hf₁_int : Integrable f₁ volume :=
    (volume_preserving_toE1.integrable_comp_emb toE1.measurableEmbedding).mpr f.integrable
  have hf₁_bdd : ∀ ξ : ℝ, ‖f₁ ξ‖ ≤ M := fun ξ => hf_bdd (toE1 ξ)
  have hF_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => tripleSlice f₁ p.1 p.2) := by
    unfold tripleSlice
    exact (hf₁_cont.comp (by fun_prop)).mul
      ((hf₁_cont.comp (by fun_prop)).mul (hf₁_cont.comp (by fun_prop)))
  have hF_int_w : ∀ u : ℝ, Integrable (tripleSlice f₁ u) volume := by
    intro u
    refine ⟨(hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∫⁻ w : ℝ × ℝ, ‖tripleSlice f₁ u w‖ₑ ≤
        ENNReal.ofReal M *
          ∫⁻ w : ℝ × ℝ,
            ‖f₁ ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 + (Real.sqrt 2)⁻¹ * w.2)‖ₑ *
            ‖f₁ ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 - (Real.sqrt 2)⁻¹ * w.2)‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ⟨w₁, w₂⟩ => ?_
      simp only [tripleSlice, enorm_mul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hf₁_bdd _)
    refine hle.trans_lt ?_
    rw [lintegral_affine_pair_d1 u hf₁_cont.enorm.measurable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₁_int.2) hf₁_int.2)
  let G : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (Complex.I * ((t * u ^ 2 : ℝ) : ℂ)) *
      ∫ w : ℝ × ℝ, Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) *
        tripleSlice f₁ u w
  have hG_meas : StronglyMeasurable (Function.uncurry G) := by
    have h1 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * ((p.1 * p.2 ^ 2 : ℝ) : ℂ))) := by fun_prop
    have h2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        Complex.exp (Complex.I * ((q.1.1 * (q.2.1 ^ 2 + q.2.2 ^ 2) : ℝ) : ℂ)) *
          tripleSlice f₁ q.1.2 q.2) :=
      (by fun_prop : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        Complex.exp (Complex.I * ((q.1.1 * (q.2.1 ^ 2 + q.2.2 ^ 2) : ℝ) : ℂ)))).mul
        (hF_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact h1.stronglyMeasurable.mul h2.stronglyMeasurable.integral_prod_right'
  have hG_bound : ∀ t u : ℝ,
      ‖G t u‖ ≤ M * Real.sqrt 3 * (∫ y : ℝ, ‖f₁ y‖) ^ 2 := by
    intro t u
    have h1 : ‖G t u‖ₑ ≤ ENNReal.ofReal (M * Real.sqrt 3 * (∫ y : ℝ, ‖f₁ y‖) ^ 2) := by
      dsimp only [G]
      rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul]
      calc
        ‖∫ w : ℝ × ℝ, Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) *
            tripleSlice f₁ u w‖ₑ
            ≤ ∫⁻ w : ℝ × ℝ, ‖Complex.exp (Complex.I * ((t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) *
                tripleSlice f₁ u w‖ₑ :=
              enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ w : ℝ × ℝ, ‖tripleSlice f₁ u w‖ₑ := by
              refine lintegral_congr fun w => ?_
              rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal M *
              ∫⁻ w : ℝ × ℝ,
                ‖f₁ ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 + (Real.sqrt 2)⁻¹ * w.2)‖ₑ *
                ‖f₁ ((Real.sqrt 3)⁻¹ * u - (Real.sqrt 6)⁻¹ * w.1 - (Real.sqrt 2)⁻¹ * w.2)‖ₑ := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_mono fun ⟨w₁, w₂⟩ => ?_
              simp only [tripleSlice, enorm_mul]
              gcongr
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hf₁_bdd _)
        _ = ENNReal.ofReal M * (ENNReal.ofReal (Real.sqrt 3) * (∫⁻ y : ℝ, ‖f₁ y‖ₑ) * (∫⁻ y : ℝ, ‖f₁ y‖ₑ)) := by
              rw [lintegral_affine_pair_d1 u hf₁_cont.enorm.measurable]
        _ = ENNReal.ofReal (M * Real.sqrt 3 * (∫ y : ℝ, ‖f₁ y‖) ^ 2) := by
              have hint_eq : ∫⁻ y : ℝ, ‖f₁ y‖ₑ = ENNReal.ofReal (∫ y : ℝ, ‖f₁ y‖) := by
                rw [ofReal_integral_eq_lintegral_ofReal hf₁_int.norm
                  (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
                refine lintegral_congr fun y => (ofReal_norm _).symm
              rw [hint_eq, sq, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_mul hM_nonneg,
                ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _)]
              ring
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hG_int : ∀ t : ℝ, Integrable (G t) volume := by
    intro t
    refine ⟨(hG_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hle : ∫⁻ u : ℝ, ‖G t u‖ₑ ≤ ∫⁻ u : ℝ, ∫⁻ w : ℝ × ℝ, ‖tripleSlice f₁ u w‖ₑ := by
      refine lintegral_mono fun u => ?_
      dsimp only [G]
      rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
      rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul]
    refine hle.trans_lt ?_
    rw [← lintegral_prod _ hF_cont.enorm.measurable.aemeasurable, ← Measure.volume_eq_prod]
    have heq_orth : (fun p : ℝ × (ℝ × ℝ) => ‖tripleSlice f₁ p.1 p.2‖ₑ) =
        fun p => ‖f₁ (orthProd3 p).1 * (f₁ (orthProd3 p).2.1 * f₁ (orthProd3 p).2.2)‖ₑ := by
      ext ⟨u, w⟩; rw [tripleSlice_eq_orthProd3]
    rw [heq_orth]
    rw [measurePreserving_orthProd3.lintegral_comp_emb orthProd3.measurableEmbedding
      (fun q : ℝ × (ℝ × ℝ) => ‖f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2)‖ₑ)]
    have hsplit : (fun q : ℝ × (ℝ × ℝ) => ‖f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2)‖ₑ) =
        fun q => ‖f₁ q.1‖ₑ * (‖f₁ q.2.1‖ₑ * ‖f₁ q.2.2‖ₑ) := by
      ext q; simp only [enorm_mul]
    rw [hsplit, Measure.volume_eq_prod,
      lintegral_prod_mul (f := fun a : ℝ => ‖f₁ a‖ₑ)
        (g := fun w : ℝ × ℝ => ‖f₁ w.1‖ₑ * ‖f₁ w.2‖ₑ) (by fun_prop) (by fun_prop),
      Measure.volume_eq_prod,
      lintegral_prod_mul (f := fun a : ℝ => ‖f₁ a‖ₑ)
        (g := fun b : ℝ => ‖f₁ b‖ₑ) (by fun_prop) (by fun_prop)]
    exact ENNReal.mul_lt_top hf₁_int.2 (ENNReal.mul_lt_top hf₁_int.2 hf₁_int.2)
  have hG_mem2 : ∀ t : ℝ, MemLp (G t) 2 volume := fun t =>
    memLp_two_of_integrable_of_bound (hG_int t) (hG_bound t)
  have hstep1 : ∀ t : ℝ,
      ∫⁻ x : E1, ‖OMA.S_arxiv_1804_03605.paraboloidExtension f (t, x)‖ₑ ^ 6 =
        ENNReal.ofReal (2 * Real.pi / Real.sqrt 3) * ∫⁻ u : ℝ, ‖G t u‖ₑ ^ 2 := by
    intro t
    rw [← volume_preserving_toE1.lintegral_comp_emb toE1.measurableEmbedding
      (fun x : E1 => ‖OMA.S_arxiv_1804_03605.paraboloidExtension f (t, x)‖ₑ ^ 6)]
    have hrew : ∀ x : ℝ,
        ‖OMA.S_arxiv_1804_03605.paraboloidExtension f (t, toE1 x)‖ₑ ^ 6 =
          ‖∫ u : ℝ, Complex.exp (Complex.I * ((Real.sqrt 3 * x * u : ℝ) : ℂ)) * G t u‖ₑ ^ 2 := by
      intro x
      rw [← cube_paraboloidExtension_d1 f t x, enorm_pow, ← pow_mul]
    simp_rw [hrew]
    exact lintegral_enorm_sq_exp_mul (α := Real.sqrt 3) (by positivity) (hG_int t) (hG_mem2 t)
  have hstep2 : ∀ u : ℝ,
      ∫⁻ t : ℝ, ‖G t u‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ w : ℝ × ℝ, ‖tripleSlice f₁ u w‖ₑ ^ 2 := by
    intro u
    have hFu_cont : Continuous (tripleSlice f₁ u) :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    have hFu_bdd : ∀ w : ℝ × ℝ, ‖tripleSlice f₁ u w‖ ≤ M ^ 3 := by
      intro w
      dsimp only [tripleSlice]
      rw [norm_mul, norm_mul, show M ^ 3 = M * (M * M) by ring]
      exact mul_le_mul (hf₁_bdd _) (mul_le_mul (hf₁_bdd _) (hf₁_bdd _) (norm_nonneg _) hM_nonneg)
        (by positivity) hM_nonneg
    have hG_eq : ∀ t : ℝ,
        ‖G t u‖ₑ = ‖∫ w : ℝ × ℝ,
          Complex.exp (Complex.I * ((1 * t * (w.1 ^ 2 + w.2 ^ 2) : ℝ) : ℂ)) *
            tripleSlice f₁ u w‖ₑ := by
      intro t
      dsimp only [G]
      rw [enorm_mul, ← ofReal_norm, norm_exp_I_ofReal, ENNReal.ofReal_one, one_mul]
      simp only [one_mul]
    simp_rw [hG_eq]
    have hrad := lintegral_enorm_sq_radial_osc_le (α := 1) (by norm_num) hFu_cont (hF_int_w u)
      (pow_nonneg hM_nonneg 3) hFu_bdd
    simpa only [div_one] using hrad
  have hrpow6 : ∀ z : ℝ × E1,
      ‖OMA.S_arxiv_1804_03605.paraboloidExtension f z‖ₑ ^ (6 : ℝ) =
        ‖OMA.S_arxiv_1804_03605.paraboloidExtension f z‖ₑ ^ 6 := fun z => by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  simp_rw [hrpow6]
  rw [Measure.volume_eq_prod,
    lintegral_prod _ ((continuous_paraboloidExtension f).enorm.measurable.pow_const 6).aemeasurable]
  rw [lintegral_congr hstep1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap ((hG_meas.enorm.pow_const 2).aemeasurable)]
  calc
    ENNReal.ofReal (2 * Real.pi / Real.sqrt 3) * ∫⁻ u : ℝ, ∫⁻ t : ℝ, ‖G t u‖ₑ ^ 2
        ≤ ENNReal.ofReal (2 * Real.pi / Real.sqrt 3) *
            ∫⁻ u : ℝ, ENNReal.ofReal (2 * Real.pi ^ 2) * ∫⁻ w : ℝ × ℝ, ‖tripleSlice f₁ u w‖ₑ ^ 2 := by
          gcongr
          exact hstep2 _
    _ = ENNReal.ofReal (((4 * Real.pi ^ 3 / Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ (6 : ℝ)) *
          ∫⁻ u : ℝ, ∫⁻ w : ℝ × ℝ, ‖tripleSlice f₁ u w‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_mul (by positivity), show (1 : ℝ) / 6 * 6 = 1 by norm_num, Real.rpow_one]
          ring
    _ = ENNReal.ofReal (((4 * Real.pi ^ 3 / Real.sqrt 3) ^ ((1 : ℝ) / 6)) ^ (6 : ℝ)) *
          (∫⁻ ξ : E1, ‖f ξ‖ₑ ^ 2) ^ ((6 : ℝ) / 2) := by
          congr 1
          rw [← lintegral_prod _ (hF_cont.enorm.measurable.pow_const 2).aemeasurable,
            ← Measure.volume_eq_prod]
          have heq_orth : (fun p : ℝ × (ℝ × ℝ) => ‖tripleSlice f₁ p.1 p.2‖ₑ ^ 2) =
              fun p => ‖f₁ (orthProd3 p).1 * (f₁ (orthProd3 p).2.1 * f₁ (orthProd3 p).2.2)‖ₑ ^ 2 := by
            ext ⟨u, w⟩; rw [tripleSlice_eq_orthProd3]
          rw [heq_orth]
          rw [measurePreserving_orthProd3.lintegral_comp_emb orthProd3.measurableEmbedding
            (fun q : ℝ × (ℝ × ℝ) => ‖f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2)‖ₑ ^ 2)]
          have hsplit : (fun q : ℝ × (ℝ × ℝ) => ‖f₁ q.1 * (f₁ q.2.1 * f₁ q.2.2)‖ₑ ^ 2) =
              fun q => (‖f₁ q.1‖ₑ ^ 2) * ((‖f₁ q.2.1‖ₑ ^ 2) * (‖f₁ q.2.2‖ₑ ^ 2)) := by
            ext q; simp only [enorm_mul, mul_pow]
          rw [hsplit, Measure.volume_eq_prod,
            lintegral_prod_mul (f := fun a : ℝ => ‖f₁ a‖ₑ ^ 2)
              (g := fun w : ℝ × ℝ => ‖f₁ w.1‖ₑ ^ 2 * ‖f₁ w.2‖ₑ ^ 2) (by fun_prop) (by fun_prop),
            Measure.volume_eq_prod,
            lintegral_prod_mul (f := fun a : ℝ => ‖f₁ a‖ₑ ^ 2)
              (g := fun b : ℝ => ‖f₁ b‖ₑ ^ 2) (by fun_prop) (by fun_prop)]
          have hf1_eq : ∫⁻ ξ : ℝ, ‖f₁ ξ‖ₑ ^ 2 = ∫⁻ ξ : E1, ‖f ξ‖ₑ ^ 2 :=
            volume_preserving_toE1.lintegral_comp_emb toE1.measurableEmbedding
              (fun ξ : E1 => ‖f ξ‖ₑ ^ 2)
          rw [hf1_eq, show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            pow_succ, sq, mul_comm _ (_ * _)]

private lemma exists_extension_d1_q6 [Fact (1 ≤ (6 : ℝ≥0∞))] :
    ∃ E : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
        Lp ℂ 6 (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 1))),
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ,
        (fun z => E (f.toLp 2 volume) z) =ᵐ[volume]
          OMA.S_arxiv_1804_03605.paraboloidExtension f := by
  refine exists_extension_of_lintegral_bound (q := 6) (by norm_num) (by norm_num)
    (C := (4 * Real.pi ^ 3 / Real.sqrt 3) ^ ((1 : ℝ) / 6)) (by positivity) ?_
  intro f
  simpa only [ENNReal.toReal_ofNat] using lintegral_bound_d1_q6 f

end CaseD1Q6

theorem OMA.solution : OMA.R_arxiv_1804_03605_R1.H1 :=
  ⟨exists_extension_d1_q6, exists_extension_d2_q4⟩
