import OMAStatements.S_mo_405499
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.Weierstrass

section

open Filter MeasureTheory ProbabilityTheory Set Topology OMA.S_mo_405499

private noncomputable abbrev H0 : ℝ := 3 / 4

private abbrev I01 : Set ℝ := Icc 0 1
private abbrev Q01 : Set (ℝ × ℝ) := I01 ×ˢ I01

private lemma restrict_prod (A B : Set ℝ) :
    volume.restrict (A ×ˢ B) = (volume.restrict A).prod (volume.restrict B) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private lemma restrict_Q01 :
    volume.restrict Q01 = (volume.restrict I01).prod (volume.restrict I01) :=
  restrict_prod I01 I01

private lemma phiKernel_H0 (s t : ℝ) :
    phiKernel H0 s t = (3 / 8 : ℝ) * |s - t| ^ (-(1 / 2 : ℝ)) := by
  unfold phiKernel H0; norm_num

private lemma phiKernel_nonneg (s t : ℝ) : 0 ≤ phiKernel H0 s t := by
  rw [phiKernel_H0]; positivity

private lemma phiKernel_symm (s t : ℝ) : phiKernel H0 s t = phiKernel H0 t s := by
  simp only [phiKernel_H0, abs_sub_comm]

private lemma phiKernel_ge (hs : s ∈ I01) (ht : t ∈ I01) (hne : s ≠ t) :
    (3 / 8 : ℝ) ≤ phiKernel H0 s t := by
  rw [phiKernel_H0]
  have h1 : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h2 : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have h3 : (1 : ℝ) ≤ |s - t| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg h1.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos h1 _) |>.mpr (Real.rpow_le_one h1.le h2 (by norm_num))
  linarith

private lemma gamma_quarter_scale {r : ℝ} (hr : 0 < r) :
    let cΓ : ℝ := Real.Gamma (1 / 4)
    0 < cΓ ∧
      (∫ w in Ioi (0 : ℝ), Real.exp (-w * r ^ 2) * w ^ (-(3 / 4 : ℝ))) =
        cΓ * r ^ (-(1 / 2 : ℝ)) := by
  refine ⟨Real.Gamma_pos_of_pos (by norm_num), ?_⟩
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsub := integral_comp_mul_right_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ ((1 / 4 : ℝ) - 1)) 0 hr2
  simp only [zero_mul, smul_eq_mul] at hsub
  have hi : (∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((1 / 4 : ℝ) - 1)) =
      r ^ 2 * ∫ x in Ioi (0 : ℝ), Real.exp (-(x * r ^ 2)) * (x * r ^ 2) ^ ((1 / 4 : ℝ) - 1) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr2.ne', one_mul]
  rw [Real.Gamma_eq_integral (by norm_num), hi, mul_comm _ (r ^ (-(1 / 2 : ℝ))),
    ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) => ?_
  have hpow : (r ^ 2) ^ (-(3 / 4 : ℝ)) = r ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num
  have hrp : r ^ (-(1 / 2 : ℝ)) * r ^ 2 * r ^ (-(3 / 2 : ℝ)) = 1 := by
    have : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_natCast r 2).symm
    rw [this, ← Real.rpow_add hr, ← Real.rpow_add hr]; norm_num
  rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num,
    show -(w * r ^ 2) = -w * r ^ 2 by ring, Real.mul_rpow hw.le hr2.le, hpow]
  calc Real.exp (-w * r ^ 2) * w ^ (-(3 / 4 : ℝ))
      = Real.exp (-w * r ^ 2) * w ^ (-(3 / 4 : ℝ)) *
          (r ^ (-(1 / 2 : ℝ)) * r ^ 2 * r ^ (-(3 / 2 : ℝ))) := by rw [hrp, mul_one]
    _ = _ := by ring

private lemma exp_neg_mul_sq_eq_gaussian {w : ℝ} (hw : 0 < w) (s t : ℝ) :
    Real.exp (-w * (s - t) ^ 2) =
      ∫ x : ℝ, (Real.cos (x * s) * Real.cos (x * t) + Real.sin (x * s) * Real.sin (x * t))
        ∂gaussianReal 0 ⟨2 * w, by positivity⟩ := by
  set v : NNReal := ⟨2 * w, by positivity⟩
  have hc := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := v) (s - t))
  have hci : Integrable (fun x : ℝ => Complex.exp (((s - t : ℝ) : ℂ) * (x : ℂ) * Complex.I))
      (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [show ((s - t : ℝ) : ℂ) * (x : ℂ) * Complex.I =
        (((s - t) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real] at hc
  have hre : (∫ x : ℝ, Complex.exp (((s - t : ℝ) : ℂ) * (x : ℂ) * Complex.I)
      ∂gaussianReal 0 v).re =
      ∫ x : ℝ, (Complex.exp (((s - t : ℝ) : ℂ) * (x : ℂ) * Complex.I)).re
      ∂gaussianReal 0 v := (Complex.reCLM.integral_comp_comm hci).symm
  rw [hre] at hc
  have hv : ((v : ℝ) : ℂ) = 2 * (w : ℂ) := by
    change ((2 * w : ℝ) : ℂ) = _; push_cast; rfl
  have he : ((s - t : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
      ((v : ℝ) : ℂ) * ((s - t : ℝ) : ℂ) ^ 2 / 2 = ((-w * (s - t) ^ 2 : ℝ) : ℂ) := by
    rw [hv]; push_cast; ring
  rw [he, Complex.exp_ofReal_re] at hc
  rw [← hc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show ((s - t : ℝ) : ℂ) * (x : ℂ) * Complex.I =
    ((x * s - x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Real.cos_sub]

private lemma gaussian_quad_eq {g : ℝ → ℝ} (hg : IntegrableOn g I01) {w : ℝ} (hw : 0 < w) :
    ∫ q in Q01, g q.1 * g q.2 * Real.exp (-w * (q.1 - q.2) ^ 2) =
      ∫ x : ℝ, ((∫ s in I01, g s * Real.cos (x * s)) ^ 2 +
        (∫ s in I01, g s * Real.sin (x * s)) ^ 2)
        ∂gaussianReal 0 ⟨2 * w, by positivity⟩ := by
  set v : NNReal := ⟨2 * w, by positivity⟩
  let μQ : Measure (ℝ × ℝ) := (volume.restrict I01).prod (volume.restrict I01)
  have hgg : Integrable (fun q : ℝ × ℝ => g q.1 * g q.2) μQ := hg.mul_prod hg
  have htrig_c : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      Real.cos (p.2 * p.1.1) * Real.cos (p.2 * p.1.2) +
        Real.sin (p.2 * p.1.1) * Real.sin (p.2 * p.1.2)) :=
    ((Real.continuous_cos.comp (continuous_snd.mul (continuous_fst.comp continuous_fst))).mul
      (Real.continuous_cos.comp (continuous_snd.mul (continuous_snd.comp continuous_fst)))).add
    ((Real.continuous_sin.comp (continuous_snd.mul (continuous_fst.comp continuous_fst))).mul
      (Real.continuous_sin.comp (continuous_snd.mul (continuous_snd.comp continuous_fst))))
  have hF : Integrable (fun p : (ℝ × ℝ) × ℝ =>
      g p.1.1 * g p.1.2 *
        (Real.cos (p.2 * p.1.1) * Real.cos (p.2 * p.1.2) +
          Real.sin (p.2 * p.1.1) * Real.sin (p.2 * p.1.2)))
      (μQ.prod (gaussianReal 0 v)) := by
    refine (Integrable.mul_prod hgg.norm (integrable_const (2 : ℝ))).mono'
      (((hg.1.comp_fst.mul hg.1.comp_snd).comp_fst).mul htrig_c.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (Real.cos _ * _ + _)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (norm_nonneg _)
    rw [abs_mul, abs_mul]
    linarith [mul_le_one₀ (Real.abs_cos_le_one (p.2 * p.1.1)) (abs_nonneg _)
        (Real.abs_cos_le_one (p.2 * p.1.2)),
      mul_le_one₀ (Real.abs_sin_le_one (p.2 * p.1.1)) (abs_nonneg _)
        (Real.abs_sin_le_one (p.2 * p.1.2))]
  have hswap := integral_integral_swap (f := fun (q : ℝ × ℝ) (x : ℝ) =>
    g q.1 * g q.2 * (Real.cos (x * q.1) * Real.cos (x * q.2) +
      Real.sin (x * q.1) * Real.sin (x * q.2))) hF
  have hlhs : ∫ q in Q01, g q.1 * g q.2 * Real.exp (-w * (q.1 - q.2) ^ 2) =
      ∫ q, (∫ x, g q.1 * g q.2 *
        (Real.cos (x * q.1) * Real.cos (x * q.2) +
          Real.sin (x * q.1) * Real.sin (x * q.2)) ∂gaussianReal 0 v) ∂μQ := by
    rw [restrict_Q01]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only; rw [integral_const_mul, ← exp_neg_mul_sq_eq_gaussian hw q.1 q.2]
  rw [hlhs, hswap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hc : IntegrableOn (fun s => g s * Real.cos (x * s)) I01 :=
    hg.norm.mono' (hg.1.mul (by fun_prop)) (Eventually.of_forall fun s => by
      rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one (x * s)))
  have hs : IntegrableOn (fun s => g s * Real.sin (x * s)) I01 :=
    hg.norm.mono' (hg.1.mul (by fun_prop)) (Eventually.of_forall fun s => by
      rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one (x * s)))
  have heq : (fun q : ℝ × ℝ => g q.1 * g q.2 *
      (Real.cos (x * q.1) * Real.cos (x * q.2) + Real.sin (x * q.1) * Real.sin (x * q.2))) =
      fun q => (g q.1 * Real.cos (x * q.1)) * (g q.2 * Real.cos (x * q.2)) +
        (g q.1 * Real.sin (x * q.1)) * (g q.2 * Real.sin (x * q.2)) := by ext q; ring
  rw [heq, integral_add (hc.mul_prod hc) (hs.mul_prod hs),
    integral_prod_mul (μ := volume.restrict I01) (ν := volume.restrict I01)
      (fun s => g s * Real.cos (x * s)) (fun s => g s * Real.cos (x * s)),
    integral_prod_mul (μ := volume.restrict I01) (ν := volume.restrict I01)
      (fun s => g s * Real.sin (x * s)) (fun s => g s * Real.sin (x * s)), sq, sq]

private lemma integrableOn_of_inHPhi {g : ℝ → ℝ} (hg : InHPhi H0 1 g) :
    IntegrableOn g I01 := by
  have hdiag' : volume {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp
  have hle : ∫⁻ q in Q01, ‖g q.1‖ₑ * ‖g q.2‖ₑ ≤
      ENNReal.ofReal (8 / 3) * ∫⁻ q in Q01, ‖g q.1 * g q.2 * phiKernel H0 q.1 q.2‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' (measurableSet_Icc.prod measurableSet_Icc) ?_
    filter_upwards [show ∀ᵐ q : ℝ × ℝ,
      q.1 ≠ q.2 from ae_iff.mpr (by simpa using hdiag')] with q hne hq
    have hk := phiKernel_ge hq.1 hq.2 hne
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (phiKernel_nonneg q.1 q.2)]
    nlinarith [mul_nonneg (norm_nonneg (g q.1)) (norm_nonneg (g q.2))]
  have hsq : (∫⁻ s in I01, ‖g s‖ₑ) * (∫⁻ s in I01, ‖g s‖ₑ) < ⊤ := by
    have hpr : ∫⁻ q in Q01, ‖g q.1‖ₑ * ‖g q.2‖ₑ =
        (∫⁻ s in I01, ‖g s‖ₑ) * (∫⁻ s in I01, ‖g s‖ₑ) := by
      rw [restrict_Q01, lintegral_prod_mul hg.1.enorm hg.1.enorm]
    rw [← hpr]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2.2)
  refine ⟨hg.1, ?_⟩
  change ∫⁻ s in I01, ‖g s‖ₑ < ⊤
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  simp [htop] at hsq

private lemma phiInner_self_eq_mixture {g : ℝ → ℝ} (hg : InHPhi H0 1 g) :
    IntegrableOn (fun w : ℝ => w ^ (-(3 / 4 : ℝ)) *
      ∫ q in Q01, g q.1 * g q.2 * Real.exp (-w * (q.1 - q.2) ^ 2)) (Ioi 0) ∧
    phiInner H0 1 g g = ((3 / 8 : ℝ) / Real.Gamma (1 / 4)) *
      ∫ w in Ioi (0 : ℝ), w ^ (-(3 / 4 : ℝ)) *
        ∫ q in Q01, g q.1 * g q.2 * Real.exp (-w * (q.1 - q.2) ^ 2) := by
  have hcΓ : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hdiag : ∀ᵐ q ∂volume.restrict Q01, q.1 ≠ q.2 := ae_restrict_of_ae (ae_iff.mpr (by
    have : {q : ℝ × ℝ | ¬q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} := by ext q; simp
    rw [this, Measure.volume_eq_prod,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]; simp))
  let μQ := volume.restrict Q01
  let μW := volume.restrict (Ioi (0 : ℝ))
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    g p.1.1 * g p.1.2 * (Real.exp (-p.2 * (p.1.1 - p.1.2) ^ 2) * p.2 ^ (-(3 / 4 : ℝ)))
  have hFm : AEStronglyMeasurable F (μQ.prod μW) := by
    have hgm : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.1 * g q.2) μQ := by
      rw [show μQ = (volume.restrict I01).prod (volume.restrict I01) from restrict_Q01]
      exact hg.1.comp_fst.mul hg.1.comp_snd
    refine hgm.comp_fst.mul ?_
    have hle_m : μQ.prod μW ≤ volume.restrict (Set.univ ×ˢ Ioi (0 : ℝ)) := by
      dsimp only [μQ, μW]
      rw [Measure.prod_restrict, Measure.volume_eq_prod (ℝ × ℝ) ℝ]
      exact Measure.restrict_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl) le_rfl
    refine (ContinuousOn.aestronglyMeasurable ?_
      (MeasurableSet.univ.prod measurableSet_Ioi)).mono_measure hle_m
    rintro p ⟨_, hp : 0 < p.2⟩
    exact ((Real.continuous_exp.comp
      ((continuous_snd.neg).mul ((continuous_fst.comp continuous_fst |>.sub
        (continuous_snd.comp continuous_fst)).pow 2))).continuousWithinAt).mul
      (continuous_snd.continuousWithinAt.rpow_const (Or.inl hp.ne'))
  have hFi : Integrable F (μQ.prod μW) := by
    refine ⟨hFm, ?_⟩
    change ∫⁻ p, ‖F p‖ₑ ∂(μQ.prod μW) < ⊤
    rw [lintegral_prod _ hFm.enorm]
    have hae : ∀ᵐ q ∂μQ, ∫⁻ w, ‖F (q, w)‖ₑ ∂μW =
        ENNReal.ofReal (Real.Gamma (1 / 4) * (8 / 3)) *
          ‖g q.1 * g q.2 * phiKernel H0 q.1 q.2‖ₑ := by
      filter_upwards [hdiag] with q hne
      have hr : 0 < |q.1 - q.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hsc := (gamma_quarter_scale hr).2
      simp only [sq_abs] at hsc
      have hnn : ∀ w ∈ Ioi (0 : ℝ),
          0 ≤ Real.exp (-w * (q.1 - q.2) ^ 2) * w ^ (-(3 / 4 : ℝ)) :=
        fun w (hw : 0 < w) => by positivity
      have hiw : IntegrableOn
          (fun w : ℝ => Real.exp (-w * (q.1 - q.2) ^ 2) * w ^ (-(3 / 4 : ℝ))) (Ioi 0) := by
        have hgi : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((1 / 4 : ℝ) - 1)) (Ioi 0) :=
          Real.GammaIntegral_convergent (by norm_num)
        have hcomp := (integrableOn_Ioi_comp_mul_right_iff
          (f := fun u : ℝ => Real.exp (-u) * u ^ ((1 / 4 : ℝ) - 1)) 0 (sq_pos_of_pos hr)).mpr
          (by simpa using hgi)
        have hrp : (|q.1 - q.2| ^ 2) ^ (-(3 / 4 : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos (sq_pos_of_pos hr) _).ne'
        refine IntegrableOn.congr_fun (hcomp.const_mul ((|q.1 - q.2| ^ 2) ^ (-(3 / 4 : ℝ)))⁻¹)
          (fun w (hw : 0 < w) => ?_) measurableSet_Ioi
        simp only [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, sq_abs] at hrp ⊢
        rw [show -(w * (q.1 - q.2) ^ 2) = -w * (q.1 - q.2) ^ 2 by ring,
          Real.mul_rpow hw.le (by rw [← sq_abs]; exact (sq_pos_of_pos hr).le)]
        field_simp [hrp]
      have hle_eq : ∫⁻ w, ‖Real.exp (-w * (q.1 - q.2) ^ 2) * w ^ (-(3 / 4 : ℝ))‖ₑ ∂μW =
          ENNReal.ofReal (Real.Gamma (1 / 4) * |q.1 - q.2| ^ (-(1 / 2 : ℝ))) := by
        dsimp only [μW]
        rw [← hsc, ofReal_integral_eq_lintegral_ofReal hiw
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw using hnn w hw)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        rw [← ofReal_norm, Real.norm_of_nonneg (hnn w hw)]
      simp_rw [F, enorm_mul (g q.1 * g q.2)]
      rw [lintegral_const_mul' _ _ enorm_ne_top, hle_eq,
        enorm_mul (g q.1),
        phiKernel_H0, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2.2
  have hswap := integral_integral_swap (f := fun q w => F (q, w)) hFi
  have hlhs : ∫ q, (∫ w, F (q, w) ∂μW) ∂μQ =
      Real.Gamma (1 / 4) * (8 / 3) * phiInner H0 1 g g := by
    rw [phiInner, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hdiag] with q hne
    have hr : 0 < |q.1 - q.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hsc := (gamma_quarter_scale hr).2
    simp only [sq_abs] at hsc
    dsimp only [F]; rw [integral_const_mul, hsc, phiKernel_H0]; ring
  have hrhs : ∫ w, (∫ q, F (q, w) ∂μQ) ∂μW =
      ∫ w in Ioi (0 : ℝ), w ^ (-(3 / 4 : ℝ)) *
        ∫ q in Q01, g q.1 * g q.2 * Real.exp (-w * (q.1 - q.2) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ => by
      dsimp only [F]; ring
  have hwi : IntegrableOn (fun w : ℝ => w ^ (-(3 / 4 : ℝ)) *
      ∫ q in Q01, g q.1 * g q.2 * Real.exp (-w * (q.1 - q.2) ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun hFi.integral_prod_right (fun w _ => by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ => by
        dsimp only [F]; ring) measurableSet_Ioi
  rw [hlhs, hrhs] at hswap
  exact ⟨hwi, by rw [← hswap]; field_simp [hcΓ.ne']⟩

private lemma phiInner_self_nonneg {g : ℝ → ℝ} (hg : InHPhi H0 1 g) :
    0 ≤ phiInner H0 1 g g := by
  have hgi := integrableOn_of_inHPhi hg
  rw [(phiInner_self_eq_mixture hg).2]
  refine mul_nonneg (div_nonneg (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).le)
    (setIntegral_nonneg measurableSet_Ioi fun w (hw : 0 < w) =>
      mul_nonneg (Real.rpow_nonneg hw.le _) ?_)
  rw [gaussian_quad_eq hgi hw]
  exact integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma continuousOn_zero_of_phiInner_zero {g : ℝ → ℝ}
    (hgc : ContinuousOn g I01) (hg : InHPhi H0 1 g) (h0 : phiInner H0 1 g g = 0) :
    ∀ s ∈ I01, g s = 0 := by
  have hgi := integrableOn_of_inHPhi hg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hwi, hmix⟩ := phiInner_self_eq_mixture hg
  rw [hmix,
    mul_eq_zero_iff_left (div_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))).ne'] at h0
  let ψ : ℝ → ℝ := fun w => ∫ q in Q01, g q.1 * g q.2 * Real.exp (-w * (q.1 - q.2) ^ 2)
  have hψnn : ∀ w : ℝ, 0 < w → 0 ≤ ψ w := fun w hw => by
    dsimp only [ψ]; rw [gaussian_quad_eq hgi hw]
    exact integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hψ1 : ψ 1 = 0 := by
    have hfc : ContinuousOn (fun w => w ^ (-(3 / 4 : ℝ)) * ψ w) (Ioi 0) :=
      ContinuousOn.mul (fun w (hw : 0 < w) =>
        (Real.continuousAt_rpow_const _ _ (Or.inl hw.ne')).continuousWithinAt)
        (continuousOn_of_dominated (bound := fun _ => M * M)
          (fun w _ => ((hgi.mul_prod hgi).1.mono_measure (by rw [← restrict_Q01])).mul
            (Continuous.aestronglyMeasurable (by continuity)))
          (fun w (hw : 0 < w) => by
            filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact (mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (q.1 - q.2)]))).trans
              (mul_le_mul (hM q.1 hq.1) (hM q.2 hq.2) (norm_nonneg _) hMp))
          (integrableOn_const (hs := by rw [Measure.volume_eq_prod, Measure.prod_prod]; simp))
          (by filter_upwards with q; exact continuousOn_const.mul
                (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn))
    have hae : ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ)), w ^ (-(3 / 4 : ℝ)) * ψ w = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
            exact mul_nonneg (Real.rpow_nonneg hw.le _) (hψnn w hw)) hwi).mp h0
    by_contra hne
    have hp' : 0 < ψ 1 := lt_of_le_of_ne (hψnn 1 zero_lt_one) (Ne.symm hne)
    have hp : 0 < (1 : ℝ) ^ (-(3 / 4 : ℝ)) * ψ 1 := by simpa using hp'
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousOn_iff.mp hfc 1 (mem_Ioi.mpr zero_lt_one) _ hp
    set r := min (1 / 2) (δ / 2)
    have hr : 0 < r := lt_min (by norm_num) (half_pos hδ)
    have hsub : Ioo 1 (1 + r) ⊆ Ioi 0 := fun w hw => lt_trans zero_lt_one hw.1
    have hnull : volume (Ioo 1 (1 + r)) = 0 := by
      have h1 : volume.restrict (Ioi 0) (Ioo 1 (1 + r)) = 0 :=
        measure_mono_null (s := Ioo 1 (1 + r))
          (t := {w : ℝ | ¬ w ^ (-(3 / 4 : ℝ)) * ψ w = 0})
          (fun w hw hz => by
            have := hb w (hsub hw) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw.1)]
                                       linarith [hw.2, min_le_right (1 / 2) (δ / 2)])
            rw [hz, Real.dist_eq, Real.one_rpow, one_mul, zero_sub, abs_neg, abs_of_pos hp'] at this
            exact this.false) (ae_iff.mp hae)
      rwa [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub] at h1
    simp [Real.volume_Ioo, hr.not_ge] at hnull
  have htrig : ∀ x : ℝ, (∫ s in I01, g s * Real.cos (x * s)) = 0 ∧
      (∫ s in I01, g s * Real.sin (x * s)) = 0 := by
    let Φ : ℝ → ℝ := fun x =>
      (∫ s in I01, g s * Real.cos (x * s)) ^ 2 + (∫ s in I01, g s * Real.sin (x * s)) ^ 2
    have hΦc : Continuous Φ := by
      have hc1 : Continuous (fun x : ℝ => ∫ s in I01, g s * Real.cos (x * s)) :=
        continuous_of_dominated (fun x => hgi.1.mul (by fun_prop))
          (fun x => by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                       rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _)
                         (by simpa using Real.abs_cos_le_one (x * s))).trans (hM s hs))
          (integrableOn_const (by simp)) (by filter_upwards with s; fun_prop)
      have hc2 : Continuous (fun x : ℝ => ∫ s in I01, g s * Real.sin (x * s)) :=
        continuous_of_dominated (fun x => hgi.1.mul (by fun_prop))
          (fun x => by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                       rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _)
                         (by simpa using Real.abs_sin_le_one (x * s))).trans (hM s hs))
          (integrableOn_const (by simp)) (by filter_upwards with s; fun_prop)
      exact (hc1.pow 2).add (hc2.pow 2)
    have hΦi : Integrable Φ (gaussianReal 0 2) :=
      (integrable_const (2 * M ^ 2)).mono' hΦc.aestronglyMeasurable (Eventually.of_forall fun x =>
        by
        have bnd : ∀ f : ℝ → ℝ, Continuous f → (∀ s, |f s| ≤ 1) → |∫ s in I01, g s * f s| ≤ M :=
          fun f hf hf1 =>
          (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
            (Integrable.mono' hgi.norm (hgi.1.mul hf.aestronglyMeasurable) (Eventually.of_forall fun
              s => show ‖g s * f s‖ ≤ ‖g s‖ by
              rw [norm_mul, Real.norm_eq_abs (f s)]
              exact mul_le_of_le_one_right (norm_nonneg _) (hf1 s))).norm
            (integrableOn_const (C := M) (by simp)) measurableSet_Icc fun s hs => by
              change ‖g s * f s‖ ≤ M
              rw [norm_mul, Real.norm_eq_abs (f s)]
              exact (mul_le_of_le_one_right (norm_nonneg _) (hf1 s)).trans (hM s hs)).trans (by
                simp))
        have b1 := bnd (fun s => Real.cos (x * s)) (by fun_prop) fun _ => Real.abs_cos_le_one _
        have b2 := bnd (fun s => Real.sin (x * s)) (by fun_prop) fun _ => Real.abs_sin_le_one _
        rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        nlinarith [sq_abs (∫ s in I01, g s * Real.cos (x * s)),
          sq_abs (∫ s in I01, g s * Real.sin (x * s)), abs_nonneg (∫ s in I01,
            g s * Real.cos (x * s)),
          abs_nonneg (∫ s in I01, g s * Real.sin (x * s))])
    have hiz : ∫ x, Φ x ∂gaussianReal 0 2 = 0 := by
      have hv2 : (⟨2 * (1 : ℝ), by positivity⟩ : NNReal) = 2 :=
        Subtype.ext (by norm_num : (2 : ℝ) * 1 = 2)
      have hq := (gaussian_quad_eq hgi zero_lt_one).symm.trans hψ1
      rwa [hv2] at hq
    have hae : ∀ᵐ x ∂gaussianReal 0 2, Φ x = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hΦi).mp hiz
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : NNReal) ≠ 0),
      ae_withDensity_iff (measurable_gaussianPDF 0 2)] at hae
    have hae' : ∀ᵐ x : ℝ, Φ x = 0 := by
      filter_upwards [hae] with x hx using hx (gaussianPDF_pos 0 (by norm_num) x).ne'
    intro x
    have h0x : Φ x = 0 := by
      by_contra hne
      have hpos : 0 < Φ x := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hΦc) x hpos
      have hnull : volume (Metric.ball x r) = 0 :=
        measure_mono_null (fun y hy (h : Φ y = 0) => (hrb hy).ne' h) (ae_iff.mp hae')
      exact (Metric.measure_ball_pos volume x hr).ne' hnull
    exact ⟨by nlinarith [sq_nonneg (∫ s in I01, g s * Real.cos (x * s)),
              sq_nonneg (∫ s in I01, g s * Real.sin (x * s))],
           by nlinarith [sq_nonneg (∫ s in I01, g s * Real.cos (x * s)),
              sq_nonneg (∫ s in I01, g s * Real.sin (x * s))]⟩
  have hconv : ∀ (s₀ : ℝ) {K : ℝ}, 0 < K →
      ∫ s in I01, g s * Real.exp (-K * (s - s₀) ^ 2) = 0 := fun s₀ {K} hK => by
    set v : NNReal := ⟨2 * K, by positivity⟩
    have hF : Integrable (fun p : ℝ × ℝ => g p.1 *
        (Real.cos (p.2 * p.1) * Real.cos (p.2 * s₀) + Real.sin (p.2 * p.1) * Real.sin (p.2 * s₀)))
        ((volume.restrict I01).prod (gaussianReal 0 v)) :=
      (Integrable.mul_prod hgi.norm (integrable_const (2 : ℝ))).mono'
        (hgi.1.comp_fst.mul (Continuous.aestronglyMeasurable (by fun_prop)))
        (Eventually.of_forall fun p => by
          rw [norm_mul, Real.norm_eq_abs (Real.cos _ * _ + _)]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (norm_nonneg _)
          rw [abs_mul, abs_mul]
          linarith [mul_le_one₀ (Real.abs_cos_le_one (p.2 * p.1)) (abs_nonneg _)
              (Real.abs_cos_le_one (p.2 * s₀)),
            mul_le_one₀ (Real.abs_sin_le_one (p.2 * p.1)) (abs_nonneg _)
              (Real.abs_sin_le_one (p.2 * s₀))])
    calc ∫ s in I01, g s * Real.exp (-K * (s - s₀) ^ 2)
        = ∫ s in I01, ∫ x, g s * (Real.cos (x * s) * Real.cos (x * s₀) +
            Real.sin (x * s) * Real.sin (x * s₀)) ∂gaussianReal 0 v :=
          setIntegral_congr_fun measurableSet_Icc fun s _ => by
            rw [integral_const_mul, exp_neg_mul_sq_eq_gaussian hK s s₀]
      _ = ∫ x, (∫ s in I01, g s * (Real.cos (x * s) * Real.cos (x * s₀) +
            Real.sin (x * s) * Real.sin (x * s₀))) ∂gaussianReal 0 v :=
          integral_integral_swap (f := fun s x => g s *
            (Real.cos (x * s) * Real.cos (x * s₀) + Real.sin (x * s) * Real.sin (x * s₀))) hF
      _ = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun x => show ∫ s in I01, _ = 0 by
          have hc : IntegrableOn (fun s => g s * Real.cos (x * s) * Real.cos (x * s₀)) I01 :=
            (Integrable.mono' hgi.norm (hgi.1.mul (by fun_prop)) (Eventually.of_forall fun s =>
              show ‖g s * _‖ ≤ ‖g s‖ by
              rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
              exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))).mul_const _
          have hs : IntegrableOn (fun s => g s * Real.sin (x * s) * Real.sin (x * s₀)) I01 :=
            (Integrable.mono' hgi.norm (hgi.1.mul (by fun_prop)) (Eventually.of_forall fun s =>
              show ‖g s * _‖ ≤ ‖g s‖ by
              rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
              exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _))).mul_const _
          have heq : (fun s : ℝ => g s * (Real.cos (x * s) * Real.cos (x * s₀) +
              Real.sin (x * s) * Real.sin (x * s₀))) =
              fun s => g s * Real.cos (x * s) * Real.cos (x * s₀) +
                g s * Real.sin (x * s) * Real.sin (x * s₀) := by ext s; ring
          rw [heq, integral_add hc hs, integral_mul_const, integral_mul_const,
            (htrig x).1, (htrig x).2, zero_mul, zero_mul, add_zero])
  have hopen : ∀ s₀ ∈ Ioo (0 : ℝ) 1, g s₀ = 0 := fun s₀ hs₀ => by
    suffices ∀ h : ℝ → ℝ, ContinuousOn h I01 → (∀ s ∈ I01, ‖h s‖ ≤ M) →
        (∀ K : ℝ, 0 < K → ∫ s in I01, h s * Real.exp (-K * (s - s₀) ^ 2) = 0) →
        h s₀ ≤ 0 by
      exact le_antisymm (this g hgc hM fun K hK => hconv s₀ hK)
        (neg_nonpos.mp (this (-g) hgc.neg (fun s hs => by simpa using hM s hs)
          fun K hK => by
            simp_rw [Pi.neg_apply, neg_mul (g _) _]
            rw [integral_neg, hconv s₀ hK, neg_zero]))
    intro h hhc hhM hh0
    by_contra hlt; push Not at hlt
    obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousOn_iff.mp hhc s₀ ⟨hs₀.1.le, hs₀.2.le⟩
      (h s₀ / 2) (half_pos hlt)
    set δ := min (min (δ₁ / 2) s₀) (1 - s₀)
    have hδ : 0 < δ := lt_min (lt_min (half_pos hδ₁) hs₀.1) (sub_pos.mpr hs₀.2)
    have hδs : δ ≤ s₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 - s₀ := min_le_right _ _
    have hge : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), h s₀ / 2 ≤ h s := fun s hs => by
      have := hb s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by
        have hδd : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    set c : ℝ := h s₀ / 2 * Real.exp (-1)
    have hc : 0 < c := by positivity
    set K : ℝ := max (1 / δ ^ 2) (((M + 1) / (c * δ ^ 2)) ^ 2 + 1)
    have hKp : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    set r : ℝ := 1 / Real.sqrt K
    have hrp : 0 < r := by positivity
    have hrδ : r ≤ δ := by
      dsimp only [r]
      rw [one_div, inv_le_comm₀ (Real.sqrt_pos.mpr hKp) hδ,
        Real.le_sqrt (inv_nonneg.mpr hδ.le) hKp.le, inv_pow, ← one_div]
      exact le_max_left _ _
    let F : ℝ → ℝ := fun s => h s * Real.exp (-K * (s - s₀) ^ 2)
    have hFi : IntegrableOn F I01 :=
      (hhc.mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).continuousOn)
        |>.integrableOn_compact isCompact_Icc
    set A : Set ℝ := Icc (s₀ - δ) (s₀ + δ)
    have hAsub : A ⊆ I01 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsp : ∫ s in I01, F s = (∫ s in A, F s) + ∫ s in I01 \ A, F s := by
      rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
        (hFi.mono_set hAsub) (hFi.mono_set sdiff_subset), union_sdiff_cancel hAsub]
    have hAlo : 2 * c * r ≤ ∫ s in A, F s := by
      have hB : Icc (s₀ - r) (s₀ + r) ⊆ A :=
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      calc 2 * c * r = ∫ _s in Icc (s₀ - r) (s₀ + r), c := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              show s₀ + r - (s₀ - r) = 2 * r by ring, ENNReal.toReal_ofReal (by positivity)]; ring
        _ ≤ ∫ s in Icc (s₀ - r) (s₀ + r), F s :=
            setIntegral_mono_on (integrableOn_const (by simp)) (hFi.mono_set (hB.trans hAsub))
              measurableSet_Icc fun s hs => by
                have hsq : K * (s - s₀) ^ 2 ≤ 1 := by
                  have : |s - s₀| ≤ r := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
                  exact (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_pos hrp]))
                    hKp.le).trans_eq (by simp [r, inv_pow, Real.sq_sqrt hKp.le,
                    mul_inv_cancel₀ hKp.ne'])
                exact mul_le_mul (hge s (hB hs)) (Real.exp_le_exp.mpr (by linarith : (-1 : ℝ) ≤ -K *
                  (s - s₀) ^ 2)) (Real.exp_nonneg _) ((half_pos hlt).le.trans (hge s (hB hs)))
        _ ≤ ∫ s in A, F s := setIntegral_mono_set (hFi.mono_set hAsub)
            (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                exact mul_nonneg ((half_pos hlt).le.trans (hge s hs)) (Real.exp_nonneg _))
            (Eventually.of_forall hB)
    have hAhi : |∫ s in I01 \ A, F s| ≤ M * Real.exp (-K * δ ^ 2) := by
      refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (hFi.mono_set sdiff_subset).norm (integrableOn_const (C := M * Real.exp (-K * δ ^ 2)) (hs :=
          ((measure_mono sdiff_subset).trans_lt (by simp : volume I01 < ⊤)).ne))
        (measurableSet_Icc.diff measurableSet_Icc) fun s hsm => ?_)).trans
        (by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
            refine mul_le_of_le_one_left (by positivity) ?_
            simpa [Real.volume_Icc] using ENNReal.toReal_mono
              (by simp : volume I01 ≠ ⊤)
              (measure_mono (sdiff_subset (s := I01) (t := A))))
      rcases hsm with ⟨hs, hnA⟩
      have hd : δ ^ 2 ≤ (s - s₀) ^ 2 := by
        rw [sq_le_sq, abs_of_pos hδ]
        exact le_of_not_gt fun h => hnA ⟨by linarith [(abs_lt.mp h).1], by
          linarith [(abs_lt.mp h).2]⟩
      dsimp only [F]; rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (hhM s hs) (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) hMp
    have hexp : M * Real.exp (-K * δ ^ 2) < 2 * c * r := by
      have h1 : Real.exp (-K * δ ^ 2) ≤ 1 / (K * δ ^ 2) := by
        rw [neg_mul, Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) ((by linarith : K * δ ^ 2 ≤ K * δ ^ 2 + 1).trans
          (Real.add_one_le_exp (K * δ ^ 2)))
      have h2 : (M + 1) / (c * δ ^ 2) < Real.sqrt K := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (M + 1) / (c * δ ^ 2))]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
      have h3 : M / (K * δ ^ 2) < c / Real.sqrt K := by
        rw [div_lt_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hKp)]
        have h4 : (M + 1) * Real.sqrt K < c * δ ^ 2 * K := by
          have h2' := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < c * δ ^ 2)).mp h2)
            (Real.sqrt_pos.mpr hKp)
          have h2'' : (M + 1) * Real.sqrt K < c * δ ^ 2 * (Real.sqrt K * Real.sqrt K) := by linarith
          rwa [Real.mul_self_sqrt hKp.le] at h2''
        nlinarith [Real.sqrt_pos.mpr hKp]
      calc M * Real.exp (-K * δ ^ 2) ≤ M / (K * δ ^ 2) := by
            simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1 hMp
        _ < c / Real.sqrt K := h3
        _ < 2 * c * r := by
            dsimp only [r]; have := div_pos hc (Real.sqrt_pos.mpr hKp)
            ring_nf at this ⊢; linarith
    have h0K := hh0 K hKp
    rw [hsp] at h0K
    linarith [(abs_le.mp hAhi).1, hAlo, hexp, h0K]
  intro s hs
  by_cases h01 : s ∈ Ioo (0 : ℝ) 1
  · exact hopen s h01
  · rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝[I01] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n =>
            by dsimp only [Function.comp_apply]; push_cast; ring)
          (Eventually.of_forall fun n => ⟨by positivity,
            div_le_one_of_le₀ (by linarith) (by positivity)⟩)
      exact tendsto_nhds_unique ((hgc 0 hs).tendsto.comp ht)
        (tendsto_const_nhds.congr fun n => (hopen _ ⟨by positivity,
          div_lt_one (by positivity) |>.mpr (by linarith)⟩).symm)
    · have hs1 : s = 1 := le_antisymm hs.2 (le_of_not_gt fun h => h01 ⟨hgt, h⟩)
      subst hs1
      have ht : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n + 2)) atTop (𝓝[I01] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [sub_zero] using (tendsto_const_nhds (x :=
            (1 : ℝ))).sub ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat
            1)).congr fun n => by dsimp only [Function.comp_apply]; push_cast; ring))
          (Eventually.of_forall fun n =>
            ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)),
              sub_le_self _ (by positivity)⟩)
      exact tendsto_nhds_unique ((hgc 1 hs).tendsto.comp ht)
        (tendsto_const_nhds.congr fun n => (hopen _
          ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)),
           sub_lt_self _ (by positivity)⟩).symm)

private lemma integral_rpow_neg_half (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Icc 0 a) ∧
      ∫ u in Icc 0 a, u ^ (-(1 / 2 : ℝ)) = 2 * a ^ (1 / 2 : ℝ) := by
  have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (by norm_num : -(1 / 2 : ℝ) > -1)
  have hiv := integral_rpow (a := 0) (b := a) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha,
    ← integrableOn_Icc_iff_integrableOn_Ioc] at hii
  rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc,
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero] at hiv
  exact ⟨hii, hiv.trans (by ring)⟩

private lemma integrableOn_rpow_sub_left (c a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun s : ℝ => (c - s) ^ (-(1 / 2 : ℝ))) (Icc (c - a) c) := by
  have hmp : MeasurePreserving (fun s : ℝ => c - s) volume volume := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) c).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    simpa only [Function.comp_def, sub_eq_add_neg] using h
  have hemb : MeasurableEmbedding (fun s : ℝ => c - s) := by
    have h1 : MeasurableEmbedding (fun s : ℝ => c + s) :=
      (MeasurableEquiv.addLeft c).measurableEmbedding
    have h2 : MeasurableEmbedding (fun s : ℝ => -s) :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    simpa only [Function.comp_def, sub_eq_add_neg] using h1.comp h2
  refine ((hmp.integrableOn_comp_preimage hemb).mpr (integral_rpow_neg_half a ha).1).mono_set
    fun s hs => ?_
  change c - s ∈ Icc 0 a
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma integrableOn_rpow_sub_right (c a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun s : ℝ => (s - c) ^ (-(1 / 2 : ℝ))) (Icc c (c + a)) := by
  have hmp : MeasurePreserving (fun s : ℝ => s - c) volume volume :=
    measurePreserving_sub_right volume c
  have hemb : MeasurableEmbedding (fun s : ℝ => s - c) := by
    have h : MeasurableEmbedding (fun s : ℝ => s + -c) :=
      (MeasurableEquiv.addRight (-c)).measurableEmbedding
    simpa only [sub_eq_add_neg] using h
  refine ((hmp.integrableOn_comp_preimage hemb).mpr (integral_rpow_neg_half a ha).1).mono_set
    fun s hs => ?_
  change s - c ∈ Icc 0 a
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma integral_phiKernel_I01 {t : ℝ} (ht : t ∈ I01) :
    IntegrableOn (fun s : ℝ => phiKernel H0 t s) I01 ∧
      ∫ s in I01, phiKernel H0 t s =
        (3 / 4 : ℝ) * (t ^ (1 / 2 : ℝ) + (1 - t) ^ (1 / 2 : ℝ)) := by
  have h1 := integral_rpow_neg_half t ht.1
  have h2 := integral_rpow_neg_half (1 - t) (sub_nonneg.mpr ht.2)
  have hleft : IntegrableOn (fun s : ℝ => |t - s| ^ (-(1 / 2 : ℝ))) (Icc 0 t) ∧
      ∫ s in Icc 0 t, |t - s| ^ (-(1 / 2 : ℝ)) = 2 * t ^ (1 / 2 : ℝ) := by
    have heq : EqOn (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ)))
        (fun s : ℝ => |t - s| ^ (-(1 / 2 : ℝ))) (Icc 0 t) :=
      fun s hs => by dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have hi : IntegrableOn (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) (Icc 0 t) := by
      simpa using integrableOn_rpow_sub_left t t ht.1
    refine ⟨hi.congr_fun heq measurableSet_Icc,
      (setIntegral_congr_fun measurableSet_Icc heq.symm).trans ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) t,
      sub_self, sub_zero, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
        h1.2]
  have hright : IntegrableOn (fun s : ℝ => |t - s| ^ (-(1 / 2 : ℝ))) (Icc t 1) ∧
      ∫ s in Icc t 1, |t - s| ^ (-(1 / 2 : ℝ)) = 2 * (1 - t) ^ (1 / 2 : ℝ) := by
    have heq : EqOn (fun s : ℝ => (s - t) ^ (-(1 / 2 : ℝ)))
        (fun s : ℝ => |t - s| ^ (-(1 / 2 : ℝ))) (Icc t 1) :=
      fun s hs => by dsimp only; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hi : IntegrableOn (fun s : ℝ => (s - t) ^ (-(1 / 2 : ℝ))) (Icc t 1) := by
      simpa using integrableOn_rpow_sub_right t (1 - t) (sub_nonneg.mpr ht.2)
    refine ⟨hi.congr_fun heq measurableSet_Icc,
      (setIntegral_congr_fun measurableSet_Icc heq.symm).trans ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) t,
      sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2),
      ← integral_Icc_eq_integral_Ioc, h2.2]
  have htot : IntegrableOn (fun s : ℝ => |t - s| ^ (-(1 / 2 : ℝ))) I01 := by
    rw [show I01 = Icc 0 t ∪ Icc t 1 from (Icc_union_Icc_eq_Icc ht.1 ht.2).symm]
    exact hleft.1.union hright.1
  refine ⟨by simp_rw [phiKernel_H0]; exact htot.const_mul _, ?_⟩
  simp_rw [phiKernel_H0]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1 |>.mpr (hleft.1.mono_set
        Ioc_subset_Icc_self))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2 |>.mpr (hright.1.mono_set
        Ioc_subset_Icc_self)),
    intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.2,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, hleft.2, hright.2]
  ring

private lemma schur_l2_inHPhi {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g (volume.restrict I01))
    (hg2 : IntegrableOn (fun s => g s ^ 2) I01) :
    InHPhi H0 1 g ∧ phiInner H0 1 g g ≤ (3 / 2 : ℝ) * ∫ s in I01, g s ^ 2 := by
  have hk_le : ∀ t ∈ I01, ∫ s in I01, phiKernel H0 t s ≤ 3 / 2 := fun t ht => by
    rw [(integral_phiKernel_I01 ht).2]
    have h1 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by norm_num)
    have h2 : (1 - t) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1) (by norm_num)
    linarith
  have hkm : Measurable (fun q : ℝ × ℝ => phiKernel H0 q.1 q.2) := by
    unfold phiKernel H0
    exact measurable_const.mul ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _)
  have hsq_int : IntegrableOn (fun q : ℝ × ℝ => g q.1 ^ 2 * phiKernel H0 q.1 q.2) Q01 ∧
      ∫ q in Q01, g q.1 ^ 2 * phiKernel H0 q.1 q.2 ≤ (3 / 2 : ℝ) * ∫ s in I01, g s ^ 2 := by
    have hfm : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.1 ^ 2 * phiKernel H0 q.1 q.2)
        ((volume.restrict I01).prod (volume.restrict I01)) :=
      (hg2.1.comp_fst).mul hkm.aestronglyMeasurable
    have hli : ∫⁻ q in Q01, ‖g q.1 ^ 2 * phiKernel H0 q.1 q.2‖ₑ ≤
        ENNReal.ofReal (3 / 2) * ∫⁻ s in I01, ‖g s ^ 2‖ₑ := by
      rw [restrict_Q01, lintegral_prod _ hfm.enorm,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
      simp_rw [enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top, mul_comm (ENNReal.ofReal _)]
      refine mul_le_mul_right ?_ _
      rw [show ∫⁻ t in I01, ‖phiKernel H0 s t‖ₑ = ENNReal.ofReal (∫ t in I01, phiKernel H0 s t) by
        rw [ofReal_integral_eq_lintegral_ofReal (integral_phiKernel_I01 hs).1
          (Eventually.of_forall fun t => phiKernel_nonneg s t)]
        exact lintegral_congr_ae (Eventually.of_forall fun t => by
          dsimp only; rw [← ofReal_norm, Real.norm_of_nonneg (phiKernel_nonneg s t)])]
      exact ENNReal.ofReal_le_ofReal (hk_le s hs)
    have hint : IntegrableOn (fun q : ℝ × ℝ => g q.1 ^ 2 * phiKernel H0 q.1 q.2) Q01 :=
      ⟨by rwa [← restrict_Q01] at hfm,
        lt_of_le_of_lt hli (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg2.2)⟩
    refine ⟨hint, ?_⟩
    have hint' : Integrable (fun q : ℝ × ℝ =>
      g q.1 ^ 2 * phiKernel H0 q.1 q.2) ((volume.restrict I01).prod (volume.restrict I01)) := by
      rw [← restrict_Q01]; exact hint
    have hki : IntegrableOn (fun s => g s ^ 2 * ∫ t in I01, phiKernel H0 s t) I01 :=
      Integrable.congr hint'.integral_prod_left (Eventually.of_forall fun s => by
        dsimp only; rw [integral_const_mul])
    rw [show ∫ q in Q01, g q.1 ^ 2 * phiKernel H0 q.1 q.2 = ∫ s in I01, g s ^ 2 * ∫ t in I01,
      phiKernel H0 s t by
      rw [restrict_Q01, integral_prod _ hint']
      exact setIntegral_congr_fun measurableSet_Icc fun s _ => integral_const_mul (g s ^ 2) _,
      mul_comm (3 / 2 : ℝ), ← integral_mul_const]
    exact setIntegral_mono_on hki (hg2.mul_const _) measurableSet_Icc fun s hs =>
      mul_le_mul_of_nonneg_left (hk_le s hs) (sq_nonneg _)
  have hsq2 : IntegrableOn (fun q : ℝ × ℝ => g q.2 ^ 2 * phiKernel H0 q.1 q.2) Q01 ∧
      ∫ q in Q01, g q.2 ^ 2 * phiKernel H0 q.1 q.2 =
        ∫ q in Q01, g q.1 ^ 2 * phiKernel H0 q.1 q.2 := by
    have hsw : Integrable (fun q : ℝ × ℝ => g q.2 ^ 2 * phiKernel H0 q.2 q.1)
        ((volume.restrict I01).prod (volume.restrict I01)) :=
      Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr
        (by rw [← restrict_Q01]; exact hsq_int.1)
    refine ⟨by change Integrable _ _; rw [restrict_Q01]
               exact hsw.congr (Eventually.of_forall fun q => by dsimp; rw [phiKernel_symm]), ?_⟩
    rw [restrict_Q01, ← MeasureTheory.integral_prod_swap
      (fun q : ℝ × ℝ => g q.1 ^ 2 * phiKernel H0 q.1 q.2)]
    exact integral_congr_ae (Eventually.of_forall fun q => by dsimp; rw [phiKernel_symm])
  have hdom : IntegrableOn (fun q : ℝ × ℝ =>
      ((g q.1 ^ 2 * phiKernel H0 q.1 q.2) + (g q.2 ^ 2 * phiKernel H0 q.1 q.2)) / 2) Q01 :=
    (hsq_int.1.add hsq2.1).div_const 2
  have hpt : ∀ q : ℝ × ℝ, |g q.1 * g q.2 * phiKernel H0 q.1 q.2| ≤
      ((g q.1 ^ 2 * phiKernel H0 q.1 q.2) + (g q.2 ^ 2 * phiKernel H0 q.1 q.2)) / 2 := fun q => by
    rw [abs_mul (g q.1 * g q.2), abs_of_nonneg (phiKernel_nonneg q.1 q.2)]
    have : 2 * |g q.1 * g q.2| ≤ g q.1 ^ 2 + g q.2 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|g q.1| - |g q.2|), sq_abs (g q.1), sq_abs (g q.2)]
    nlinarith [phiKernel_nonneg q.1 q.2]
  have hgg : IntegrableOn (fun q : ℝ × ℝ => g q.1 * g q.2 * phiKernel H0 q.1 q.2) Q01 :=
    hdom.mono' (by rw [restrict_Q01]
                   exact (hgm.comp_fst.mul hgm.comp_snd).mul hkm.aestronglyMeasurable)
      (Eventually.of_forall fun q => by simpa using hpt q)
  refine ⟨⟨hgm, hgg⟩, ?_⟩
  calc phiInner H0 1 g g ≤ ∫ q in Q01,
        ((g q.1 ^ 2 * phiKernel H0 q.1 q.2) + (g q.2 ^ 2 * phiKernel H0 q.1 q.2)) / 2 :=
        setIntegral_mono hgg hdom fun q => (le_abs_self _).trans (hpt q)
    _ = ∫ q in Q01, g q.1 ^ 2 * phiKernel H0 q.1 q.2 := by
        rw [integral_div, integral_add hsq_int.1 hsq2.1, hsq2.2]; ring
    _ ≤ (3 / 2 : ℝ) * ∫ s in I01, g s ^ 2 := hsq_int.2

private lemma inHPhi_of_bounded {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g (volume.restrict I01))
    {M : ℝ} (hM : ∀ s ∈ I01, |g s| ≤ M) :
    InHPhi H0 1 g ∧ phiInner H0 1 g g ≤ (3 / 2 : ℝ) * M ^ 2 := by
  have hMp : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hg2 : IntegrableOn (fun s => g s ^ 2) I01 :=
    (integrableOn_const (C := M ^ 2) (by simp)).mono' (hgm.pow 2) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hMp] using hM s hs))
  obtain ⟨hi, hb⟩ := schur_l2_inHPhi hgm hg2
  refine ⟨hi, hb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  exact (setIntegral_mono_on hg2 (integrableOn_const (C :=
    M ^ 2) (by simp)) measurableSet_Icc fun s hs =>
    sq_le_sq.mpr (by simpa [abs_of_nonneg hMp] using hM s hs)).trans (by simp)

private lemma inHPhi_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g I01) : InHPhi H0 1 g := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact (inHPhi_of_bounded (hg.aestronglyMeasurable measurableSet_Icc) fun s hs => by
    simpa using hM s hs).1

private lemma integrableOn_cross {f g : ℝ → ℝ} (hf : InHPhi H0 1 f) (hg : InHPhi H0 1 g) :
    IntegrableOn (fun q : ℝ × ℝ => f q.1 * g q.2 * phiKernel H0 q.1 q.2) Q01 := by
  have hkm : Measurable (fun q : ℝ × ℝ => phiKernel H0 q.1 q.2) := by
    unfold phiKernel H0
    exact measurable_const.mul ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _)
  have hfm : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1 * g q.2 * phiKernel H0 q.1 q.2)
      (volume.restrict Q01) := by
    rw [restrict_Q01]
    exact (hf.1.comp_fst.mul hg.1.comp_snd).mul hkm.aestronglyMeasurable
  refine ⟨hfm, ?_⟩
  let a : ℕ → ℝ → ℝ := fun n s => min |f s| (n : ℝ)
  let b : ℕ → ℝ → ℝ := fun n s => min |g s| (n : ℝ)
  have hbd : ∀ n : ℕ, ∫⁻ q in Q01, ENNReal.ofReal (a n q.1 * b n q.2 * phiKernel H0 q.1 q.2) ≤
      ENNReal.ofReal ((∫ q in Q01, ‖f q.1 * f q.2 * phiKernel H0 q.1 q.2‖) +
        ∫ q in Q01, ‖g q.1 * g q.2 * phiKernel H0 q.1 q.2‖) := fun n => by
    have ha : InHPhi H0 1 (a n) := (inHPhi_of_bounded (hf.1.norm.inf aestronglyMeasurable_const)
      fun s _ => by
        rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _).1
    have hb : InHPhi H0 1 (b n) := (inHPhi_of_bounded (hg.1.norm.inf aestronglyMeasurable_const)
      fun s _ => by
        rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
        exact min_le_right _ _).1
    have hd : InHPhi H0 1 (a n - b n) := (inHPhi_of_bounded (ha.1.sub hb.1) fun s _ =>
      (abs_sub _ _).trans (add_le_add
        (by rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]; exact min_le_right _ _)
        (by
          rw [abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
          exact min_le_right _ _))).1
    have hab : IntegrableOn (fun q : ℝ × ℝ => a n q.1 * b n q.2 * phiKernel H0 q.1 q.2) Q01 :=
      (inHPhi_of_bounded (ha.1.add hb.1) fun s _ => (abs_add_le _ _).trans (by
        have h1 : 0 ≤ a n s := le_min (abs_nonneg _) (Nat.cast_nonneg n)
        have h2 : 0 ≤ b n s := le_min (abs_nonneg _) (Nat.cast_nonneg n)
        rw [abs_of_nonneg h1, abs_of_nonneg h2]
        exact add_le_add (min_le_right _ _) (min_le_right _ _))).1.2.mono'
        (by rw [restrict_Q01]; exact (ha.1.comp_fst.mul hb.1.comp_snd).mul hkm.aestronglyMeasurable)
        (Eventually.of_forall fun q => by
          have h1 : 0 ≤ a n q.1 := le_min (abs_nonneg _) (Nat.cast_nonneg n)
          have h2 : 0 ≤ b n q.2 := le_min (abs_nonneg _) (Nat.cast_nonneg n)
          have h3 : 0 ≤ a n q.2 := le_min (abs_nonneg _) (Nat.cast_nonneg n)
          have h4 : 0 ≤ b n q.1 := le_min (abs_nonneg _) (Nat.cast_nonneg n)
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 h2) (phiKernel_nonneg _ _))]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (phiKernel_nonneg _ _))
    have hba : IntegrableOn (fun q : ℝ × ℝ => b n q.1 * a n q.2 * phiKernel H0 q.1 q.2) Q01 ∧
        ∫ q in Q01, b n q.1 * a n q.2 * phiKernel H0 q.1 q.2 = phiInner H0 1 (a n) (b n) := by
      have hsw : Integrable (fun q : ℝ × ℝ => a n q.2 * b n q.1 * phiKernel H0 q.2 q.1)
          ((volume.restrict I01).prod (volume.restrict I01)) :=
        Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding |>.mpr
          (by rw [← restrict_Q01]; exact hab)
      refine ⟨by change Integrable _ _; rw [restrict_Q01]
                 exact hsw.congr (Eventually.of_forall fun q => by
                   dsimp; rw [phiKernel_symm]; ring), ?_⟩
      rw [phiInner, restrict_Q01, ← MeasureTheory.integral_prod_swap
        (fun q : ℝ × ℝ => a n q.1 * b n q.2 * phiKernel H0 q.1 q.2)]
      exact integral_congr_ae (Eventually.of_forall fun q => by dsimp; rw [phiKernel_symm]; ring)
    have h0 := phiInner_self_nonneg hd
    have hexp : phiInner H0 1 (a n - b n) (a n - b n) =
        phiInner H0 1 (a n) (a n) + phiInner H0 1 (b n) (b n) - 2 * phiInner H0 1 (a n) (b n) := by
      have he : (fun q : ℝ × ℝ =>
        (a n q.1 - b n q.1) * (a n q.2 - b n q.2) * phiKernel H0 q.1 q.2) =
          fun q => (a n q.1 * a n q.2 * phiKernel H0 q.1 q.2 +
            b n q.1 * b n q.2 * phiKernel H0 q.1 q.2) -
            (a n q.1 * b n q.2 * phiKernel H0 q.1 q.2 +
              b n q.1 * a n q.2 * phiKernel H0 q.1 q.2) := by ext q; ring
      calc phiInner H0 1 (a n - b n) (a n - b n)
          = ∫ q in Q01, ((a n q.1 * a n q.2 * phiKernel H0 q.1 q.2 +
              b n q.1 * b n q.2 * phiKernel H0 q.1 q.2) -
              (a n q.1 * b n q.2 * phiKernel H0 q.1 q.2 +
                b n q.1 * a n q.2 * phiKernel H0 q.1 q.2)) :=
            setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
              fun q _ => congrFun he q
        _ = (phiInner H0 1 (a n) (a n) + phiInner H0 1 (b n) (b n)) -
              (phiInner H0 1 (a n) (b n) + ∫ q in Q01, b n q.1 * a n q.2 * phiKernel H0 q.1 q.2) :=
                by
            have h1 := integral_sub (f := fun q : ℝ × ℝ =>
                a n q.1 * a n q.2 * phiKernel H0 q.1 q.2 +
                  b n q.1 * b n q.2 * phiKernel H0 q.1 q.2)
              (g := fun q : ℝ × ℝ =>
                a n q.1 * b n q.2 * phiKernel H0 q.1 q.2 +
                  b n q.1 * a n q.2 * phiKernel H0 q.1 q.2)
              (ha.2.add hb.2) (hab.add hba.1)
            rw [h1, integral_add ha.2 hb.2, integral_add hab hba.1]; rfl
        _ = _ := by rw [hba.2]; ring
    have hfa : phiInner H0 1 (a n) (a n) ≤ ∫ q in Q01, ‖f q.1 * f q.2 * phiKernel H0 q.1 q.2‖ :=
      setIntegral_mono ha.2 hf.2.norm fun q => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (phiKernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (min_le_left _ _) (min_le_left _ _)
          (le_min (abs_nonneg _) (Nat.cast_nonneg n)) (abs_nonneg _)) (phiKernel_nonneg _ _)
    have hgb : phiInner H0 1 (b n) (b n) ≤ ∫ q in Q01, ‖g q.1 * g q.2 * phiKernel H0 q.1 q.2‖ :=
      setIntegral_mono hb.2 hg.2.norm fun q => by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (phiKernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (min_le_left _ _) (min_le_left _ _)
          (le_min (abs_nonneg _) (Nat.cast_nonneg n)) (abs_nonneg _)) (phiKernel_nonneg _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hab (Eventually.of_forall fun q =>
      mul_nonneg (mul_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))
        (le_min (abs_nonneg _) (Nat.cast_nonneg n))) (phiKernel_nonneg _ _))]
    exact ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ phiInner H0 1 (a n) (b n) := integral_nonneg fun q =>
        mul_nonneg (mul_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))
          (le_min (abs_nonneg _) (Nat.cast_nonneg n))) (phiKernel_nonneg _ _)
      change phiInner H0 1 (a n) (b n) ≤ _; linarith)
  have hsup : ∫⁻ q in Q01, ‖f q.1 * g q.2 * phiKernel H0 q.1 q.2‖ₑ ≤
      ⨆ n : ℕ, ∫⁻ q in Q01, ENNReal.ofReal (a n q.1 * b n q.2 * phiKernel H0 q.1 q.2) := by
    have ham : ∀ n : ℕ, AEMeasurable
        (fun q : ℝ × ℝ => ENNReal.ofReal (a n q.1 * b n q.2 * phiKernel H0 q.1 q.2))
        (volume.restrict Q01) := fun n => by
      rw [restrict_Q01]
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        (((hf.1.norm.inf aestronglyMeasurable_const).comp_fst.mul
          (hg.1.norm.inf aestronglyMeasurable_const).comp_snd).mul
            hkm.aestronglyMeasurable).aemeasurable
    rw [← lintegral_iSup' ham
      (Eventually.of_forall fun q m n hmn => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul
          (min_le_min_left _ (Nat.cast_le.mpr hmn)) (min_le_min_left _ (Nat.cast_le.mpr hmn))
          (le_min (abs_nonneg _) (Nat.cast_nonneg m)) (le_min (abs_nonneg _) (Nat.cast_nonneg n)))
          (phiKernel_nonneg _ _)))]
    refine lintegral_mono fun q => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max |f q.1| |g q.2|)
    refine le_iSup_of_le n ?_
    rw [← ofReal_norm, norm_mul, norm_mul, Real.norm_of_nonneg (phiKernel_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (by
      simp only [a, b, Real.norm_eq_abs, min_eq_left ((le_max_left _ _).trans hn),
        min_eq_left ((le_max_right _ _).trans hn)]; exact le_rfl)
  exact lt_of_le_of_lt (hsup.trans (iSup_le hbd)) ENNReal.ofReal_lt_top

private lemma inHPhi_zero : InHPhi H0 1 0 :=
  ⟨aestronglyMeasurable_const, by simp [IntegrableOn]⟩

private lemma inHPhi_smul (c : ℝ) {f : ℝ → ℝ} (hf : InHPhi H0 1 f) :
    InHPhi H0 1 (fun s => c * f s) :=
  ⟨hf.1.const_mul c, IntegrableOn.congr_fun (hf.2.const_mul (c * c)) (fun q _ => by ring)
    (measurableSet_Icc.prod measurableSet_Icc)⟩

private lemma inHPhi_add {f g : ℝ → ℝ} (hf : InHPhi H0 1 f) (hg : InHPhi H0 1 g) :
    InHPhi H0 1 (f + g) :=
  ⟨hf.1.add hg.1, ((hf.2.add (integrableOn_cross hf hg)).add
    ((integrableOn_cross hg hf).add hg.2)).congr_fun (fun q _ => by simp only [Pi.add_apply]; ring)
    (measurableSet_Icc.prod measurableSet_Icc)⟩

private lemma inHPhi_sub {f g : ℝ → ℝ} (hf : InHPhi H0 1 f) (hg : InHPhi H0 1 g) :
    InHPhi H0 1 (f - g) := by
  have : f - g = f + fun s => (-1 : ℝ) * g s := by ext s; simp [sub_eq_add_neg]
  exact this ▸ inHPhi_add hf (inHPhi_smul (-1) hg)

private lemma inHPhi_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, InHPhi H0 1 (f i)) : InHPhi H0 1 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact inHPhi_zero
  | @insert a s ha ih =>
    have : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    exact this ▸ inHPhi_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi =>
      hf i (Finset.mem_insert_of_mem hi))

private lemma phiInner_comm (f g : ℝ → ℝ) : phiInner H0 1 f g = phiInner H0 1 g f := by
  rw [phiInner, phiInner, restrict_Q01,
    ← MeasureTheory.integral_prod_swap (fun q : ℝ × ℝ => f q.1 * g q.2 * phiKernel H0 q.1 q.2)]
  exact integral_congr_ae (Eventually.of_forall fun q => by dsimp; rw [phiKernel_symm]; ring)

private lemma phiInner_smul_left (c : ℝ) (f g : ℝ → ℝ) :
    phiInner H0 1 (fun s => c * f s) g = c * phiInner H0 1 f g := by
  simp only [phiInner, mul_assoc, integral_const_mul]

private lemma phiInner_smul_right (c : ℝ) (f g : ℝ → ℝ) :
    phiInner H0 1 f (fun s => c * g s) = c * phiInner H0 1 f g := by
  rw [phiInner_comm, phiInner_smul_left, phiInner_comm]

private lemma phiInner_add_left {f₁ f₂ g : ℝ → ℝ}
    (h1 : InHPhi H0 1 f₁) (h2 : InHPhi H0 1 f₂) (hg : InHPhi H0 1 g) :
    phiInner H0 1 (f₁ + f₂) g = phiInner H0 1 f₁ g + phiInner H0 1 f₂ g := by
  rw [phiInner, show (fun q : ℝ × ℝ => (f₁ + f₂) q.1 * g q.2 * phiKernel H0 q.1 q.2) =
    fun q => f₁ q.1 * g q.2 * phiKernel H0 q.1 q.2 + f₂ q.1 * g q.2 * phiKernel H0 q.1 q.2
    by ext q; simp only [Pi.add_apply]; ring,
    integral_add (integrableOn_cross h1 hg) (integrableOn_cross h2 hg)]; rfl

private lemma phiInner_add_right {f g₁ g₂ : ℝ → ℝ}
    (hf : InHPhi H0 1 f) (h1 : InHPhi H0 1 g₁) (h2 : InHPhi H0 1 g₂) :
    phiInner H0 1 f (g₁ + g₂) = phiInner H0 1 f g₁ + phiInner H0 1 f g₂ := by
  rw [phiInner_comm, phiInner_add_left h1 h2 hf, phiInner_comm g₁, phiInner_comm g₂]

private lemma phiInner_sub_left {f₁ f₂ g : ℝ → ℝ}
    (h1 : InHPhi H0 1 f₁) (h2 : InHPhi H0 1 f₂) (hg : InHPhi H0 1 g) :
    phiInner H0 1 (f₁ - f₂) g = phiInner H0 1 f₁ g - phiInner H0 1 f₂ g := by
  have he : f₁ - f₂ = f₁ + fun s => (-1 : ℝ) * f₂ s := by ext s; simp [sub_eq_add_neg]
  rw [he, phiInner_add_left h1 (inHPhi_smul (-1) h2) hg, phiInner_smul_left]; ring

private lemma phiInner_sub_right {f g₁ g₂ : ℝ → ℝ}
    (hf : InHPhi H0 1 f) (h1 : InHPhi H0 1 g₁) (h2 : InHPhi H0 1 g₂) :
    phiInner H0 1 f (g₁ - g₂) = phiInner H0 1 f g₁ - phiInner H0 1 f g₂ := by
  rw [phiInner_comm, phiInner_sub_left h1 h2 hf, phiInner_comm g₁, phiInner_comm g₂]

private lemma phiInner_sum_left {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i ∈ s, InHPhi H0 1 (f i)) (hg : InHPhi H0 1 g) :
    phiInner H0 1 (fun x => ∑ i ∈ s, f i x) g = ∑ i ∈ s, phiInner H0 1 (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiInner]
  | @insert a s ha ih =>
    have he : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [he, phiInner_add_left (hf a (Finset.mem_insert_self a s))
      (inHPhi_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)) hg,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma phiInner_self_add {f g : ℝ → ℝ} (hf : InHPhi H0 1 f) (hg : InHPhi H0 1 g) :
    phiInner H0 1 (f + g) (f + g) =
      phiInner H0 1 f f + 2 * phiInner H0 1 f g + phiInner H0 1 g g := by
  rw [phiInner_add_left hf hg (inHPhi_add hf hg), phiInner_add_right hf hf hg,
    phiInner_add_right hg hf hg, phiInner_comm g f]; ring

private lemma phiInner_self_sub {f g : ℝ → ℝ} (hf : InHPhi H0 1 f) (hg : InHPhi H0 1 g) :
    phiInner H0 1 (f - g) (f - g) =
      phiInner H0 1 f f - 2 * phiInner H0 1 f g + phiInner H0 1 g g := by
  rw [phiInner_sub_left hf hg (inHPhi_sub hf hg), phiInner_sub_right hf hf hg,
    phiInner_sub_right hg hf hg, phiInner_comm g f]; ring

private lemma phiInner_self_add_le {f g : ℝ → ℝ} (hf : InHPhi H0 1 f) (hg : InHPhi H0 1 g) :
    phiInner H0 1 (f + g) (f + g) ≤ 2 * phiInner H0 1 f f + 2 * phiInner H0 1 g g := by
  linarith [phiInner_self_add hf hg, phiInner_self_sub hf hg,
    phiInner_self_nonneg (inHPhi_sub hf hg)]

private lemma phiInner_cauchy_schwarz {f g : ℝ → ℝ} (hf : InHPhi H0 1 f) (hg : InHPhi H0 1 g) :
    (phiInner H0 1 f g) ^ 2 ≤ phiInner H0 1 f f * phiInner H0 1 g g := by
  by_cases hgg : phiInner H0 1 g g = 0
  · rw [hgg, mul_zero]
    by_contra hlt; push Not at hlt
    have hne : phiInner H0 1 f g ≠ 0 := fun h => by simp [h] at hlt
    set t : ℝ := -(phiInner H0 1 f f + 1) / (2 * phiInner H0 1 f g)
    have h0 := phiInner_self_nonneg (inHPhi_add hf (inHPhi_smul t hg))
    rw [phiInner_self_add hf (inHPhi_smul t hg), phiInner_smul_right,
      phiInner_smul_left, phiInner_smul_right, hgg, mul_zero, mul_zero, add_zero,
      show 2 * (t * phiInner H0 1 f g) = -(phiInner H0 1 f f + 1) by
        dsimp only [t]; field_simp [hne]] at h0
    linarith
  · have hgp : 0 < phiInner H0 1 g g := lt_of_le_of_ne (phiInner_self_nonneg hg) (Ne.symm hgg)
    set t : ℝ := -phiInner H0 1 f g / phiInner H0 1 g g
    have h0 := phiInner_self_nonneg (inHPhi_add hf (inHPhi_smul t hg))
    rw [phiInner_self_add hf (inHPhi_smul t hg), phiInner_smul_right,
      phiInner_smul_left, phiInner_smul_right] at h0
    have := mul_le_mul_of_nonneg_right h0 hgp.le
    dsimp only [t] at this; field_simp [hgp.ne'] at this; linarith

private lemma phiOp_integrable {g : ℝ → ℝ} (hg : ContinuousOn g I01) {t : ℝ} (ht : t ∈ I01) :
    IntegrableOn (fun s => g s * phiKernel H0 t s) I01 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ((integral_phiKernel_I01 ht).1.const_mul M).mono'
    ((hg.aestronglyMeasurable measurableSet_Icc).mul (integral_phiKernel_I01 ht).1.1)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, Real.norm_of_nonneg (phiKernel_nonneg t s)]
        exact mul_le_mul_of_nonneg_right (hM s hs) (phiKernel_nonneg t s))

private lemma phiOp_add {f g : ℝ → ℝ} (hf : ContinuousOn f I01) (hg : ContinuousOn g I01)
    {t : ℝ} (ht : t ∈ I01) : phiOp H0 1 (f + g) t = phiOp H0 1 f t + phiOp H0 1 g t := by
  simp only [phiOp, Pi.add_apply, add_mul]
  exact integral_add (phiOp_integrable hf ht) (phiOp_integrable hg ht)

private lemma phiOp_smul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    phiOp H0 1 (fun s => c * f s) t = c * phiOp H0 1 f t := by
  simp only [phiOp, mul_assoc, integral_const_mul]

private lemma phiOp_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I01) {t : ℝ} (ht : t ∈ I01) :
    phiOp H0 1 (fun x => ∑ i ∈ s, f i x) t = ∑ i ∈ s, phiOp H0 1 (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phiOp]
  | @insert a s ha ih =>
    have he : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [he, phiOp_add (hf a (Finset.mem_insert_self a s))
      (continuousOn_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)) ht,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma phiOp_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g I01) :
    ContinuousOn (phiOp H0 1 g) I01 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hdom : IntegrableOn (fun u : ℝ => M * u ^ (-(1 / 2 : ℝ))) I01 :=
    (integral_rpow_neg_half 1 zero_le_one).1.const_mul M
  let G : ℝ → ℝ := fun x => g (max 0 (min 1 x))
  have hGc : Continuous G :=
    hg.comp_continuous (continuous_const.sup (continuous_const.inf continuous_id))
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hGe : ∀ x ∈ I01, G x = g x := fun x hx => by
    simp only [G, min_eq_right hx.2, max_eq_right hx.1]
  have hGM : ∀ x : ℝ, ‖G x‖ ≤ M := fun x =>
    hM _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hhalf : ∀ (h : ℝ → ℝ), Continuous h → (∀ x, ‖h x‖ ≤ M) →
      ContinuousOn (fun t : ℝ => ∫ u in I01,
        (Ioc (0 : ℝ) t).indicator (fun u => h (t - u) * u ^ (-(1 / 2 : ℝ))) u) I01 :=
    fun h hhc hhM => by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; rintro ⟨t₀, ht₀⟩
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun u => M * u ^ (-(1 / 2 : ℝ)))
        (Eventually.of_forall fun ⟨t, _⟩ =>
          ((hhc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (integral_rpow_neg_half 1 zero_le_one).1.1).indicator measurableSet_Ioc)
        (Eventually.of_forall fun ⟨t, _⟩ => by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
          by_cases hm : u ∈ Ioc (0 : ℝ) t
          · rw [indicator_of_mem hm, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hm.1.le _)]
            exact mul_le_mul_of_nonneg_right (hhM _) (Real.rpow_nonneg hm.1.le _)
          · rw [indicator_of_notMem hm, norm_zero]
            exact mul_nonneg hMp (Real.rpow_nonneg hu.1 _))
        hdom ?_
      have hne : ∀ᵐ u ∂volume.restrict I01, u ≠ 0 ∧ u ≠ t₀ :=
        ae_restrict_of_ae (by
          rw [eventually_and]
          exact ⟨ae_iff.mpr (by simp), ae_iff.mpr (by simp)⟩)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with u hu ⟨hu0, hut⟩
      have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      rcases lt_or_gt_of_ne hut with hlt | hgt
      · have hev : ∀ᶠ x : I01 in 𝓝 ⟨t₀, ht₀⟩, u < x.1 :=
          continuous_subtype_val.continuousAt.eventually (lt_mem_nhds hlt)
        have hlim : Tendsto (fun x : I01 => h (x.1 - u) * u ^ (-(1 / 2 : ℝ))) (𝓝 ⟨t₀, ht₀⟩)
            (𝓝 ((Ioc (0 : ℝ) t₀).indicator (fun v => h (t₀ - v) * v ^ (-(1 / 2 : ℝ))) u)) := by
          rw [indicator_of_mem (show u ∈ Ioc 0 t₀ from ⟨hup, hlt.le⟩)]
          exact ((hhc.continuousAt.comp
            (continuous_subtype_val.sub continuous_const).continuousAt).mul
            continuousAt_const).tendsto
        have hfeq : (fun x : I01 => h (x.1 - u) * u ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 ⟨t₀, ht₀⟩]
            fun x : I01 => (Ioc (0 : ℝ) x.1).indicator
              (fun v => h (x.1 - v) * v ^ (-(1 / 2 : ℝ))) u := by
          filter_upwards [hev] with x hx
          exact (indicator_of_mem (show u ∈ Ioc 0 x.1 from ⟨hup, hx.le⟩)
            (fun v => h (x.1 - v) * v ^ (-(1 / 2 : ℝ)))).symm
        exact hlim.congr' hfeq
      · have hev : ∀ᶠ x : I01 in 𝓝 ⟨t₀, ht₀⟩, x.1 < u :=
          continuous_subtype_val.continuousAt.eventually (gt_mem_nhds hgt)
        have h0eq : (Ioc (0 : ℝ) t₀).indicator (fun v => h (t₀ - v) * v ^ (-(1 / 2 : ℝ))) u = 0 :=
          indicator_of_notMem (show u ∉ Ioc 0 t₀ from fun hm => hm.2.not_gt hgt) _
        rw [h0eq]
        have hfeq : (fun _ : I01 => (0 : ℝ)) =ᶠ[𝓝 ⟨t₀, ht₀⟩]
            fun x : I01 => (Ioc (0 : ℝ) x.1).indicator
              (fun v => h (x.1 - v) * v ^ (-(1 / 2 : ℝ))) u := by
          filter_upwards [hev] with x hx
          exact (indicator_of_notMem (show u ∉ Ioc 0 x.1 from fun hm => hm.2.not_gt hx) _).symm
        exact tendsto_const_nhds.congr' hfeq
  have h1 := hhalf G hGc hGM
  have h2 : ContinuousOn (fun t : ℝ => ∫ u in I01,
      (Ioc (0 : ℝ) (1 - t)).indicator (fun u =>
        G (1 - ((1 - t) - u)) * u ^ (-(1 / 2 : ℝ))) u) I01 :=
    (hhalf (fun y => G (1 - y)) (hGc.comp (continuous_const.sub continuous_id))
      fun y => hGM _).comp (continuous_const.sub continuous_id).continuousOn
      fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  refine ((h1.add h2).const_mul (3 / 8 : ℝ)).congr fun t ht => ?_
  have he1 : ∫ u in I01, (Ioc 0 t).indicator (fun u => G (t - u) * u ^ (-(1 / 2 : ℝ))) u =
      ∫ s in Icc 0 t, g s * |t - s| ^ (-(1 / 2 : ℝ)) := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc 0 t ⊆ I01 from fun u hu => ⟨hu.1.le, hu.2.trans ht.2⟩),
      ← intervalIntegral.integral_of_le ht.1,
      show ∫ u in (0 : ℝ)..t, G (t - u) * u ^ (-(1 / 2 : ℝ)) =
        ∫ s in (0 : ℝ)..t, G (t - (t - s)) * (t - s) ^ (-(1 / 2 : ℝ)) by
        simpa [sub_self, sub_zero] using (intervalIntegral.integral_comp_sub_left
          (a := 0) (b := t) (fun u => G (t - u) * u ^ (-(1 / 2 : ℝ))) t).symm,
      intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs => by
      rw [sub_sub_cancel, hGe s ⟨hs.1, hs.2.trans ht.2⟩, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  have he2 : ∫ u in I01, (Ioc 0 (1 - t)).indicator
      (fun u => G (1 - ((1 - t) - u)) * u ^ (-(1 / 2 : ℝ))) u =
      ∫ s in Icc t 1, g s * |t - s| ^ (-(1 / 2 : ℝ)) := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc 0 (1 - t) ⊆ I01 from fun u hu => ⟨hu.1.le,
        hu.2.trans (sub_le_self 1 ht.1)⟩),
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2),
      show ∫ u in (0 : ℝ)..(1 - t), G (1 - ((1 - t) - u)) * u ^ (-(1 / 2 : ℝ)) =
        ∫ s in t..1, G (1 - ((1 - t) - (s - t))) * (s - t) ^ (-(1 / 2 : ℝ)) by
        simpa [sub_self] using (intervalIntegral.integral_comp_sub_right
          (a := t) (b := 1) (fun u => G (1 - ((1 - t) - u)) * u ^ (-(1 / 2 : ℝ))) t).symm,
      intervalIntegral.integral_of_le ht.2, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun s hs => by
      rw [show 1 - (1 - t - (s - t)) = s by ring, hGe s ⟨ht.1.trans hs.1, hs.2⟩,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
  have hi := phiOp_integrable hg ht
  have hi' : IntegrableOn (fun s => g s * |t - s| ^ (-(1 / 2 : ℝ))) I01 := by
    have := hi.const_mul (8 / 3 : ℝ)
    exact IntegrableOn.congr_fun this (fun s _ => by
      simp only [phiKernel_H0]; ring) measurableSet_Icc
  dsimp only [phiOp, Pi.add_apply]; rw [he1, he2]
  simp_rw [phiKernel_H0, ← mul_assoc, mul_comm (g _) (3 / 8 : ℝ), mul_assoc]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1 |>.mpr (hi'.mono_set fun s hs => ⟨hs.1.le,
        hs.2.trans ht.2⟩))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2 |>.mpr (hi'.mono_set fun s hs =>
        ⟨ht.1.trans hs.1.le, hs.2⟩)),
    intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.2,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]

private lemma exists_countable_dense_inHPhi :
    ∃ p : ℕ → ℝ → ℝ, (∀ m, ContinuousOn (p m) I01) ∧
      (∀ n : ℕ, ∃ m, ∀ s ∈ I01, p m s = s ^ n) ∧
      ∀ g, InHPhi H0 1 g → ∀ ε : ℝ, 0 < ε → ∃ m, phiInner H0 1 (g - p m) (g - p m) < ε := by
  have hcnt : Countable (Polynomial ℚ) :=
    Function.Injective.countable
      (f := fun q : Polynomial ℚ =>
        (⟨q.natDegree, fun i : Fin (q.natDegree + 1) => q.coeff i.1⟩ : Σ d : ℕ, Fin (d + 1) → ℚ))
      fun a b h => by
        have hd : a.natDegree = b.natDegree := congrArg Sigma.fst h
        have hfn : ∀ (d₁ d₂ : ℕ) (f₁ : Fin (d₁ + 1) → ℚ) (f₂ : Fin (d₂ + 1) → ℚ),
            d₁ = d₂ → HEq f₁ f₂ → ∀ (n : ℕ) (h₁ : n < d₁ + 1) (h₂ : n < d₂ + 1),
            f₁ ⟨n, h₁⟩ = f₂ ⟨n, h₂⟩ := by
          rintro d _ f₁ f₂ rfl hf n h₁ h₂; cases eq_of_heq hf; rfl
        ext n
        by_cases hn : n < a.natDegree + 1
        · exact hfn _ _ _ _ hd (Sigma.mk.inj h).2 n hn (hd ▸ hn)
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  obtain ⟨Q, hQ⟩ := exists_surjective_nat (Polynomial ℚ)
  refine ⟨fun m s => Polynomial.aeval s (Q m),
    fun m => (Polynomial.continuous_aeval (Q m)).continuousOn,
    fun n => let ⟨m, hm⟩ := hQ (Polynomial.X ^ n); ⟨m, fun s _ => by simp [hm]⟩,
    fun g hg ε hε => ?_⟩
  set δ : ℝ := ε / 20
  have hδ : 0 < δ := by positivity
  let tr : ℕ → ℝ → ℝ := fun N s => max (-(N : ℝ)) (min (N : ℝ) (g s))
  have htr_in : ∀ N, InHPhi H0 1 (tr N) := fun N =>
    (inHPhi_of_bounded (aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hg.1))
      fun s _ => abs_le.mpr ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)⟩).1
  have htr_lim : Tendsto (fun N : ℕ => phiInner H0 1 (g - tr N) (g - tr N)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _q in Q01, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun q => ‖g q.1 * g q.2 * phiKernel H0 q.1 q.2‖)
      (fun N => (inHPhi_sub hg (htr_in N)).2.1) hg.2.norm (fun N => Eventually.of_forall fun q =>
        ?_)
      (Eventually.of_forall fun q => ?_)
    · have hab : ∀ x : ℝ, |x - max (-(N : ℝ)) (min (N : ℝ) x)| ≤ |x| := fun x => by
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        rcases le_total x (N : ℝ) with h1 | h1
        · rw [min_eq_right h1]
          rcases le_total (-(N : ℝ)) x with h2 | h2
          · simp [max_eq_right h2]
          · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (phiKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hab (g q.1)) (hab (g q.2)) (abs_nonneg _) (abs_nonneg _))
        (phiKernel_nonneg _ _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈max |g q.1| |g q.2|⌉₊] with N hN
      have h1 : |g q.1| ≤ N := (le_max_left _ _).trans (Nat.le_ceil _ |>.trans (Nat.cast_le.mpr hN))
      have h2 : |g q.2| ≤ N :=
        (le_max_right _ _).trans (Nat.le_ceil _ |>.trans (Nat.cast_le.mpr hN))
      have he1 : tr N q.1 = g q.1 := by
        simp only [tr, min_eq_right (abs_le.mp h1).2, max_eq_right (abs_le.mp h1).1]
      have he2 : tr N q.2 = g q.2 := by
        simp only [tr, min_eq_right (abs_le.mp h2).2, max_eq_right (abs_le.mp h2).1]
      simp [Pi.sub_apply, he1, he2]
  obtain ⟨N, hN0⟩ := Metric.tendsto_atTop.mp htr_lim δ hδ
  have hN : phiInner H0 1 (g - tr N) (g - tr N) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg (phiInner_self_nonneg (inHPhi_sub hg (htr_in N)))]
      using hN0 N le_rfl
  have htr_lp : MemLp (tr N) 2 (volume.restrict I01) :=
    MemLp.of_bound (htr_in N).1 (N : ℝ) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_left _ _)⟩)
  obtain ⟨fB, hfB⟩ := Metric.denseRange_iff.mp
    (BoundedContinuousFunction.toLp_denseRange (α := ℝ) (E := ℝ)
      (μ := volume.restrict I01) (𝕜 := ℝ) (p := 2) (by norm_num))
    (htr_lp.toLp (tr N)) (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
  have hfB_in : InHPhi H0 1 fB := inHPhi_of_continuousOn fB.continuous.continuousOn
  have hNB : phiInner H0 1 (tr N - fB) (tr N - fB) ≤ (3 / 2 : ℝ) * δ := by
    have hfB_lp : MemLp (fun s => fB s) 2 (volume.restrict I01) :=
      MemLp.of_bound fB.continuous.aestronglyMeasurable ‖fB‖
        (Eventually.of_forall fun s => fB.norm_coe_le_norm s)
    have hlp : MemLp (fun s => tr N s - fB s) 2 (volume.restrict I01) :=
      htr_lp.sub hfB_lp
    have hsq := (schur_l2_inHPhi hlp.1 hlp.integrable_sq).2
    refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hd : eLpNorm (fun s =>
      tr N s - fB s) 2 (volume.restrict I01) ≤ ENNReal.ofReal (Real.sqrt δ) := by
      have hto : BoundedContinuousFunction.toLp 2 (volume.restrict I01) ℝ fB =
          hfB_lp.toLp (fun s => fB s) :=
        Lp.ext_iff.mpr ((BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict I01) ℝ fB).trans
          (hfB_lp.coeFn_toLp).symm)
      have h1 : dist (htr_lp.toLp (tr N)) (hfB_lp.toLp (fun s => fB s)) < Real.sqrt δ := by
        rwa [← hto]
      rw [Lp.dist_edist, Lp.edist_toLp_toLp] at h1
      rw [← ENNReal.ofReal_toReal hlp.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal h1.le
    have h2 : ∫⁻ s in I01, ‖tr N s - fB s‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal δ := by
      have := ENNReal.rpow_le_rpow hd (by norm_num : (0 : ℝ) ≤ 2)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
        ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg δ), Real.sq_sqrt hδ.le] at this
      exact this
    rw [← ENNReal.ofReal_le_ofReal_iff hδ.le,
      ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq (Eventually.of_forall fun _ =>
        sq_nonneg _)]
    refine (lintegral_congr_ae (Eventually.of_forall fun s => ?_)).le.trans h2
    rw [← ofReal_norm, Real.norm_eq_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.rpow_two]
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 fB fB.continuous.continuousOn
    (Real.sqrt δ / 2) (half_pos (Real.sqrt_pos.mpr hδ))
  have hQ_near : ∃ q : Polynomial ℚ, ∀ s ∈ I01,
      |Polynomial.aeval s q - P.eval s| < Real.sqrt δ / 2 := by
    set D : ℕ := P.natDegree + 1
    have hD : 0 < (D : ℝ) := by positivity
    have hrat : ∀ i : ℕ, ∃ r : ℚ, |(r : ℝ) - P.coeff i| < Real.sqrt δ / (2 * D) := fun i =>
      let ⟨r, hr⟩ :=
        exists_rat_near (P.coeff i) (div_pos (Real.sqrt_pos.mpr hδ) (mul_pos zero_lt_two hD))
      ⟨r, by rwa [abs_sub_comm]⟩
    choose r hr using hrat
    refine ⟨∑ i ∈ Finset.range D, Polynomial.C (r i) * Polynomial.X ^ i, fun s hs => ?_⟩
    have hPe : P.eval s = ∑ i ∈ Finset.range D, P.coeff i * s ^ i :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) s
    have hQe : Polynomial.aeval s (∑ i ∈ Finset.range D, Polynomial.C (r i) * Polynomial.X ^ i) =
        ∑ i ∈ Finset.range D, (r i : ℝ) * s ^ i := by simp [map_sum]
    rw [hQe, hPe, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_lt_sum_of_nonempty
      (g := fun _ : ℕ => Real.sqrt δ / (2 * D))
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) fun i _ => ?_).trans_eq ?_)
    · rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hs.1 i)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)).trans_lt (hr i)
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hD.ne']; rfl
  obtain ⟨q, hq⟩ := hQ_near
  obtain ⟨m, rfl⟩ := hQ q
  have hqm_in : InHPhi H0 1 (fun s => Polynomial.aeval s (Q m)) :=
    inHPhi_of_continuousOn (Polynomial.continuous_aeval (Q m)).continuousOn
  have hBq : phiInner H0 1 ((fun s => fB s) - fun s => Polynomial.aeval s (Q m))
      ((fun s => fB s) - fun s => Polynomial.aeval s (Q m)) ≤ (3 / 2 : ℝ) * δ := by
    have := (inHPhi_of_bounded
      ((fB.continuous.sub (Polynomial.continuous_aeval (Q m))).continuousOn.aestronglyMeasurable
        measurableSet_Icc) (M := Real.sqrt δ) fun s hs => by
        have h1 := hP s hs; have h2 := hq s hs
        rw [Pi.sub_apply, abs_sub_comm]
        exact ((abs_sub_le (Polynomial.aeval s (Q m)) (P.eval s) (fB s)).trans
          (add_le_add h2.le h1.le)).trans_eq (add_halves _)).2
    rwa [Real.sq_sqrt hδ.le] at this
  have hsp1 : g - (fun s => Polynomial.aeval s (Q m)) =
      (g - tr N) + ((tr N - fun s => fB s) + ((fun s => fB s) - fun s =>
        Polynomial.aeval s (Q m))) := by
    ext s; simp
  refine ⟨m, ?_⟩
  change phiInner H0 1 (g - fun s => Polynomial.aeval s (Q m))
    (g - fun s => Polynomial.aeval s (Q m)) < ε
  rw [hsp1]
  have h12 := phiInner_self_add_le (inHPhi_sub (htr_in N) hfB_in) (inHPhi_sub hfB_in hqm_in)
  have h012 := phiInner_self_add_le (inHPhi_sub hg (htr_in N))
    (inHPhi_add (inHPhi_sub (htr_in N) hfB_in) (inHPhi_sub hfB_in hqm_in))
  dsimp only [δ] at hN hNB hBq
  linarith

private noncomputable def ell (g : ℝ → ℝ) : ℝ :=
  phiOp H0 1 g (1 / 2)

private lemma half_mem_I01 : (1 / 2 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩

private lemma ell_add {f g : ℝ → ℝ} (hf : ContinuousOn f I01) (hg : ContinuousOn g I01) :
    ell (f + g) = ell f + ell g :=
  phiOp_add hf hg half_mem_I01

private lemma ell_sub {f g : ℝ → ℝ} (hf : ContinuousOn f I01) (hg : ContinuousOn g I01) :
    ell (f - g) = ell f - ell g := by
  have he : f - g = f + fun s => (-1 : ℝ) * g s := by ext s; simp [sub_eq_add_neg]
  rw [he, ell_add hf (show ContinuousOn (fun s =>
    (-1 : ℝ) * g s) I01 from continuousOn_const.mul hg)]
  have hs : ell (fun s => (-1 : ℝ) * g s) = -ell g := by rw [ell, phiOp_smul]; simp [ell]
  rw [hs]; ring

private lemma ell_smul (c : ℝ) (f : ℝ → ℝ) : ell (fun s => c * f s) = c * ell f :=
  phiOp_smul c f (1 / 2)

private lemma ell_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I01) :
    ell (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ell (f i) :=
  phiOp_sum s hf half_mem_I01

private noncomputable def spikeFn (η s : ℝ) : ℝ :=
  (max |s - 1 / 2| η) ^ (-(5 / 8 : ℝ))

private lemma spikeFn_continuous {η : ℝ} (hη : 0 < η) : Continuous (spikeFn η) :=
  Continuous.rpow_const ((continuous_id.sub continuous_const).abs.sup continuous_const)
    fun _ => Or.inl (lt_of_lt_of_le hη (le_max_right _ _)).ne'

private lemma spikeFn_bounds {η : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) :
    phiInner H0 1 (spikeFn η) (spikeFn η) ≤ 96 ∧
      3 * η ^ (-(1 / 8 : ℝ)) - 6 ≤ ell (spikeFn η) := by
  have hsc : ContinuousOn (spikeFn η) I01 := (spikeFn_continuous hη).continuousOn
  have hnn : ∀ s : ℝ, 0 ≤ spikeFn η s := fun s =>
    Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _
  have hinner : ∀ u : ℝ, 0 < u →
      ∫ v in Ioo (0 : ℝ) u, v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)) ≤
        8 * u ^ (-(1 / 8 : ℝ)) := fun u hu => by
    have hu2 : 0 < u / 2 := half_pos hu
    have hA : IntegrableOn (fun v =>
      v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ))) (Ioc 0 (u / 2)) ∧
        ∫ v in Ioc 0 (u / 2), v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)) ≤
          4 * u ^ (-(1 / 8 : ℝ)) := by
      have hi1 : IntegrableOn (fun v : ℝ => v ^ (-(5 / 8 : ℝ))) (Ioc 0 (u / 2)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hu2.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      have hdom := hi1.mul_const ((u / 2) ^ (-(1 / 2 : ℝ)))
      have hpt : ∀ v ∈ Ioc (0 : ℝ) (u / 2),
          v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)) ≤
            v ^ (-(5 / 8 : ℝ)) * (u / 2) ^ (-(1 / 2 : ℝ)) := fun v hv =>
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hu2 (show u / 2 ≤ u - v by linarith [hv.2]) (by norm_num))
          (Real.rpow_nonneg hv.1.le _)
      have hint : IntegrableOn (fun v =>
        v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ))) (Ioc 0 (u / 2)) :=
        hdom.mono' (hi1.1.mul ((ContinuousOn.aestronglyMeasurable
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun v (hv : v ∈ Ioc 0 (u
            / 2)) => Or.inl (show u - v ≠ 0 by linarith [hv.2, hu2]))
          measurableSet_Ioc))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _)
            (Real.rpow_nonneg (show 0 ≤ u - v by linarith [hv.2, hu2]) _))]
          exact hpt v hv)
      refine ⟨hint, (setIntegral_mono_on hint hdom measurableSet_Ioc hpt).trans ?_⟩
      rw [integral_mul_const, ← intervalIntegral.integral_of_le hu2.le,
        integral_rpow (Or.inl (by norm_num)), show -(5 / 8 : ℝ) + 1 = 3 / 8 by norm_num,
        Real.zero_rpow (by norm_num), sub_zero, div_mul_eq_mul_div,
        ← Real.rpow_add hu2, show (3 / 8 : ℝ) + -(1 / 2 : ℝ) = -(1 / 8 : ℝ) by norm_num,
        show u / 2 = u * (1 / 2 : ℝ) by ring, Real.mul_rpow hu.le (by norm_num)]
      have hc : (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 3 / 2 := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
        exact (Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by norm_num : (1 / 8 : ℝ) ≤
          1 / 2)).trans
          (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num)
      have hup := Real.rpow_pos_of_pos hu (-(1 / 8 : ℝ))
      nlinarith
    have hB : IntegrableOn (fun v =>
      v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ))) (Ioo (u / 2) u) ∧
        ∫ v in Ioo (u / 2) u, v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)) ≤
          4 * u ^ (-(1 / 8 : ℝ)) := by
      have hi2 : IntegrableOn (fun v : ℝ => (u - v) ^ (-(1 / 2 : ℝ))) (Ioo (u / 2) u) :=
        (integrableOn_rpow_sub_left u (u / 2) hu2.le).mono_set
          fun v hv => ⟨by linarith [hv.1], hv.2.le⟩
      have hdom := hi2.const_mul ((u / 2) ^ (-(5 / 8 : ℝ)))
      have hpt : ∀ v ∈ Ioo (u / 2) u,
          v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)) ≤
            (u / 2) ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)) := fun v hv =>
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hu2 hv.1.le (by norm_num))
          (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _)
      have hint : IntegrableOn (fun v =>
        v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ))) (Ioo (u / 2) u) :=
        hdom.mono' ((ContinuousOn.aestronglyMeasurable
          (fun v (hv : v ∈ Ioo (u / 2) u) =>
            (Real.continuousAt_rpow_const _ _ (Or.inl (hu2.trans hv.1).ne')).continuousWithinAt)
          measurableSet_Ioo).mul hi2.1) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hu2.trans hv.1).le _)
            (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _))]
          exact hpt v hv)
      refine ⟨hint, (setIntegral_mono_on hint hdom measurableSet_Ioo hpt).trans ?_⟩
      have hev : ∫ v in Ioo (u / 2) u, (u - v) ^ (-(1 / 2 : ℝ)) = 2 * (u / 2) ^ (1 / 2 : ℝ) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (half_le_self hu.le),
          intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) u,
          sub_self, show u - u / 2 = u / 2 by ring, intervalIntegral.integral_of_le hu2.le,
          ← integral_Icc_eq_integral_Ioc, (integral_rpow_neg_half (u / 2) hu2.le).2]
      rw [integral_const_mul, hev, ← mul_assoc, mul_comm ((u / 2) ^ _) 2, mul_assoc,
        ← Real.rpow_add hu2, show -(5 / 8 : ℝ) + 1 / 2 = -(1 / 8 : ℝ) by norm_num,
        show u / 2 = u * (1 / 2 : ℝ) by ring, Real.mul_rpow hu.le (by norm_num)]
      have hc : (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
        exact (Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans
          (by norm_num)
      have hup := Real.rpow_pos_of_pos hu (-(1 / 8 : ℝ))
      nlinarith
    rw [show Ioo (0 : ℝ) u = Ioc 0 (u / 2) ∪ Ioo (u / 2) u by
          ext v; simp only [mem_Ioo, mem_union, mem_Ioc]
          exact ⟨fun h => (le_or_gt v (u / 2)).imp (fun h1 => ⟨h.1, h1⟩) (fun h1 => ⟨h1, h.2⟩),
            fun h => h.elim (fun h1 => ⟨h1.1, h1.2.trans_lt (half_lt_self hu)⟩)
              fun h1 => ⟨hu2.trans h1.1, h1.2⟩⟩,
      setIntegral_union (disjoint_left.mpr fun v h1 h2 => h1.2.not_gt h2.1)
        measurableSet_Ioo hA.1 hB.1]
    linarith [hA.2, hB.2]
  have hub : phiInner H0 1 (spikeFn η) (spikeFn η) ≤ 96 := by
    have hprod : ∫ q in Q01, spikeFn η q.1 * spikeFn η q.2 * |q.1 - q.2| ^ (-(1 / 2 : ℝ)) ≤ 256 :=
      by
      let k : ℝ → ℝ → ℝ := fun u v =>
        (max |u| η) ^ (-(5 / 8 : ℝ)) * (max |v| η) ^ (-(5 / 8 : ℝ)) * |u - v| ^ (-(1 / 2 : ℝ))
      have hkc : IntegrableOn (fun q : ℝ × ℝ => k q.1 q.2) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
        have h1 : Continuous (fun u : ℝ => (max |u| η) ^ (-(5 / 8 : ℝ))) :=
          Continuous.rpow_const (continuous_abs.sup continuous_const)
            fun u => Or.inl (lt_of_lt_of_le hη (le_max_right _ _)).ne'
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          h1.continuousOn
        have hCp : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by norm_num, by norm_num⟩)
        have hker : IntegrableOn (fun q : ℝ × ℝ => |q.1 - q.2| ^ (-(1 / 2 : ℝ)))
            (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
          have hfm : AEStronglyMeasurable (fun q : ℝ × ℝ => |q.1 - q.2| ^ (-(1 / 2 : ℝ)))
              ((volume.restrict (Icc (-1) 1)).prod (volume.restrict (Icc (-1) 1))) :=
            ((continuous_fst.sub continuous_snd).abs.measurable.pow_const _).aestronglyMeasurable
          refine ⟨by rwa [← restrict_prod] at hfm, ?_⟩
          change ∫⁻ q in _, _ < ⊤
          rw [restrict_prod, lintegral_prod _ hfm.enorm]
          refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc
            (g := fun _ => ENNReal.ofReal 8) fun u hu => ?_) (by
              rw [setLIntegral_const]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
          have hiu : IntegrableOn (fun v : ℝ => |u - v| ^ (-(1 / 2 : ℝ))) (Icc (-1) 1) ∧
              ∫ v in Icc (-1) 1, |u - v| ^ (-(1 / 2 : ℝ)) ≤ 8 := by
            have hl := integral_rpow_neg_half (u + 1) (by linarith [hu.1])
            have hr := integral_rpow_neg_half (1 - u) (by linarith [hu.2])
            have hli : IntegrableOn (fun v : ℝ => |u - v| ^ (-(1 / 2 : ℝ))) (Icc (-1) u) :=
              IntegrableOn.congr_fun
                ((integrableOn_rpow_sub_left u (u + 1) (by linarith [hu.1])).mono_set
                  fun v hv => ⟨by linarith [hv.1], hv.2⟩)
                (fun v hv =>
                  congrArg (· ^ (-(1 / 2 : ℝ))) (abs_of_nonneg (sub_nonneg.mpr hv.2)).symm)
                measurableSet_Icc
            have hri : IntegrableOn (fun v : ℝ => |u - v| ^ (-(1 / 2 : ℝ))) (Icc u 1) :=
              IntegrableOn.congr_fun
                ((integrableOn_rpow_sub_right u (1 - u) (by linarith [hu.2])).mono_set
                  fun v hv => ⟨hv.1, by linarith [hv.2]⟩)
                (fun v hv => congrArg (· ^ (-(1 / 2 : ℝ)))
                  ((abs_sub_comm u v).trans (abs_of_nonneg (sub_nonneg.mpr hv.1))).symm)
                measurableSet_Icc
            refine ⟨(Icc_union_Icc_eq_Icc hu.1 hu.2) ▸ hli.union hri, ?_⟩
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
              ← intervalIntegral.integral_add_adjacent_intervals
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr (hli.mono_set
                  Ioc_subset_Icc_self))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2).mpr (hri.mono_set
                  Ioc_subset_Icc_self))]
            have e1 : ∫ v in (-1)..u, |u - v| ^ (-(1 / 2 : ℝ)) = 2 * (u + 1) ^ (1 / 2 : ℝ) := by
              rw [intervalIntegral.integral_congr fun v hv => by
                    exact congrArg (· ^ (-(1 / 2 : ℝ))) (abs_of_nonneg (sub_nonneg.mpr (uIcc_of_le
                      hu.1 ▸ hv).2)),
                intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) u,
                sub_self, sub_neg_eq_add, intervalIntegral.integral_of_le (by linarith [hu.1]),
                ← integral_Icc_eq_integral_Ioc, hl.2]
            have e2 : ∫ v in u..1, |u - v| ^ (-(1 / 2 : ℝ)) = 2 * (1 - u) ^ (1 / 2 : ℝ) := by
              rw [intervalIntegral.integral_congr fun v hv => by
                    exact congrArg (· ^ (-(1 / 2 : ℝ))) ((abs_sub_comm u v).trans (abs_of_nonneg
                      (sub_nonneg.mpr (uIcc_of_le hu.2 ▸ hv).1))),
                intervalIntegral.integral_comp_sub_right (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) u,
                sub_self, intervalIntegral.integral_of_le (by linarith [hu.2]),
                ← integral_Icc_eq_integral_Ioc, hr.2]
            rw [e1, e2]
            have b1 : (u + 1) ^ (1 / 2 : ℝ) ≤ 2 := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith [hu.2]
            have b2 : (1 - u) ^ (1 / 2 : ℝ) ≤ 2 := by
              rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; linarith [hu.1]
            linarith
          rw [show ∫⁻ v in Icc (-1 : ℝ) 1, ‖|u - v| ^ (-(1 / 2 : ℝ))‖ₑ =
              ENNReal.ofReal (∫ v in Icc (-1) 1, |u - v| ^ (-(1 / 2 : ℝ))) by
            rw [ofReal_integral_eq_lintegral_ofReal hiu.1 (Eventually.of_forall fun _ => by
              positivity)]
            exact lintegral_congr_ae (Eventually.of_forall fun v => by
              dsimp only
              rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])]
          exact ENNReal.ofReal_le_ofReal hiu.2
        exact (hker.const_mul (C * C)).mono'
          (((h1.comp continuous_fst).mul (h1.comp continuous_snd)).aestronglyMeasurable.mul hker.1)
          (by filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
              simp only [k, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hC q.1 hq.1) (hC q.2 hq.2) (norm_nonneg _) hCp) (by positivity))
      have hq_pos : ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, k q.1 q.2 ≤ 64 := by
        have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 :=
          fun q hq => ⟨⟨by linarith [hq.1.1], hq.1.2⟩, ⟨by linarith [hq.2.1], hq.2.2⟩⟩
        have hkp := hkc.mono_set hsub
        let T1 : Set (ℝ × ℝ) := {q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 | q.2 < q.1}
        let T2 : Set (ℝ × ℝ) := {q ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 | q.1 < q.2}
        have hm1 : MeasurableSet T1 := (measurableSet_Ioc.prod measurableSet_Ioc).inter
          (isOpen_lt continuous_snd continuous_fst).measurableSet
        have hm2 : MeasurableSet T2 := (measurableSet_Ioc.prod measurableSet_Ioc).inter
          (isOpen_lt continuous_fst continuous_snd).measurableSet
        have hT1 : ∫ q in T1, k q.1 q.2 ≤ 32 := by
          have hfib : Integrable (fun q : ℝ × ℝ => T1.indicator (fun p => k p.1 p.2) q)
              ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
            rw [← restrict_prod]
            have hsubT : T1 ⊆ Ioc 0 1 ×ˢ Ioc 0 1 := fun _ h => h.1
            rw [integrable_indicator_iff hm1, IntegrableOn, Measure.restrict_restrict hm1,
              inter_eq_self_of_subset_left hsubT]
            exact hkp.mono_set hsubT
          rw [← integral_indicator hm1, show ∫ q, T1.indicator (fun p => k p.1 p.2) q =
            ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, T1.indicator (fun p => k p.1 p.2) q by
              rw [setIntegral_indicator hm1,
                inter_eq_self_of_subset_right (show T1 ⊆ _ from fun _ h => h.1),
                integral_indicator hm1],
            restrict_prod, integral_prod _ hfib]
          have hdom : IntegrableOn (fun u : ℝ => 8 * u ^ (-(3 / 4 : ℝ))) (Ioc 0 1) :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
              (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul 8
          refine (setIntegral_mono_on hfib.integral_prod_left hdom measurableSet_Ioc
            fun u hu => ?_).trans ?_
          · have heq : ∫ v in Ioc (0 : ℝ) 1, T1.indicator (fun p => k p.1 p.2) (u, v) =
                ∫ v in Ioo (0 : ℝ) u, k u v := by
              have hpre : {v : ℝ | (u, v) ∈ T1} = Ioo 0 u := by
                ext v; simp only [T1, mem_ofPred, mem_prod, mem_Ioc, mem_Ioo]
                exact ⟨fun h => ⟨h.1.2.1, h.2⟩,
                  fun h => ⟨⟨hu, h.1, h.2.le.trans hu.2⟩, h.2⟩⟩
              have hind : (fun v : ℝ => T1.indicator (fun p => k p.1 p.2) (u, v)) =
                  (Ioo 0 u).indicator (k u) := by
                ext v; by_cases hv : v ∈ Ioo 0 u
                · have h1 : (u, v) ∈ T1 := by change v ∈ {w : ℝ | (u, w) ∈ T1}; rwa [hpre]
                  rw [indicator_of_mem h1, indicator_of_mem hv]
                · have h1 : (u, v) ∉ T1 := fun a => hv (hpre ▸ a)
                  rw [indicator_of_notMem h1, indicator_of_notMem hv]
              rw [hind, setIntegral_indicator measurableSet_Ioo,
                inter_eq_self_of_subset_right (show Ioo 0 u ⊆ Ioc 0 1 from fun v hv => ⟨hv.1,
                  hv.2.le.trans hu.2⟩)]
            rw [heq]
            have hki : IntegrableOn (k u) (Ioo 0 u) := by
              have h1 : Continuous (fun v : ℝ => (max |v| η) ^ (-(5 / 8 : ℝ))) :=
                Continuous.rpow_const (continuous_abs.sup continuous_const)
                  fun _ => Or.inl (lt_of_lt_of_le hη (le_max_right _ _)).ne'
              have hi2 : IntegrableOn (fun v : ℝ => (u - v) ^ (-(1 / 2 : ℝ))) (Ioo 0 u) :=
                (integrableOn_rpow_sub_left u u hu.1.le).mono_set
                  fun v hv => ⟨by linarith [hv.1], hv.2.le⟩
              exact (hi2.const_mul (η ^ (-(5 / 8 : ℝ)) * η ^ (-(5 / 8 : ℝ)))).mono'
                ((continuous_const.mul h1).aestronglyMeasurable.mul
                  (hi2.1.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
                                   rw [abs_of_pos (sub_pos.mpr hv.2)])))
                (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
                    simp only [k, abs_of_pos (sub_pos.mpr hv.2)]
                    have hnn' : 0 ≤ (max |u| η) ^ (-(5 / 8 : ℝ)) * (max |v| η) ^ (-(5 / 8 : ℝ)) *
                      (u - v) ^ (-(1 / 2 : ℝ)) :=
                      mul_nonneg (mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _
                      _)).le _) (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _))
                      (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
                    rw [Real.norm_of_nonneg hnn']
                    exact mul_le_mul_of_nonneg_right (mul_le_mul
                      (Real.rpow_le_rpow_of_nonpos hη (le_max_right _ _) (by norm_num))
                      (Real.rpow_le_rpow_of_nonpos hη (le_max_right _ _) (by norm_num))
                      (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _) (by
                        positivity)) (Real.rpow_nonneg (sub_pos.mpr hv.2).le _))
            have hdi : IntegrableOn
                (fun v : ℝ => u ^ (-(5 / 8 : ℝ)) * (v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ))))
                (Ioo 0 u) := by
              have h1 : IntegrableOn (fun v : ℝ => v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)))
                  (Ioc 0 (u / 2)) :=
                (((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hu.1).le).mp
                  (intervalIntegral.intervalIntegrable_rpow' (r :=
                    -(5 / 8 : ℝ)) (by norm_num))).mul_const
                    ((u / 2) ^ (-(1 / 2 : ℝ)))).mono'
                  (((ContinuousOn.aestronglyMeasurable (fun v (hv : v ∈ Ioc 0 (u / 2)) =>
                    (Real.continuousAt_rpow_const _ _ (Or.inl hv.1.ne')).continuousWithinAt)
                    measurableSet_Ioc)).mul (ContinuousOn.aestronglyMeasurable
                    (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun v (hv : v
                      ∈ Ioc 0 (u / 2)) => Or.inl (show u - v ≠ 0 by linarith [hv.2, half_pos hu.1]))
                    measurableSet_Ioc))
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
                      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv.1.le _)
                        (Real.rpow_nonneg (show 0 ≤ u - v by linarith [hv.2, half_pos hu.1]) _))]
                      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hu.1)
                        (show u / 2 ≤ u - v by linarith [hv.2,
                        hu.1]) (by norm_num)) (Real.rpow_nonneg hv.1.le _))
              have h2 : IntegrableOn (fun v : ℝ => v ^ (-(5 / 8 : ℝ)) * (u - v) ^ (-(1 / 2 : ℝ)))
                  (Ioo (u / 2) u) :=
                (((integrableOn_rpow_sub_left u (u / 2) (half_pos hu.1).le).mono_set
                  fun v hv => ⟨by linarith [hv.1], hv.2.le⟩)
                  |>.const_mul ((u / 2) ^ (-(5 / 8 : ℝ)))).mono'
                  ((ContinuousOn.aestronglyMeasurable (fun v (hv : v ∈ Ioo (u / 2) u) =>
                    (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans (half_pos hu.1) hv.1).ne'))
                      |>.continuousWithinAt) measurableSet_Ioo).mul
                    (ContinuousOn.aestronglyMeasurable (fun v (hv : v ∈ Ioo (u / 2) u) =>
                      ((Real.continuousAt_rpow_const _ _ (Or.inl (sub_pos.mpr hv.2).ne')).comp
                        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt)
                      measurableSet_Ioo))
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
                      rw [Real.norm_of_nonneg (mul_nonneg
                        (Real.rpow_nonneg (lt_trans (half_pos hu.1) hv.1).le _)
                        (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _))]
                      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos
                        (half_pos hu.1) hv.1.le (by norm_num))
                        (Real.rpow_nonneg (sub_nonneg.mpr hv.2.le) _))
              have h12 : Ioo (0 : ℝ) u = Ioc 0 (u / 2) ∪ Ioo (u / 2) u := by
                ext v; simp only [mem_Ioo, mem_union, mem_Ioc]
                exact ⟨fun h => (le_or_gt v (u / 2)).imp (fun a => ⟨h.1, a⟩) fun a => ⟨a, h.2⟩,
                  fun h => h.elim (fun a => ⟨a.1, a.2.trans_lt (half_lt_self hu.1)⟩)
                    fun a => ⟨(half_pos hu.1).trans a.1, a.2⟩⟩
              rw [h12]; exact (h1.union h2).const_mul _
            refine (setIntegral_mono_on hki hdi measurableSet_Ioo fun v hv => ?_).trans ?_
            · simp only [k, mul_assoc, abs_of_pos hu.1, abs_of_pos hv.1,
                abs_of_pos (sub_pos.mpr hv.2)]
              exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hu.1 (le_max_left _ _) (by norm_num))
                (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos hv.1 (le_max_left _ _) (by norm_num))
                  (Real.rpow_nonneg (sub_pos.mpr hv.2).le _))
                (mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _)
                  (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)) (Real.rpow_nonneg hu.1.le _)
            · rw [integral_const_mul]
              exact (mul_le_mul_of_nonneg_left (hinner u hu.1) (Real.rpow_nonneg hu.1.le
                _)).trans_eq
                (by rw [mul_left_comm, ← Real.rpow_add hu.1]; norm_num)
          · rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
              integral_rpow (Or.inl (by norm_num))]; norm_num
        have hT2 : ∫ q in T2, k q.1 q.2 = ∫ q in T1, k q.1 q.2 := by
          rw [← integral_indicator hm2, ← integral_indicator hm1,
            Measure.volume_eq_prod, ← MeasureTheory.integral_prod_swap]
          exact integral_congr_ae (Eventually.of_forall fun q => by
            by_cases h : q ∈ T1
            · have h' : q.swap ∈ T2 := ⟨⟨h.1.2, h.1.1⟩, h.2⟩
              simp only [indicator_of_mem h, indicator_of_mem h', Prod.fst_swap, Prod.snd_swap,
                k, abs_sub_comm]; ring
            · have h' : q.swap ∉ T2 := fun a => h ⟨⟨a.1.2, a.1.1⟩, a.2⟩
              simp [indicator_of_notMem h, indicator_of_notMem h'])
        have hae : (T1 ∪ T2 : Set (ℝ × ℝ)) =ᵐ[volume] (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
          have hd : volume {q : ℝ × ℝ | q.1 = q.2} = 0 := by
            rw [Measure.volume_eq_prod,
              Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]; simp
          have hd' : ∀ᵐ q : ℝ × ℝ, q.1 ≠ q.2 := ae_iff.mpr (by simpa only [not_not] using hd)
          filter_upwards [hd'] with q hne
          exact propext ⟨fun h => h.elim And.left And.left,
            fun h => (lt_or_gt_of_ne hne).symm.imp (fun a => ⟨h, a⟩) fun a => ⟨h, a⟩⟩
        rw [← Measure.restrict_congr_set hae,
          setIntegral_union (disjoint_left.mpr fun q h1 h2 => h1.2.not_gt h2.2) hm2
            (hkp.mono_set (show T1 ⊆ _ from fun _ h =>
              h.1)) (hkp.mono_set (show T2 ⊆ _ from fun _ h => h.1)), hT2]
        linarith
      have hquad : ∀ s₁ s₂ : ℝ, |s₁| = 1 → |s₂| = 1 →
          ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, k (s₁ * q.1) (s₂ * q.2) ≤ 64 := fun s₁ s₂ h1 h2 =>
            by
        have hne_ae : ∀ᵐ q ∂volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1), q.1 ≠ q.2 :=
          ae_restrict_of_ae (ae_iff.mpr (by
            have : {q : ℝ × ℝ | ¬ q.1 ≠ q.2} = {q : ℝ × ℝ | q.1 = q.2} := by ext q; simp
            rw [this, Measure.volume_eq_prod,
              Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]; simp))
        refine (setIntegral_mono_ae_restrict ?_ (hkc.mono_set fun q hq =>
            ⟨⟨by linarith [hq.1.1], hq.1.2⟩, ⟨by linarith [hq.2.1], hq.2.2⟩⟩) ?_).trans hq_pos
        · have he : (fun q : ℝ × ℝ => (s₁ * q.1, s₂ * q.2)) '' (Ioc 0 1 ×ˢ Ioc 0 1) ⊆
              Icc (-1) 1 ×ˢ Icc (-1) 1 := by
            rintro _ ⟨q, hq, rfl⟩
            have b1 : |s₁ * q.1| ≤ 1 := by
              rw [abs_mul, h1, one_mul, abs_of_pos hq.1.1]; exact hq.1.2
            have b2 : |s₂ * q.2| ≤ 1 := by
              rw [abs_mul, h2, one_mul, abs_of_pos hq.2.1]; exact hq.2.2
            exact ⟨abs_le.mp b1, abs_le.mp b2⟩
          have h1' : s₁ = 1 ∨ s₁ = -1 := eq_or_eq_neg_of_abs_eq h1
          have h2' : s₂ = 1 ∨ s₂ = -1 := eq_or_eq_neg_of_abs_eq h2
          have hmp1 : ∀ s : ℝ, s = 1 ∨ s = -1 →
              MeasurePreserving (fun x : ℝ => s * x) volume volume := fun s hs => by
            rcases hs with rfl | rfl
            · have : (fun x : ℝ => (1 : ℝ) * x) = id := by ext x; simp
              rw [this]; exact MeasurePreserving.id volume
            · simpa only [neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
          have hmp : MeasurePreserving (fun q : ℝ × ℝ => (s₁ * q.1, s₂ * q.2)) volume volume := by
            rw [Measure.volume_eq_prod ℝ ℝ]; exact (hmp1 s₁ h1').prod (hmp1 s₂ h2')
          have hemb1 : ∀ s : ℝ, s = 1 ∨ s = -1 →
              MeasurableEmbedding (fun x : ℝ => s * x) := fun s hs => by
            rcases hs with rfl | rfl
            · have : (fun x : ℝ => (1 : ℝ) * x) = id := by ext x; simp
              rw [this]; exact MeasurableEmbedding.id
            · have : (fun x : ℝ => (-1 : ℝ) * x) = ⇑(MeasurableEquiv.neg ℝ) := by ext x; simp
              rw [this]; exact (MeasurableEquiv.neg ℝ).measurableEmbedding
          exact ((hmp.integrableOn_comp_preimage
            ((hemb1 s₁ h1').prodMap (hemb1 s₂ h2'))).mpr hkc).mono_set
            fun q hq => he ⟨q, hq, rfl⟩
        · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc), hne_ae]
            with q hq he
          simp only [k, abs_mul, h1, h2, one_mul]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (abs_pos.mpr (sub_ne_zero.mpr he)) ?_ (by norm_num))
            (mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _)
              (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _))
          rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl <;>
            rcases eq_or_eq_neg_of_abs_eq h2 with rfl | rfl <;>
            simp only [one_mul, neg_one_mul]
          · exact le_rfl
          · rw [sub_neg_eq_add, abs_of_pos (add_pos hq.1.1 hq.2.1)]
            exact abs_le.mpr ⟨by linarith [hq.1.1, hq.2.1], by linarith [hq.1.1, hq.2.1]⟩
          · rw [show -q.1 - q.2 = -(q.1 + q.2) by ring, abs_neg, abs_of_pos (add_pos hq.1.1 hq.2.1)]
            exact abs_le.mpr ⟨by linarith [hq.1.1, hq.2.1], by linarith [hq.1.1, hq.2.1]⟩
          · rw [show -q.1 - -q.2 = -(q.1 - q.2) by ring, abs_neg]
      have hsh : ∫ q in Q01, spikeFn η q.1 * spikeFn η q.2 * |q.1 - q.2| ^ (-(1 / 2 : ℝ)) ≤
          ∫ q in Icc (-1) 1 ×ˢ Icc (-1) 1, k q.1 q.2 := by
        have hmp : MeasurePreserving (fun q : ℝ × ℝ => (q.1 - 1 / 2, q.2 - 1 / 2)) :=
          (Measure.volume_eq_prod ℝ ℝ).symm ▸ (measurePreserving_sub_right volume (1 / 2)).prod
            (measurePreserving_sub_right volume (1 / 2))
        have hsub : Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆
            Icc (-1) 1 ×ˢ Icc (-1) 1 :=
          fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
            ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
        have hpre : (fun q : ℝ × ℝ => (q.1 - 1 / 2, q.2 - 1 / 2)) '' Q01 =
            Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
          ext p; simp only [mem_image, Q01, I01, mem_prod, mem_Icc, Prod.ext_iff]
          exact ⟨fun ⟨q, hq, e1, e2⟩ => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
              ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩,
            fun hp => ⟨(p.1 + 1 / 2, p.2 + 1 / 2),
              ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
               ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩, by ring, by ring⟩⟩
        have heq : ∫ q in Q01, spikeFn η q.1 * spikeFn η q.2 * |q.1 - q.2| ^ (-(1 / 2 : ℝ)) =
            ∫ p in Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2), k p.1 p.2 := by
          have hemb : MeasurableEmbedding (fun q : ℝ × ℝ => (q.1 - 1 / 2, q.2 - 1 / 2)) := by
            have he1 : MeasurableEmbedding (fun x : ℝ => x - 1 / 2) := by
              have : (fun x : ℝ => x - 1 / 2) = ⇑(MeasurableEquiv.addRight (-(1 / 2 : ℝ))) := by
                ext x; simp [sub_eq_add_neg]
              rw [this]; exact (MeasurableEquiv.addRight (-(1 / 2 : ℝ))).measurableEmbedding
            exact he1.prodMap he1
          rw [← hpre, MeasurePreserving.setIntegral_image_emb hmp hemb (fun p : ℝ × ℝ =>
            k p.1 p.2) Q01]
          exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ => by
            simp [k, spikeFn]
        rw [heq]
        exact setIntegral_mono_set hkc (Eventually.of_forall fun q =>
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _)
          (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _)) (Real.rpow_nonneg
          (abs_nonneg _) _))
          (Eventually.of_forall hsub)
      refine hsh.trans ?_
      have hsplit1 : ∀ a : ℝ → ℝ, IntegrableOn a (Icc (-1) 1) →
          ∫ x in Icc (-1 : ℝ) 1, a x = (∫ x in Ioc 0 1, a x) + ∫ x in Ioc 0 1, a (-x) := fun a ha =>
            by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
          ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
              (ha.mono_set fun x hx => ⟨hx.1.le, hx.2.trans zero_le_one⟩))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
              (ha.mono_set fun x hx => ⟨by linarith [hx.1], hx.2⟩)),
          add_comm, intervalIntegral.integral_of_le zero_le_one]
        congr 1
        have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) a
        simpa [neg_zero, intervalIntegral.integral_of_le zero_le_one] using this.symm
      have h4 : ∫ p in Icc (-1) 1 ×ˢ Icc (-1) 1, k p.1 p.2 =
          (∫ q in Ioc 0 1 ×ˢ Ioc 0 1, k (1 * q.1) (1 * q.2)) +
          (∫ q in Ioc 0 1 ×ˢ Ioc 0 1, k (1 * q.1) (-1 * q.2)) +
          (∫ q in Ioc 0 1 ×ˢ Ioc 0 1, k (-1 * q.1) (1 * q.2)) +
          (∫ q in Ioc 0 1 ×ˢ Ioc 0 1, k (-1 * q.1) (-1 * q.2)) := by
        have hkc' : Integrable (fun p : ℝ × ℝ => k p.1 p.2)
            ((volume.restrict (Icc (-1) 1)).prod (volume.restrict (Icc (-1) 1))) := by
          rwa [← restrict_prod]
        rw [restrict_prod, integral_prod _ hkc', hsplit1 _ hkc'.integral_prod_left]
        have hev_s : ∀ s₁ : ℝ, s₁ = 1 ∨ s₁ = -1 →
            ∫ u in Ioc (0 : ℝ) 1, (∫ v in Icc (-1 : ℝ) 1, k (s₁ * u) v) =
              (∫ q in Ioc 0 1 ×ˢ Ioc 0 1, k (s₁ * q.1) (1 * q.2)) +
              ∫ q in Ioc 0 1 ×ˢ Ioc 0 1, k (s₁ * q.1) (-1 * q.2) := fun s₁ hs₁ => by
          have hi_s : ∀ s₂ : ℝ, s₂ = 1 ∨ s₂ = -1 →
              Integrable (fun q : ℝ × ℝ => k (s₁ * q.1) (s₂ * q.2))
                ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := fun s₂ hs₂ => by
            rw [← restrict_prod]
            have hmp1 : ∀ s : ℝ, s = 1 ∨ s = -1 →
                MeasurePreserving (fun x : ℝ => s * x) volume volume := fun s hs => by
              rcases hs with rfl | rfl
              · have e : (fun x : ℝ => (1 : ℝ) * x) = id := by ext x; simp
                rw [e]; exact MeasurePreserving.id volume
              · simpa only [neg_one_mul] using Measure.measurePreserving_neg (volume : Measure ℝ)
            have hemb1 : ∀ s : ℝ, s = 1 ∨ s = -1 →
                MeasurableEmbedding (fun x : ℝ => s * x) := fun s hs => by
              rcases hs with rfl | rfl
              · have e : (fun x : ℝ => (1 : ℝ) * x) = id := by ext x; simp
                rw [e]; exact MeasurableEmbedding.id
              · have e : (fun x : ℝ => (-1 : ℝ) * x) = ⇑(MeasurableEquiv.neg ℝ) := by ext x; simp
                rw [e]; exact (MeasurableEquiv.neg ℝ).measurableEmbedding
            have hmp : MeasurePreserving (fun q : ℝ × ℝ => (s₁ * q.1, s₂ * q.2)) volume volume := by
              rw [Measure.volume_eq_prod ℝ ℝ]; exact (hmp1 s₁ hs₁).prod (hmp1 s₂ hs₂)
            exact ((hmp.integrableOn_comp_preimage
              ((hemb1 s₁ hs₁).prodMap (hemb1 s₂ hs₂))).mpr hkc).mono_set fun q hq => by
              rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
                exact ⟨⟨by linarith [hq.1.1, hq.1.2], by linarith [hq.1.1, hq.1.2]⟩,
                  ⟨by linarith [hq.2.1, hq.2.2], by linarith [hq.2.1, hq.2.2]⟩⟩
          rw [restrict_prod, integral_prod _ (hi_s 1 (.inl rfl)),
            integral_prod _ (hi_s (-1) (.inr rfl)),
            ← integral_add (hi_s 1 (.inl rfl)).integral_prod_left
              (hi_s (-1) (.inr rfl)).integral_prod_left]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu0
          have hu : s₁ * u ∈ Icc (-1 : ℝ) 1 := by
            rcases hs₁ with rfl | rfl <;>
              exact ⟨by linarith [hu0.1, hu0.2], by linarith [hu0.1, hu0.2]⟩
          have hku : IntegrableOn (k (s₁ * u)) (Icc (-1) 1) := by
            have h1 : Continuous (fun v : ℝ => (max |v| η) ^ (-(5 / 8 : ℝ))) :=
              Continuous.rpow_const (continuous_abs.sup continuous_const)
                fun _ => Or.inl (lt_of_lt_of_le hη (le_max_right _ _)).ne'
            have hl : IntegrableOn (fun v : ℝ =>
              (s₁ * u - v) ^ (-(1 / 2 : ℝ))) (Icc (-1) (s₁ * u)) :=
              (integrableOn_rpow_sub_left (s₁ * u) (s₁ * u + 1) (by linarith [hu.1])).mono_set
                fun v hv => ⟨by linarith [hv.1], hv.2⟩
            have hr : IntegrableOn (fun v : ℝ => (v - s₁ * u) ^ (-(1 / 2 : ℝ))) (Icc (s₁ * u) 1) :=
              (integrableOn_rpow_sub_right (s₁ * u) (1 - s₁ * u) (by linarith [hu.2])).mono_set
                fun v hv => ⟨hv.1, by linarith [hv.2]⟩
            have hk1 : IntegrableOn (fun v : ℝ => |s₁ * u - v| ^ (-(1 / 2 : ℝ))) (Icc (-1) 1) :=
              (Icc_union_Icc_eq_Icc hu.1 hu.2) ▸
                (IntegrableOn.congr_fun hl (fun v hv => congrArg (· ^ (-(1 / 2 : ℝ)))
                    (abs_of_nonneg (sub_nonneg.mpr hv.2)).symm) measurableSet_Icc).union
                (IntegrableOn.congr_fun hr (fun v hv => congrArg (· ^ (-(1 / 2 : ℝ)))
                    ((abs_sub_comm _ _).trans (abs_of_nonneg (sub_nonneg.mpr hv.1))).symm)
                  measurableSet_Icc)
            obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b :=
              1)).exists_bound_of_continuousOn h1.continuousOn
            exact (hk1.const_mul ((max |s₁ * u| η) ^ (-(5 / 8 : ℝ)) * C)).mono'
              ((continuous_const.mul h1).aestronglyMeasurable.mul hk1.1)
              (by filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
                  dsimp only [k]
                  rw [norm_mul, norm_mul,
                    Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le
                      _),
                    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hC v hv)
                      (Real.rpow_nonneg (lt_of_lt_of_le hη (le_max_right _ _)).le _))
                    (Real.rpow_nonneg (abs_nonneg _) _))
          simpa [one_mul, neg_one_mul] using hsplit1 (k (s₁ * u)) hku
        have h1e' : ∫ u in Ioc (0 : ℝ) 1, ∫ v in Icc (-1 : ℝ) 1, k u v =
            (∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, k (1 * q.1) (1 * q.2)) +
            ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, k (1 * q.1) (-1 * q.2) := by
          simpa only [one_mul] using hev_s 1 (.inl rfl)
        have h2e' : ∫ u in Ioc (0 : ℝ) 1, ∫ v in Icc (-1 : ℝ) 1, k (-u) v =
            (∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, k (-1 * q.1) (1 * q.2)) +
            ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, k (-1 * q.1) (-1 * q.2) := by
          simpa only [neg_one_mul] using hev_s (-1) (.inr rfl)
        rw [h1e', h2e']; ring
      rw [h4]
      linarith [hquad 1 1 (by simp) (by simp), hquad 1 (-1) (by simp) (by simp),
        hquad (-1) 1 (by simp) (by simp), hquad (-1) (-1) (by simp) (by simp)]
    have hrew : phiInner H0 1 (spikeFn η) (spikeFn η) =
        (3 / 8 : ℝ) * ∫ q in Q01, spikeFn η q.1 * spikeFn η q.2 * |q.1 - q.2| ^ (-(1 / 2 : ℝ)) := by
      rw [phiInner, ← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q _ => by
        rw [phiKernel_H0]; ring
    linarith
  have hlb : 3 * η ^ (-(1 / 8 : ℝ)) - 6 ≤ ell (spikeFn η) := by
    have hsub : Icc (1 / 2 + η) (3 / 4) ⊆ I01 :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hle1 : ∫ s in Icc (1 / 2 + η) (3 / 4),
        (3 / 8 : ℝ) * (s - 1 / 2) ^ (-(9 / 8 : ℝ)) ≤ ell (spikeFn η) := by
      refine (setIntegral_congr_fun measurableSet_Icc fun s hs => ?_).trans_le
        (setIntegral_mono_set (phiOp_integrable hsc half_mem_I01)
          (Eventually.of_forall fun s => mul_nonneg (hnn s) (phiKernel_nonneg _ s))
          (Eventually.of_forall hsub))
      have hsp : η ≤ s - 1 / 2 := by linarith [hs.1]
      rw [spikeFn, phiKernel_H0, abs_sub_comm (1 / 2 : ℝ) s, abs_of_pos (lt_of_lt_of_le hη hsp),
        max_eq_left hsp, ← mul_assoc, mul_comm _ (3 / 8 : ℝ), mul_assoc,
        ← Real.rpow_add (lt_of_lt_of_le hη hsp)]; norm_num
    have hev : ∫ s in Icc (1 / 2 + η) (3 / 4), (3 / 8 : ℝ) * (s - 1 / 2) ^ (-(9 / 8 : ℝ)) =
        3 * (η ^ (-(1 / 8 : ℝ)) - (1 / 4 : ℝ) ^ (-(1 / 8 : ℝ))) := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (-(9 / 8 : ℝ))) (1 / 2),
        add_sub_cancel_left, show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
        integral_rpow (Or.inr ⟨by norm_num, fun h => by
          rw [uIcc_of_le hη4.le] at h; linarith [h.1]⟩),
        show -(9 / 8 : ℝ) + 1 = -(1 / 8 : ℝ) by norm_num]; ring
    have hc4 : (1 / 4 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤
        1 / 2)).trans
        (by rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num)
    linarith
  exact ⟨hub, hlb⟩

private lemma onb_pythagoras {u : ℕ → ℝ → ℝ} (K : ℕ)
    (hu : ∀ k < K, InHPhi H0 1 (u k))
    (horth : ∀ j < K, ∀ k < K, phiInner H0 1 (u j) (u k) = if j = k then 1 else 0)
    {g : ℝ → ℝ} (hg : InHPhi H0 1 g) :
    let gK : ℝ → ℝ := fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (u k) * u k s
    InHPhi H0 1 gK ∧
      (∀ j < K, phiInner H0 1 gK (u j) = phiInner H0 1 g (u j)) ∧
      (∀ j < K, phiInner H0 1 (g - gK) (u j) = 0) ∧
      phiInner H0 1 gK gK = ∑ k ∈ Finset.range K, (phiInner H0 1 g (u k)) ^ 2 ∧
      phiInner H0 1 (g - gK) (g - gK) =
        phiInner H0 1 g g - ∑ k ∈ Finset.range K, (phiInner H0 1 g (u k)) ^ 2 ∧
      (∀ c : ℕ → ℝ, phiInner H0 1 (g - gK) (g - gK) ≤
        phiInner H0 1 (g - fun s => ∑ k ∈ Finset.range K, c k * u k s)
          (g - fun s => ∑ k ∈ Finset.range K, c k * u k s)) := by
  intro gK
  have hgK : InHPhi H0 1 gK :=
    inHPhi_sum (Finset.range K) fun k hk => inHPhi_smul _ (hu k (Finset.mem_range.mp hk))
  have hproj : ∀ j < K, phiInner H0 1 gK (u j) = phiInner H0 1 g (u j) := fun j hj => by
    rw [phiInner_sum_left (Finset.range K) (fun k hk =>
      inHPhi_smul _ (hu k (Finset.mem_range.mp hk))) (hu j hj)]
    simp_rw [phiInner_smul_left]
    rw [Finset.sum_congr rfl fun k hk => by rw [horth k (Finset.mem_range.mp hk) j hj]]
    simp [hj]
  have hrem : ∀ j < K, phiInner H0 1 (g - gK) (u j) = 0 := fun j hj => by
    rw [phiInner_sub_left hg hgK (hu j hj), hproj j hj, sub_self]
  have hnorm : phiInner H0 1 gK gK = ∑ k ∈ Finset.range K, (phiInner H0 1 g (u k)) ^ 2 := by
    rw [phiInner_comm,
      phiInner_sum_left (Finset.range K) (fun k hk =>
        inHPhi_smul _ (hu k (Finset.mem_range.mp hk))) hgK]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [phiInner_smul_left, phiInner_comm _ gK, hproj k (Finset.mem_range.mp hk), sq]
  have hcross : phiInner H0 1 g gK = ∑ k ∈ Finset.range K, (phiInner H0 1 g (u k)) ^ 2 := by
    rw [phiInner_comm,
      phiInner_sum_left (Finset.range K) (fun k hk =>
        inHPhi_smul _ (hu k (Finset.mem_range.mp hk))) hg]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [phiInner_smul_left, phiInner_comm (u k) g, sq]
  have hdiff : phiInner H0 1 (g - gK) (g - gK) =
      phiInner H0 1 g g - ∑ k ∈ Finset.range K, (phiInner H0 1 g (u k)) ^ 2 := by
    rw [phiInner_self_sub hg hgK, hcross, hnorm]; ring
  refine ⟨hgK, hproj, hrem, hnorm, hdiff, fun c => ?_⟩
  let d : ℝ → ℝ := fun s => ∑ k ∈ Finset.range K, (phiInner H0 1 g (u k) - c k) * u k s
  have hd : InHPhi H0 1 d :=
    inHPhi_sum (Finset.range K) fun k hk => inHPhi_smul _ (hu k (Finset.mem_range.mp hk))
  have horthd : phiInner H0 1 (g - gK) d = 0 := by
    rw [phiInner_comm, phiInner_sum_left (Finset.range K)
      (fun k hk => inHPhi_smul _ (hu k (Finset.mem_range.mp hk))) (inHPhi_sub hg hgK)]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [phiInner_smul_left, phiInner_comm (u k) (g - gK), hrem k (Finset.mem_range.mp hk), mul_zero]
  have heq : (g - fun s => ∑ k ∈ Finset.range K, c k * u k s) = (g - gK) + d := by
    ext s; simp only [Pi.sub_apply, Pi.add_apply, gK, d, sub_mul, Finset.sum_sub_distrib]; ring
  rw [heq, phiInner_self_add (inHPhi_sub hg hgK) hd, horthd, mul_zero, add_zero]
  exact le_add_of_nonneg_right (phiInner_self_nonneg hd)

private lemma monomials_not_in_lt_span (K : ℕ) (u : Fin K → ℝ → ℝ) :
    ∃ d ≤ K, ¬ ∃ c : Fin K → ℝ, ∀ s ∈ I01, s ^ d = ∑ i : Fin K, c i * u i s := by
  by_contra hall; push Not at hall
  choose c hc using fun d : Fin (K + 1) => hall d.1 (Nat.lt_succ_iff.mp d.2)
  let L : (Fin (K + 1) → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
    { toFun := fun a i => ∑ d : Fin (K + 1), a d * c d i
      map_add' := fun a b => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by ext i; simp [mul_assoc, Finset.mul_sum] }
  have hnt : ∃ a : Fin (K + 1) → ℝ, a ≠ 0 ∧ L a = 0 := by
    by_contra h0; push Not at h0
    have hinj : Function.Injective L := fun a b hab =>
      sub_eq_zero.mp (by_contra fun hne => h0 (a - b) hne (by rw [map_sub, hab, sub_self]))
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp at this
  obtain ⟨a, hane, hLa⟩ := hnt
  let P : Polynomial ℝ := ∑ d : Fin (K + 1), Polynomial.C (a d) * Polynomial.X ^ d.1
  have hPne : P ≠ 0 := by
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hane
    intro h0
    have hcd := congrArg (fun q : Polynomial ℝ => q.coeff d.1) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcd
    rw [Finset.sum_eq_single d (fun b _ hb => if_neg (Fin.val_ne_of_ne hb.symm))
      (fun h => (h (Finset.mem_univ d)).elim), if_pos rfl] at hcd
    exact hd hcd
  have hPeval : ∀ s ∈ I01, P.eval s = 0 := fun s hs => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    calc ∑ d : Fin (K + 1), a d * s ^ d.1
        = ∑ d : Fin (K + 1), a d * ∑ i : Fin K, c d i * u i s :=
          Finset.sum_congr rfl fun d _ => by rw [hc d s hs]
      _ = ∑ i : Fin K, (L a i) * u i s := by
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = 0 := by simp [hLa]
  have hfin : (I01 : Set ℝ).Finite :=
    (P.roots.toFinset.finite_toSet).subset fun s hs =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hPeval s hs))
  exact Set.Icc_infinite (zero_lt_one' ℝ) hfin

private lemma exists_gs_onb :
    ∃ gs : ℕ → ℝ → ℝ,
      (∀ k, InHPhi H0 1 (gs k) ∧ ContinuousOn (gs k) I01) ∧
      (∀ j k, phiInner H0 1 (gs j) (gs k) = if j = k then 1 else 0) ∧
      (∀ g, InHPhi H0 1 g →
        Tendsto (fun K => phiInner H0 1 (g - fun s => ∑ k ∈ Finset.range K,
          phiInner H0 1 g (gs k) * gs k s)
          (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (gs k) * gs k s)) atTop (𝓝 0)) ∧
      (∀ g, InHPhi H0 1 g →
        HasSum (fun k => (phiInner H0 1 g (gs k)) ^ 2) (phiInner H0 1 g g)) ∧
      ¬ Summable (fun k => (ell (gs k)) ^ 2) := by
  classical
  obtain ⟨p, hpc, hpmon, hpdense⟩ := exists_countable_dense_inHPhi
  let v : ℕ → ℝ → ℝ := fun n =>
    if n % 2 = 0 then p (n / 2) else spikeFn (1 / ((n / 2 : ℕ) + 5 : ℝ))
  have hvc : ∀ n, ContinuousOn (v n) I01 := fun n => by
    dsimp only [v]; split_ifs
    · exact hpc _
    · exact (spikeFn_continuous (by positivity)).continuousOn
  have hvi : ∀ n, InHPhi H0 1 (v n) := fun n => inHPhi_of_continuousOn (hvc n)
  let step : ∀ (K : ℕ) (up : {u : Fin K → ℝ → ℝ //
      (∀ i, ContinuousOn (u i) I01) ∧
      (∀ i j, phiInner H0 1 (u i) (u j) = if i = j then 1 else 0)}),
      {w : ℝ → ℝ // ContinuousOn w I01 ∧ phiInner H0 1 w w = 1 ∧
        (∀ i : Fin K, phiInner H0 1 w (up.1 i) = 0) ∧
        ∃ n, (∀ m < n, ∃ c : Fin K → ℝ, ∀ s ∈ I01, v m s = ∑ i : Fin K, c i * up.1 i s) ∧
          ∃ c : Fin (K + 1) → ℝ, 0 < c (Fin.last K) ∧ ∀ s ∈ I01,
            v n s = (∑ i : Fin K, c i.castSucc * up.1 i s) + c (Fin.last K) * w s} :=
    fun K ⟨u, huc, huo⟩ => by
      have hex : ∃ n : ℕ, ¬ ∀ s ∈ I01,
          v n s - (∑ i : Fin K, phiInner H0 1 (v n) (u i) * u i s) = 0 := by
        obtain ⟨d, _, hnd⟩ := monomials_not_in_lt_span K u
        obtain ⟨m, hm⟩ := hpmon d
        refine ⟨2 * m, fun hz => hnd ⟨fun i => phiInner H0 1 (v (2 * m)) (u i), fun s hs => ?_⟩⟩
        have hvm : v (2 * m) s = s ^ d := by simp [v, hm s hs]
        linarith [hz s hs]
      let n := Nat.find hex
      have hn : ¬ ∀ s ∈ I01, v n s - (∑ i : Fin K, phiInner H0 1 (v n) (u i) * u i s) = 0 :=
        Nat.find_spec hex
      have hlt : ∀ m < n, ∃ c : Fin K → ℝ, ∀ s ∈ I01, v m s = ∑ i : Fin K, c i * u i s :=
        fun m hm => ⟨fun i => phiInner H0 1 (v m) (u i), fun s hs => by
          have := not_not.mp (Nat.find_min hex hm) s hs; linarith⟩
      let r : ℝ → ℝ := fun s => v n s - ∑ i : Fin K, phiInner H0 1 (v n) (u i) * u i s
      have hrc : ContinuousOn r I01 := (hvc n).sub
        (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_const.mul (huc i))
      have hri : InHPhi H0 1 r := inHPhi_of_continuousOn hrc
      have hrp : 0 < phiInner H0 1 r r :=
        lt_of_le_of_ne (phiInner_self_nonneg hri)
          (Ne.symm fun h0 => hn (continuousOn_zero_of_phiInner_zero hrc hri h0))
      let a : ℝ := Real.sqrt (phiInner H0 1 r r)
      have hap : 0 < a := Real.sqrt_pos.mpr hrp
      let w : ℝ → ℝ := fun s => a⁻¹ * r s
      have hwc : ContinuousOn w I01 := continuousOn_const.mul hrc
      have hwn : phiInner H0 1 w w = 1 := by
        rw [phiInner_smul_left, phiInner_smul_right, ← mul_assoc, ← mul_inv, ← sq,
          Real.sq_sqrt hrp.le, inv_mul_cancel₀ hrp.ne']
      have hwo : ∀ i : Fin K, phiInner H0 1 w (u i) = 0 := fun i => by
        rw [phiInner_smul_left]
        have hrsub : r = v n - fun s => ∑ j : Fin K, phiInner H0 1 (v n) (u j) * u j s := rfl
        rw [hrsub, phiInner_sub_left (hvi n)
          (inHPhi_sum Finset.univ fun j _ => inHPhi_smul _ (inHPhi_of_continuousOn (huc j)))
          (inHPhi_of_continuousOn (huc i)),
          phiInner_sum_left Finset.univ
            (fun j _ => inHPhi_smul _ (inHPhi_of_continuousOn (huc j)))
            (inHPhi_of_continuousOn (huc i))]
        simp_rw [phiInner_smul_left, huo _ i]
        simp
      refine ⟨w, hwc, hwn, hwo, n, hlt,
        Fin.snoc (fun i => phiInner H0 1 (v n) (u i)) a,
        by simpa only [Fin.snoc_last] using hap, fun s _ => ?_⟩
      simp only [Fin.snoc_castSucc, Fin.snoc_last, w, r]
      rw [← mul_assoc, mul_inv_cancel₀ hap.ne', one_mul]; ring
  let fam : ∀ K : ℕ, {u : Fin K → ℝ → ℝ //
      (∀ i, ContinuousOn (u i) I01) ∧
      (∀ i j, phiInner H0 1 (u i) (u j) = if i = j then 1 else 0)} :=
    Nat.rec ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩ fun K prev =>
      let nxt := step K prev
      ⟨Fin.snoc prev.1 nxt.1,
        Fin.lastCases (by simpa only [Fin.snoc_last] using nxt.2.1)
          (fun i => by simpa only [Fin.snoc_castSucc] using prev.2.1 i),
        Fin.lastCases
          (Fin.lastCases (by simp only [Fin.snoc_last, ↓reduceIte, nxt.2.2.1]) fun j => by
            simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j).symm,
              ↓reduceIte, nxt.2.2.2.1 j])
          fun i => Fin.lastCases (by
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last i, ↓reduceIte]
            rw [phiInner_comm]; exact nxt.2.2.2.1 i)
            fun j => by
              simp only [Fin.snoc_castSucc, Fin.castSucc_inj]; exact prev.2.2 i j⟩
  have hprefix : ∀ (j K : ℕ) (h : j < K), (fam K).1 ⟨j, h⟩ = (fam (j + 1)).1 (Fin.last j) := by
    intro j K h
    induction K with
    | zero => omega
    | succ K ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hlt
      · rfl
      · change Fin.snoc (α := fun _ => ℝ → ℝ) (fam K).1 (step K (fam K)).1 (Fin.castSucc ⟨j,
          hlt⟩) = _
        rw [Fin.snoc_castSucc]; exact ih hlt
  let gs : ℕ → ℝ → ℝ := fun k => (fam (k + 1)).1 (Fin.last k)
  have hgsc : ∀ k, ContinuousOn (gs k) I01 := fun k => (fam (k + 1)).2.1 (Fin.last k)
  have hgsi : ∀ k, InHPhi H0 1 (gs k) := fun k => inHPhi_of_continuousOn (hgsc k)
  have hgso : ∀ j k, phiInner H0 1 (gs j) (gs k) = if j = k then 1 else 0 := fun j k => by
    set K := max j k + 1
    have hj : j < K := Nat.lt_succ_of_le (le_max_left j k)
    have hk : k < K := Nat.lt_succ_of_le (le_max_right j k)
    change phiInner H0 1 ((fam (j + 1)).1 (Fin.last j)) ((fam (k + 1)).1 (Fin.last k)) = _
    rw [← hprefix j K hj, ← hprefix k K hk, (fam K).2.2 ⟨j, hj⟩ ⟨k, hk⟩]
    simp [Fin.ext_iff]
  have hvspan : ∀ m : ℕ, ∃ K : ℕ, ∃ c : ℕ → ℝ,
      ∀ s ∈ I01, v m s = ∑ k ∈ Finset.range K, c k * gs k s := by
    let nAt : ℕ → ℕ := fun K => (step K (fam K)).2.2.2.2.choose
    have hlt_span : ∀ m K, m < nAt K →
        ∃ c : ℕ → ℝ, ∀ s ∈ I01, v m s = ∑ k ∈ Finset.range K, c k * gs k s :=
      fun m K hm => by
        obtain ⟨c, hc⟩ := (step K (fam K)).2.2.2.2.choose_spec.1 m hm
        refine ⟨fun k => if hk : k < K then c ⟨k, hk⟩ else 0, fun s hs => ?_⟩
        rw [hc s hs, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [dif_pos i.2]
        change c i * (fam K).1 i s = c i * (fam (i.1 + 1)).1 (Fin.last i.1) s
        rw [hprefix i.1 K i.2]
    have heq_span : ∀ K,
        ∃ c : ℕ → ℝ, ∀ s ∈ I01, v (nAt K) s = ∑ k ∈ Finset.range (K + 1), c k * gs k s :=
      fun K => by
        obtain ⟨c, _, hc⟩ := (step K (fam K)).2.2.2.2.choose_spec.2
        refine ⟨fun k => if hk : k < K + 1 then c ⟨k, hk⟩ else 0, fun s hs => ?_⟩
        rw [hc s hs, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.val_castSucc, dif_pos (Nat.lt_succ_of_lt i.2)]
          change c i.castSucc * (fam K).1 i s = c i.castSucc * (fam (i.1 + 1)).1 (Fin.last i.1) s
          rw [hprefix i.1 K i.2]
        · simp only [Fin.val_last, dif_pos (Nat.lt_succ_self K)]
          have hgsK : gs K = (step K (fam K)).1 := by
            change Fin.snoc (α := fun _ => ℝ → ℝ) (fam K).1 (step K (fam K)).1 (Fin.last K) = _
            exact Fin.snoc_last _ _
          rw [hgsK]; rfl
    have hnot_span : ∀ K (c : ℕ → ℝ),
        ¬ ∀ s ∈ I01, v (nAt K) s = ∑ k ∈ Finset.range K, c k * gs k s :=
      fun K c hc => by
        obtain ⟨c2, hc2p, hc2⟩ := (step K (fam K)).2.2.2.2.choose_spec.2
        have hwi : InHPhi H0 1 (step K (fam K)).1 := inHPhi_of_continuousOn (step K (fam K)).2.1
        have hwo : phiInner H0 1 (step K (fam K)).1 (v (nAt K)) = 0 := by
          have he : phiInner H0 1 (step K (fam K)).1 (v (nAt K)) =
              phiInner H0 1 (step K (fam K)).1 (fun s => ∑ k ∈ Finset.range K, c k * gs k s) :=
            setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q hq => by
              rw [hc q.2 hq.2]
          rw [he, phiInner_comm, phiInner_sum_left (Finset.range K)
            (fun k _ => inHPhi_smul _ (hgsi k)) hwi]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkl := Finset.mem_range.mp hk
          have hge : gs k = (fam K).1 ⟨k, hkl⟩ := (hprefix k K hkl).symm
          rw [phiInner_smul_left, phiInner_comm _ (step K (fam K)).1, hge,
            (step K (fam K)).2.2.2.1 ⟨k, hkl⟩, mul_zero]
        have hwn : phiInner H0 1 (step K (fam K)).1 (v (nAt K)) = c2 (Fin.last K) := by
          have he : phiInner H0 1 (step K (fam K)).1 (v (nAt K)) =
              phiInner H0 1 (step K (fam K)).1
                ((fun s => ∑ i : Fin K, c2 i.castSucc * (fam K).1 i s) +
                  fun s => c2 (Fin.last K) * (step K (fam K)).1 s) :=
            setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q hq => by
              dsimp only [Pi.add_apply]; rw [hc2 q.2 hq.2]
          rw [he, phiInner_add_right hwi
            (inHPhi_sum Finset.univ fun i _ =>
              inHPhi_smul _ (inHPhi_of_continuousOn ((fam K).2.1 i)))
            (inHPhi_smul _ hwi),
            phiInner_smul_right, (step K (fam K)).2.2.1, mul_one, phiInner_comm,
            phiInner_sum_left Finset.univ
              (fun i _ => inHPhi_smul _ (inHPhi_of_continuousOn ((fam K).2.1 i))) hwi]
          have hs0 : ∑ i : Fin K, phiInner H0 1 (fun s => c2 i.castSucc * (fam K).1 i s)
              (step K (fam K)).1 = 0 := Finset.sum_eq_zero fun i _ => by
            rw [phiInner_smul_left, phiInner_comm _ (step K (fam K)).1,
              (step K (fam K)).2.2.2.1 i, mul_zero]
          rw [hs0, zero_add]
        exact hc2p.ne' (hwn.symm.trans hwo)
    have hinj : Function.Injective nAt := fun J K hJK => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨c, hc⟩ := heq_span J
        refine hnot_span K (fun k => if k < J + 1 then c k else 0) fun s hs => ?_
        rw [← hJK, hc s hs]; simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter, show (Finset.range K).filter (· < J + 1) = Finset.range (J + 1) by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      · obtain ⟨c, hc⟩ := heq_span K
        refine hnot_span J (fun k => if k < K + 1 then c k else 0) fun s hs => ?_
        rw [hJK, hc s hs]; simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter, show (Finset.range J).filter (· < K + 1) = Finset.range (K + 1) by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    intro m
    by_contra hno
    have hlt_all : ∀ i : Fin (m + 1), nAt i.1 < m := fun i => by
      rcases lt_trichotomy (nAt i.1) m with h | heq | h
      · exact h
      · exfalso; obtain ⟨c, hc⟩ := heq_span i.1; rw [heq] at hc; exact hno ⟨i.1 + 1, c, hc⟩
      · exfalso; obtain ⟨c, hc⟩ := hlt_span m i.1 h; exact hno ⟨i.1, c, hc⟩
    let f : Fin (m + 1) → Fin m := fun i => ⟨nAt i.1, hlt_all i⟩
    have hfinj : Function.Injective f := fun i j h => Fin.ext (hinj (congrArg Fin.val h))
    exact (Nat.not_succ_le_self m) (by simpa using Fintype.card_le_of_injective f hfinj)
  have hv_zero : ∀ m : ℕ, ∃ K₀ : ℕ, ∀ K ≥ K₀,
      phiInner H0 1 (v m - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (v m) (gs k) * gs k s)
        (v m - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (v m) (gs k) * gs k s) = 0 := fun m =>
          by
    obtain ⟨K₀, c, hc⟩ := hvspan m
    refine ⟨K₀, fun K hK => le_antisymm ?_ (phiInner_self_nonneg
      (inHPhi_sub (hvi m) (inHPhi_sum (Finset.range K) fun k _ => inHPhi_smul _ (hgsi k))))⟩
    let c' : ℕ → ℝ := fun k => if k < K₀ then c k else 0
    have hpy := (onb_pythagoras K (fun k _ => hgsi k) (fun j _ k _ =>
      hgso j k) (hvi m)).2.2.2.2.2 c'
    refine hpy.trans_eq ?_
    have h0 : ∀ s ∈ I01, (v m - fun s => ∑ k ∈ Finset.range K, c' k * gs k s) s = 0 := fun s hs =>
      by
      dsimp only [Pi.sub_apply, c']
      simp_rw [ite_mul, zero_mul]
      rw [hc s hs, ← Finset.sum_filter,
        show (Finset.range K).filter (· < K₀) = Finset.range K₀ by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega, sub_self]
    rw [phiInner]
    exact setIntegral_eq_zero_of_forall_eq_zero fun q hq => by simp [h0 q.1 hq.1]
  have hcomp : ∀ g, InHPhi H0 1 g →
      Tendsto (fun K => phiInner H0 1
        (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (gs k) * gs k s)
        (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (gs k) * gs k s)) atTop (𝓝 0) :=
    fun g hg => by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := hpdense g hg (ε / 2) (half_pos hε)
      have hvm : p m = v (2 * m) := by
        dsimp only [v]; rw [if_pos (Nat.mul_mod_right 2 m), Nat.mul_div_right m zero_lt_two]
      obtain ⟨K₀, hK₀⟩ := hv_zero (2 * m)
      refine ⟨K₀, fun K hK => ?_⟩
      have hpy_g := onb_pythagoras K (fun k _ => hgsi k) (fun j _ k _ => hgso j k) hg
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (phiInner_self_nonneg (inHPhi_sub hg hpy_g.1))]
      have hle := hpy_g.2.2.2.2.2 (fun k => phiInner H0 1 (v (2 * m)) (gs k))
      have heq : (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (v (2 * m)) (gs k) * gs k s) =
          (g - v (2 * m)) +
            (v (2 * m) - fun s => ∑ k ∈ Finset.range K,
              phiInner H0 1 (v (2 * m)) (gs k) * gs k s) := by
        ext s; simp
      have hsub := phiInner_self_add_le (inHPhi_sub hg (hvi (2 * m)))
        (inHPhi_sub (hvi (2 * m))
          (inHPhi_sum (Finset.range K)
            (f := fun k s => phiInner H0 1 (v (2 * m)) (gs k) * gs k s)
            fun k _ => inHPhi_smul _ (hgsi k)))
      rw [← heq, hK₀ K hK, mul_zero, add_zero] at hsub
      have htot := hle.trans hsub
      rw [← hvm] at htot
      linarith
  have hpars : ∀ g, InHPhi H0 1 g →
      HasSum (fun k => (phiInner H0 1 g (gs k)) ^ 2) (phiInner H0 1 g g) := fun g hg => by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => sq_nonneg _]
    have hc := hcomp g hg
    have heq : (fun K => ∑ k ∈ Finset.range K, (phiInner H0 1 g (gs k)) ^ 2) =
        fun K => phiInner H0 1 g g - phiInner H0 1
          (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (gs k) * gs k s)
          (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (gs k) * gs k s) := by
      ext K
      rw [(onb_pythagoras K (fun k _ => hgsi k) (fun j _ k _ => hgso j k) hg).2.2.2.2.1]; ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := phiInner H0 1 g g)).sub hc
  have hnsum : ¬ Summable (fun k => (ell (gs k)) ^ 2) := fun hsum => by
    set S : ℝ := ∑' k, (ell (gs k)) ^ 2
    have hSnn : 0 ≤ S := tsum_nonneg fun _ => sq_nonneg _
    have hbound : ∀ m : ℕ, (ell (spikeFn (1 / ((m : ℝ) + 5)))) ^ 2 ≤ 96 * S := fun m => by
      have hsp : spikeFn (1 / ((m : ℝ) + 5)) = v (2 * m + 1) := by
        have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * m + 1) / 2 = m := by omega
        dsimp only [v]; rw [if_neg h1, h2]
      obtain ⟨K, hK⟩ := hv_zero (2 * m + 1)
      let gK : ℝ → ℝ := fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (v (2 * m + 1)) (gs k) * gs k s
      have hgKc : ContinuousOn gK I01 :=
        continuousOn_finsetSum (Finset.range K) fun k _ => continuousOn_const.mul (hgsc k)
      have heq_on : ∀ s ∈ I01, v (2 * m + 1) s = gK s := fun s hs =>
        sub_eq_zero.mp (continuousOn_zero_of_phiInner_zero ((hvc _).sub hgKc)
          (inHPhi_sub (hvi _) (inHPhi_of_continuousOn hgKc)) (hK K le_rfl) s hs)
      have hell : ell (v (2 * m + 1)) =
          ∑ k ∈ Finset.range K, phiInner H0 1 (v (2 * m + 1)) (gs k) * ell (gs k) := by
        have : ell (v (2 * m + 1)) = ell gK :=
          setIntegral_congr_fun measurableSet_Icc fun s hs => by rw [heq_on s hs]
        rw [this]; dsimp only [gK]
        rw [ell_sum (Finset.range K)
          (f := fun k s => phiInner H0 1 (v (2 * m + 1)) (gs k) * gs k s)
          fun k _ => continuousOn_const.mul (hgsc k)]
        exact Finset.sum_congr rfl fun k _ => ell_smul _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
        (fun k => phiInner H0 1 (v (2 * m + 1)) (gs k)) (fun k => ell (gs k))
      have hbess : ∑ k ∈ Finset.range K, (phiInner H0 1 (v (2 * m + 1)) (gs k)) ^ 2 ≤ 96 := by
        have hd := (onb_pythagoras K (fun k _ => hgsi k) (fun j _ k _ => hgso j k)
          (hvi (2 * m + 1))).2.2.2.2.1
        have hnn :=
          phiInner_self_nonneg (inHPhi_sub (hvi (2 * m + 1)) (inHPhi_of_continuousOn hgKc))
        have hsb := (spikeFn_bounds (η := 1 / ((m : ℝ) + 5)) (by positivity)
          (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)).1
        rw [hsp] at hsb; linarith
      have hleS : ∑ k ∈ Finset.range K, (ell (gs k)) ^ 2 ≤ S :=
        hsum.sum_le_tsum (Finset.range K) fun _ _ => sq_nonneg _
      rw [hsp, hell]
      exact hcs.trans (mul_le_mul hbess hleS (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by norm_num))
    set B : ℝ := max 1 ((Real.sqrt (96 * S) + 7) / 3)
    have hBp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨m, hm⟩ := exists_nat_gt (B ^ 8)
    have hη : 0 < (1 / ((m : ℝ) + 5)) := by positivity
    have hη4 : (1 / ((m : ℝ) + 5)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hlb := (spikeFn_bounds hη hη4).2
    have hpow : B ≤ (1 / ((m : ℝ) + 5)) ^ (-(1 / 8 : ℝ)) := by
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
      have h1 : B ^ 8 ≤ (m : ℝ) + 5 := by linarith
      calc B = (B ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul hBp.le]; norm_num
        _ ≤ ((m : ℝ) + 5) ^ (1 / 8 : ℝ) := by
            rw [Real.rpow_ofNat]
            exact Real.rpow_le_rpow (pow_nonneg hBp.le 8) h1 (by norm_num)
    have hbig : Real.sqrt (96 * S) + 1 ≤ ell (spikeFn (1 / ((m : ℝ) + 5))) := by
      have : (Real.sqrt (96 * S) + 7) / 3 ≤ B := le_max_right _ _
      linarith
    have hsq := hbound m
    have hrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 96) hSnn)
    nlinarith [Real.sqrt_nonneg (96 * S)]
  exact ⟨gs, fun k => ⟨hgsi k, hgsc k⟩, hgso, hcomp, hpars, hnsum⟩

private lemma householder_rows {M : ℕ} (w : Fin (M + 1) → ℝ)
    (hw : ∑ b : Fin (M + 1), (w b) ^ 2 = 1) :
    ∃ O : Fin (M + 1) → Fin (M + 1) → ℝ,
      (∀ b, O 0 b = w b) ∧
      (∀ a₁ a₂, ∑ b : Fin (M + 1), O a₁ b * O a₂ b = if a₁ = a₂ then 1 else 0) ∧
      (∀ a, ∑ b : Fin (M + 1), O a b * w b = if a = 0 then 1 else 0) ∧
      (∀ x : Fin (M + 1) → ℝ,
        ∑ a : Fin (M + 1), (∑ b : Fin (M + 1), O a b * x b) ^ 2 =
          ∑ b : Fin (M + 1), (x b) ^ 2) := by
  let σ : ℝ := if 0 ≤ w 0 then -1 else 1
  have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hwσ : w 0 * σ ≤ 0 := by
    dsimp only [σ]; split_ifs with h
    · linarith
    · linarith
  set d : ℝ := 1 - w 0 * σ
  have hdp : 0 < d := by linarith
  let u : Fin (M + 1) → ℝ := fun i => w i - if i = 0 then σ else 0
  have hu2 : ∑ k : Fin (M + 1), (u k) ^ 2 = 2 * d := by
    have : ∀ k : Fin (M + 1), (u k) ^ 2 =
        (w k) ^ 2 - (if k = 0 then 2 * w 0 * σ - σ ^ 2 else 0) := fun k => by
      dsimp only [u]; split_ifs with hk
      · subst hk; ring
      · ring
    simp only [this, Finset.sum_sub_distrib, hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hσ2]
    dsimp only [d]; ring
  let Q : Fin (M + 1) → Fin (M + 1) → ℝ :=
    fun a b => (if a = b then 1 else 0) - d⁻¹ * u a * u b
  have hQo : ∀ a₁ a₂, ∑ b : Fin (M + 1), Q a₁ b * Q a₂ b = if a₁ = a₂ then 1 else 0 :=
    fun a₁ a₂ => by
      have hexp : ∀ b : Fin (M + 1), Q a₁ b * Q a₂ b =
          (if a₁ = b then if a₂ = b then (1 : ℝ) else 0 else 0) -
          (if a₁ = b then d⁻¹ * u a₂ * u b else 0) -
          (if a₂ = b then d⁻¹ * u a₁ * u b else 0) +
          (d⁻¹ * d⁻¹ * u a₁ * u a₂) * (u b) ^ 2 := fun b => by
        dsimp only [Q]; split_ifs <;> ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hu2]
      have hne : d ≠ 0 := hdp.ne'
      by_cases h : a₁ = a₂
      · subst h; simp only [↓reduceIte]
        calc 1 - d⁻¹ * u a₁ * u a₁ - d⁻¹ * u a₁ * u a₁ + d⁻¹ * d⁻¹ * u a₁ * u a₁ * (2 * d)
            = 1 - 2 * (d⁻¹ * u a₁ * u a₁) + 2 * ((d * d⁻¹) * (d⁻¹ * u a₁ * u a₁)) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hne]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]
        calc 0 - d⁻¹ * u a₂ * u a₁ - d⁻¹ * u a₁ * u a₂ + d⁻¹ * d⁻¹ * u a₁ * u a₂ * (2 * d)
            = -2 * (d⁻¹ * u a₁ * u a₂) + 2 * ((d * d⁻¹) * (d⁻¹ * u a₁ * u a₂)) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hne]; ring
  let sgn : Fin (M + 1) → ℝ := fun a => if a = 0 then σ else 1
  have hsgn2 : ∀ a, (sgn a) ^ 2 = 1 := fun a => by
    dsimp only [sgn]; split_ifs <;> [exact hσ2; norm_num]
  let O : Fin (M + 1) → Fin (M + 1) → ℝ := fun a b => sgn a * Q a b
  have hO0 : ∀ b, O 0 b = w b := fun b => by
    dsimp only [O, sgn, Q, u]; simp only [↓reduceIte]
    have hu0 : σ * (w 0 - σ) = -d := by
      calc σ * (w 0 - σ) = w 0 * σ - σ ^ 2 := by ring
        _ = -d := by rw [hσ2]; dsimp only [d]; ring
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte]
      have hne : d ≠ 0 := hdp.ne'
      calc σ * (1 - d⁻¹ * (w 0 - σ) * (w 0 - σ))
          = σ - d⁻¹ * ((σ * (w 0 - σ)) * (w 0 - σ)) := by ring
        _ = σ - d⁻¹ * (-d * (w 0 - σ)) := by rw [hu0]
        _ = σ + (d * d⁻¹) * (w 0 - σ) := by ring
        _ = w 0 := by rw [mul_inv_cancel₀ hne]; ring
    · rw [if_neg (show (0 : Fin (M + 1)) ≠ b from Ne.symm hb), if_neg hb]
      have hne : d ≠ 0 := hdp.ne'
      calc σ * (0 - d⁻¹ * (w 0 - σ) * (w b - 0))
          = -(σ * (w 0 - σ)) * w b * d⁻¹ := by ring
        _ = w b := by rw [hu0, neg_neg, mul_comm d, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hOo : ∀ a₁ a₂, ∑ b : Fin (M + 1), O a₁ b * O a₂ b = if a₁ = a₂ then 1 else 0 :=
    fun a₁ a₂ => by
      have : (fun b => O a₁ b * O a₂ b) = fun b => (sgn a₁ * sgn a₂) * (Q a₁ b * Q a₂ b) := by
        ext b; dsimp only [O]; ring
      simp_rw [this, ← Finset.mul_sum, hQo]
      split_ifs with h
      · subst h; rw [← sq, hsgn2, mul_one]
      · simp
  have hOw : ∀ a, ∑ b : Fin (M + 1), O a b * w b = if a = 0 then 1 else 0 := fun a => by
    simp_rw [← hO0]; exact hOo a 0
  have hQcol : ∀ b₁ b₂, ∑ a : Fin (M + 1), O a b₁ * O a b₂ = if b₁ = b₂ then 1 else 0 :=
    fun b₁ b₂ => by
      have : ∀ a, O a b₁ * O a b₂ = Q b₁ a * Q b₂ a := fun a => by
        have h1 : O a b₁ * O a b₂ = (sgn a) ^ 2 * (Q a b₁ * Q a b₂) := by dsimp only [O]; ring
        have h2 : ∀ x y, Q x y = Q y x := fun x y => by
          dsimp only [Q]; by_cases h : x = y
          · subst h; rfl
          · rw [if_neg h, if_neg (Ne.symm h)]; ring
        rw [h1, hsgn2, one_mul, h2 a b₁, h2 a b₂]
      simp_rw [this]; exact hQo b₁ b₂
  refine ⟨O, hO0, hOo, hOw, fun x => ?_⟩
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ b₁, ∑ a, ∑ b₂, O a b₁ * x b₁ * (O a b₂ * x b₂)
      = ∑ b₁, ∑ b₂, (x b₁ * x b₂) * ∑ a, O a b₁ * O a b₂ :=
        Finset.sum_congr rfl fun b₁ _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b₂ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b₁, x b₁ * x b₁ := Finset.sum_congr rfl fun b₁ _ => by
        simp_rw [hQcol b₁]; simp

private lemma exists_odd_pi_angle {c S L : ℝ}
    (hgap : |c| / 4 * Real.sqrt S - |c| * |L| ≥ 3 * Real.pi) :
    ∃ (m : ℤ) (θ : ℝ), θ ∈ Icc (Real.pi / 12) (Real.pi / 4) ∧
      0 < Real.sin θ ∧ (Real.sin θ) ^ 2 ≤ 1 / 2 ∧
      c * Real.cos θ * Real.sin θ * Real.sqrt S - c * (Real.sin θ) ^ 2 * L =
        (2 * (m : ℝ) + 1) * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let h : ℝ → ℝ := fun θ =>
    c * Real.cos θ * Real.sin θ * Real.sqrt S - c * (Real.sin θ) ^ 2 * L
  have hhc : Continuous h := by fun_prop
  have hdiff : 3 * Real.pi ≤ |h (Real.pi / 4) - h (Real.pi / 12)| := by
    have h2 : ∀ θ, c * Real.cos θ * Real.sin θ = (c / 2) * Real.sin (2 * θ) := fun θ => by
      rw [Real.sin_two_mul]; ring
    have heq : h (Real.pi / 4) - h (Real.pi / 12) =
        (c / 4) * Real.sqrt S -
          c * ((Real.sin (Real.pi / 4)) ^ 2 - (Real.sin (Real.pi / 12)) ^ 2) * L := by
      dsimp only [h]; rw [h2, h2,
        show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
        show 2 * (Real.pi / 12) = Real.pi / 6 by ring,
        Real.sin_pi_div_two, Real.sin_pi_div_six]; ring
    have hsb : |(Real.sin (Real.pi / 4)) ^ 2 - (Real.sin (Real.pi / 12)) ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (Real.sin (Real.pi / 4)),
                                Real.sin_sq_le_one (Real.pi / 12)],
                  by linarith [sq_nonneg (Real.sin (Real.pi / 12)),
                                Real.sin_sq_le_one (Real.pi / 4)]⟩
    have h1 : |c * ((Real.sin (Real.pi / 4)) ^ 2 - (Real.sin (Real.pi / 12)) ^ 2) * L| ≤
        |c| * |L| := by
      rw [abs_mul, abs_mul, mul_right_comm]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg c) (abs_nonneg L)) hsb
    have h3 : |(c / 4) * Real.sqrt S| = |c| / 4 * Real.sqrt S := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (Real.sqrt_nonneg S)]
    have htri := abs_sub_abs_le_abs_sub ((c / 4) * Real.sqrt S)
      (c * ((Real.sin (Real.pi / 4)) ^ 2 - (Real.sin (Real.pi / 12)) ^ 2) * L)
    rw [heq]; linarith
  set lo : ℝ := min (h (Real.pi / 12)) (h (Real.pi / 4))
  set hi : ℝ := max (h (Real.pi / 12)) (h (Real.pi / 4))
  have hlohi : 3 * Real.pi ≤ hi - lo := by
    rcases le_total (h (Real.pi / 12)) (h (Real.pi / 4)) with hle | hle
    · simp only [lo, hi, min_eq_left hle, max_eq_right hle]
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff
    · simp only [lo, hi, min_eq_right hle, max_eq_left hle]
      rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdiff
  let m : ℤ := ⌈(lo / Real.pi - 1) / 2⌉
  have hm1 : (lo / Real.pi - 1) / 2 ≤ (m : ℝ) := Int.le_ceil _
  have hm2 : (m : ℝ) < (lo / Real.pi - 1) / 2 + 1 := Int.ceil_lt_add_one _
  have hmem : (2 * (m : ℝ) + 1) * Real.pi ∈ uIcc (h (Real.pi / 12)) (h (Real.pi / 4)) := by
    refine ⟨?_, ?_⟩
    · have : lo / Real.pi ≤ 2 * (m : ℝ) + 1 := by linarith
      exact (div_le_iff₀ hpi).mp this
    · have hlt : 2 * (m : ℝ) + 1 ≤ lo / Real.pi + 3 := by linarith
      have : (2 * (m : ℝ) + 1) * Real.pi ≤ lo + 3 * Real.pi := by
        have := mul_le_mul_of_nonneg_right hlt hpi.le
        rwa [add_mul (lo / Real.pi) 3, div_mul_cancel₀ _ hpi.ne'] at this
      change (2 * (m : ℝ) + 1) * Real.pi ≤ hi; linarith
  have hab : Real.pi / 12 ≤ Real.pi / 4 := by linarith
  obtain ⟨θ, hθu, hθeq⟩ := intermediate_value_uIcc hhc.continuousOn hmem
  rw [uIcc_of_le hab] at hθu
  have hsp : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθu.1]) (by linarith [hθu.2])
  have hle : Real.sin θ ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθu.1]) (by linarith) hθu.2
  have hsq : (Real.sin θ) ^ 2 ≤ 1 / 2 :=
    (sq_le_sq' (by linarith) hle).trans_eq (by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num)
  exact ⟨m, θ, hθu, hsp, hsq, hθeq⟩

private structure CascadeState (gs : ℕ → ℝ → ℝ) where
  a : ℕ
  ha : 1 ≤ a
  c : ℝ
  hc : c ≠ 0
  r : ℝ → ℝ
  hrc : ContinuousOn r I01
  hrn : phiInner H0 1 r r = 1
  hro : ∀ k ≥ a, phiInner H0 1 r (gs k) = 0

private lemma exists_bad_onb :
    ∃ (e : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (Kseq : ℕ → ℕ) (mseq : ℕ → ℤ),
      (∀ k, InHPhi H0 1 (e k) ∧ ContinuousOn (e k) I01) ∧
      (∀ j k, phiInner H0 1 (e j) (e k) = if j = k then 1 else 0) ∧
      (∀ g, InHPhi H0 1 g →
        Tendsto (fun K => phiInner H0 1
          (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (e k) * e k s)
          (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (e k) * e k s)) atTop (𝓝 0)) ∧
      InHPhi H0 1 f ∧ ContinuousOn f I01 ∧
      StrictMono Kseq ∧
      (∀ j : ℕ, ell (fun s => ∑ k ∈ Finset.range (Kseq j), phiInner H0 1 f (e k) * e k s) - ell f =
        (2 * (mseq j : ℝ) + 1) * Real.pi) := by
  classical
  obtain ⟨gs, hgs, hgso, _, hpars, hnsum⟩ := exists_gs_onb
  have htail_unb : ∀ (a : ℕ) (B : ℝ), ∃ M : ℕ,
      B ≤ ∑ k ∈ Finset.Ico a (a + M + 1), (ell (gs k)) ^ 2 := fun a B => by
    by_contra hbd; push Not at hbd
    apply hnsum
    refine summable_of_sum_range_le (c := (∑ k ∈ Finset.range a, (ell (gs k)) ^ 2) + max B 0)
      (fun _ => sq_nonneg _) fun N => ?_
    rcases le_or_gt N a with hNa | haN
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNa)
        fun _ _ _ => sq_nonneg _).trans (le_add_of_nonneg_right (le_max_right B 0))
    · obtain ⟨M, rfl⟩ : ∃ M, N = a + M + 1 := ⟨N - a - 1, by omega⟩
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : a ≤ a + M + 1)]
      exact add_le_add_right ((hbd M).le.trans (le_max_left B 0)) _
  let nextStep : ∀ st : CascadeState gs,
      {out : CascadeState gs × ℕ × ℤ × (ℕ → ℝ → ℝ) //
        let st' := out.1; let M := out.2.1; let m := out.2.2.1; let blk := out.2.2.2
        st'.a = st.a + M + 1 ∧
        (∀ i ≤ M, ContinuousOn (blk i) I01) ∧
        (∀ i ≤ M, ∀ j ≤ M, phiInner H0 1 (blk i) (blk j) = if i = j then 1 else 0) ∧
        (∀ i ≤ M, phiInner H0 1 st'.r (blk i) = 0) ∧
        (∀ i ≤ M, ∀ k ≥ st'.a, phiInner H0 1 (blk i) (gs k) = 0) ∧
        (∀ u, InHPhi H0 1 u → phiInner H0 1 u st.r = 0 →
          (∀ k ∈ Finset.Ico st.a st'.a, phiInner H0 1 u (gs k) = 0) →
          (∀ i ≤ M, phiInner H0 1 u (blk i) = 0) ∧ phiInner H0 1 u st'.r = 0) ∧
        (∀ s ∈ I01, st.c * st.r s -
            (∑ i ∈ Finset.range (M + 1), (st.c * phiInner H0 1 st.r (blk i)) * blk i s) =
          st'.c * st'.r s) ∧
        -ell (fun s => st'.c * st'.r s) = (2 * (m : ℝ) + 1) * Real.pi ∧
        (∀ g, InHPhi H0 1 g →
          (∑ i ∈ Finset.range (M + 1),
            (phiInner H0 1 g (blk i)) ^ 2) + (phiInner H0 1 g st'.r) ^ 2 =
            (phiInner H0 1 g st.r) ^ 2 + ∑ k ∈ Finset.Ico st.a st'.a,
              (phiInner H0 1 g (gs k)) ^ 2) ∧
        (∀ g, InHPhi H0 1 g → (∀ k ∈ Finset.Ico st.a st'.a, phiInner H0 1 g (gs k) = 0) →
          (phiInner H0 1 g st'.r) ^ 2 ≤ (1 / 2 : ℝ) * (phiInner H0 1 g st.r) ^ 2)} :=
    fun st => by
      have hcp : 0 < |st.c| := abs_pos.mpr st.hc
      set R : ℝ := 4 * (3 * Real.pi + |st.c| * |ell st.r|) / |st.c| + 1
      have hRp : 0 < R := by positivity
      let hexM := htail_unb st.a (R ^ 2)
      let M : ℕ := Nat.find hexM
      have hM : R ^ 2 ≤ ∑ k ∈ Finset.Ico st.a (st.a + M + 1), (ell (gs k)) ^ 2 := Nat.find_spec hexM
      set S : ℝ := ∑ k ∈ Finset.Ico st.a (st.a + M + 1), (ell (gs k)) ^ 2
      have hSp : 0 < S := lt_of_lt_of_le (sq_pos_of_pos hRp) hM
      have hRle : R ≤ Real.sqrt S := (Real.le_sqrt hRp.le hSp.le).mpr hM
      have hgap : |st.c| / 4 * Real.sqrt S - |st.c| * |ell st.r| ≥ 3 * Real.pi := by
        have h1 : |st.c| / 4 * R ≤ |st.c| / 4 * Real.sqrt S :=
          mul_le_mul_of_nonneg_left hRle (by positivity)
        have h2 : |st.c| / 4 * R = 3 * Real.pi + |st.c| * |ell st.r| + |st.c| / 4 := by
          dsimp only [R]; field_simp [hcp.ne']
        linarith
      let w : Fin (M + 1) → ℝ := fun b => ell (gs (st.a + b.1)) / Real.sqrt S
      have hw : ∑ b : Fin (M + 1), (w b) ^ 2 = 1 := by
        simp only [w, div_pow, Real.sq_sqrt hSp.le, ← Finset.sum_div]
        have hsum : ∑ b : Fin (M + 1), (ell (gs (st.a + b.1))) ^ 2 = S := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (ell (gs (st.a + i))) ^ 2)]
          refine Finset.sum_bij (fun i _ => st.a + i)
            (fun i hi => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun k hk => ⟨k - st.a, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
              by have := Finset.mem_Ico.mp hk; omega⟩)
            (fun _ _ => rfl)
        rw [hsum, div_self hSp.ne']
      let hhr := householder_rows w hw
      let O : Fin (M + 1) → Fin (M + 1) → ℝ := Classical.choose hhr
      have hO0 := (Classical.choose_spec hhr).1
      have hOo := (Classical.choose_spec hhr).2.1
      have hOpars := (Classical.choose_spec hhr).2.2.2
      let y : Fin (M + 1) → ℝ → ℝ := fun a s =>
        ∑ b : Fin (M + 1), O a b * gs (st.a + b.1) s
      have hyc : ∀ a, ContinuousOn (y a) I01 := fun a =>
        continuousOn_finsetSum Finset.univ fun b _ => continuousOn_const.mul (hgs _).2
      have hyi : ∀ a, InHPhi H0 1 (y a) := fun a => inHPhi_of_continuousOn (hyc a)
      have hy_inner : ∀ g, InHPhi H0 1 g → ∀ a,
          phiInner H0 1 g (y a) = ∑ b : Fin (M + 1), O a b * phiInner H0 1 g (gs (st.a + b.1)) :=
        fun g hg a => by
          rw [phiInner_comm, phiInner_sum_left Finset.univ
            (fun b _ => inHPhi_smul _ (hgs _).1) hg]
          exact Finset.sum_congr rfl fun b _ => by rw [phiInner_smul_left, phiInner_comm]
      have hyo : ∀ a₁ a₂, phiInner H0 1 (y a₁) (y a₂) = if a₁ = a₂ then 1 else 0 :=
        fun a₁ a₂ => by
          rw [hy_inner _ (hyi a₁) a₂]
          have : ∀ b : Fin (M + 1), phiInner H0 1 (y a₁) (gs (st.a + b.1)) = O a₁ b := fun b => by
            rw [phiInner_sum_left Finset.univ (fun b' _ => inHPhi_smul _ (hgs _).1) (hgs _).1]
            simp_rw [phiInner_smul_left, hgso]
            rw [Finset.sum_eq_single b (fun b' _ hb' => by
              rw [if_neg (show st.a + b'.1 ≠ st.a + b.1 from fun h =>
                Fin.val_ne_of_ne hb' (Nat.add_left_cancel h)), mul_zero])
              (fun h => (h (Finset.mem_univ b)).elim),
              if_pos rfl, mul_one]
          simp_rw [this, mul_comm (O a₂ _)]; exact hOo a₁ a₂
      have hyr : ∀ a, phiInner H0 1 st.r (y a) = 0 := fun a => by
        rw [hy_inner _ (inHPhi_of_continuousOn st.hrc) a]
        exact Finset.sum_eq_zero fun b _ => by rw [st.hro _ (by omega), mul_zero]
      have hy_hi : ∀ a, ∀ k ≥ st.a + M + 1, phiInner H0 1 (y a) (gs k) = 0 := fun a k hk => by
        rw [phiInner_comm, hy_inner _ (hgs k).1 a]
        exact Finset.sum_eq_zero fun b _ => by
          rw [hgso, if_neg (by omega), mul_zero]
      have helly0 : ell (y 0) = Real.sqrt S := by
        rw [ell_sum Finset.univ (f := fun b s => O 0 b * gs (st.a + b.1) s) fun b _ =>
          continuousOn_const.mul (hgs _).2]
        have hterm : ∀ b : Fin (M + 1),
            ell (fun s => O 0 b * gs (st.a + b.1) s) =
              (ell (gs (st.a + b.1))) ^ 2 / Real.sqrt S := fun b => by
          rw [ell_smul, show O 0 b = w b from hO0 b]; dsimp only [w]; rw [div_mul_eq_mul_div, sq]
        simp_rw [hterm, ← Finset.sum_div]
        have hsum : ∑ b : Fin (M + 1), (ell (gs (st.a + b.1))) ^ 2 = S := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (ell (gs (st.a + i))) ^ 2)]
          refine Finset.sum_bij (fun i _ => st.a + i)
            (fun i hi => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun k hk => ⟨k - st.a, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
              by have := Finset.mem_Ico.mp hk; omega⟩)
            (fun _ _ => rfl)
        rw [hsum, div_eq_iff (Real.sqrt_ne_zero'.mpr hSp), Real.mul_self_sqrt hSp.le]
      let hang := exists_odd_pi_angle hgap
      let m : ℤ := Classical.choose hang
      let θ : ℝ := Classical.choose (Classical.choose_spec hang)
      have hθsp := Classical.choose_spec (Classical.choose_spec hang)
      have hsinp := hθsp.2.1; have hsinsq := hθsp.2.2.1; have hθeq := hθsp.2.2.2
      have hri : InHPhi H0 1 st.r := inHPhi_of_continuousOn st.hrc
      let blk : ℕ → ℝ → ℝ := fun i =>
        if hi : i = 0 then fun s => Real.cos θ * st.r s + Real.sin θ * y 0 s
        else if hle : i ≤ M then y ⟨i, Nat.lt_succ_of_le hle⟩
        else 0
      let r' : ℝ → ℝ := fun s => -Real.sin θ * st.r s + Real.cos θ * y 0 s
      let c' : ℝ := -st.c * Real.sin θ
      have hrc' : ContinuousOn r' I01 :=
        (continuousOn_const.mul st.hrc).add (continuousOn_const.mul (hyc 0))
      have hri' : InHPhi H0 1 r' := inHPhi_of_continuousOn hrc'
      have htrig : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hr_in : ∀ g, InHPhi H0 1 g →
          phiInner H0 1 g r' =
            -Real.sin θ * phiInner H0 1 g st.r + Real.cos θ * phiInner H0 1 g (y 0) :=
        fun g hg => by
          change phiInner H0 1 g ((fun s => -Real.sin θ * st.r s) + fun s => Real.cos θ * y 0 s) = _
          rw [phiInner_add_right hg (inHPhi_smul _ hri) (inHPhi_smul _ (hyi 0)),
            phiInner_smul_right, phiInner_smul_right]
      have hb0_in : ∀ g, InHPhi H0 1 g →
          phiInner H0 1 g (blk 0) =
            Real.cos θ * phiInner H0 1 g st.r + Real.sin θ * phiInner H0 1 g (y 0) :=
        fun g hg => by
          have : blk 0 = (fun s => Real.cos θ * st.r s) + fun s => Real.sin θ * y 0 s := by
            ext s; simp [blk]
          rw [this, phiInner_add_right hg (inHPhi_smul _ hri) (inHPhi_smul _ (hyi 0)),
            phiInner_smul_right, phiInner_smul_right]
      have hrn' : phiInner H0 1 r' r' = 1 := by
        rw [hr_in _ hri', phiInner_comm r', hr_in _ hri, phiInner_comm r', hr_in _ (hyi 0),
          st.hrn, hyr 0, phiInner_comm (y 0) st.r, hyr 0, hyo 0 0]; simp; linarith
      have hro' : ∀ k ≥ st.a + M + 1, phiInner H0 1 r' (gs k) = 0 := fun k hk => by
        rw [phiInner_comm, hr_in _ (hgs k).1, phiInner_comm _ st.r, st.hro k (by omega),
          phiInner_comm _ (y 0), hy_hi 0 k hk]; simp
      let st' : CascadeState gs :=
        ⟨st.a + M + 1, by omega, c', mul_ne_zero (neg_ne_zero.mpr st.hc) hsinp.ne',
          r', hrc', hrn', hro'⟩
      have hblkc : ∀ i ≤ M, ContinuousOn (blk i) I01 := fun i hi => by
        dsimp only [blk]; split_ifs with h0
        · exact (continuousOn_const.mul st.hrc).add (continuousOn_const.mul (hyc 0))
        · exact hyc _
      have hblki : ∀ i ≤ M, InHPhi H0 1 (blk i) := fun i hi => inHPhi_of_continuousOn (hblkc i hi)
      have hblko : ∀ i ≤ M, ∀ j ≤ M, phiInner H0 1 (blk i) (blk j) = if i = j then 1 else 0 :=
        fun i hi j hj => by
          by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
          · subst hi0 hj0
            rw [hb0_in _ (hblki 0 hi), phiInner_comm (blk 0), hb0_in _ hri,
              phiInner_comm (blk 0), hb0_in _ (hyi 0), st.hrn, hyr 0,
              phiInner_comm (y 0) st.r, hyr 0, hyo 0 0]; simp; linarith
          · subst hi0
            have hbj : blk j = y ⟨j, Nat.lt_succ_of_le hj⟩ := by simp [blk, hj0, hj]
            rw [phiInner_comm, hb0_in _ (hblki j hj), hbj, phiInner_comm _ st.r, hyr,
              hyo ⟨j, _⟩ 0, if_neg (by simp [Fin.ext_iff, hj0]), if_neg (Ne.symm hj0)]; simp
          · subst hj0
            have hbi : blk i = y ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [blk, hi0, hi]
            rw [hb0_in _ (hblki i hi), hbi, phiInner_comm _ st.r, hyr,
              hyo ⟨i, _⟩ 0, if_neg (by simp [Fin.ext_iff, hi0]), if_neg hi0]; simp
          · have hbi : blk i = y ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [blk, hi0, hi]
            have hbj : blk j = y ⟨j, Nat.lt_succ_of_le hj⟩ := by simp [blk, hj0, hj]
            rw [hbi, hbj, hyo]; simp [Fin.ext_iff]
      have hrblk : ∀ i ≤ M, phiInner H0 1 r' (blk i) = 0 := fun i hi => by
        by_cases hi0 : i = 0
        · subst hi0
          rw [hb0_in _ hri', phiInner_comm r', hr_in _ hri, phiInner_comm r', hr_in _ (hyi 0),
            st.hrn, hyr 0, phiInner_comm (y 0) st.r, hyr 0, hyo 0 0]; simp; ring
        · have hbi : blk i = y ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [blk, hi0, hi]
          rw [phiInner_comm, hr_in _ (hblki i hi), hbi, phiInner_comm _ st.r, hyr,
            hyo ⟨i, _⟩ 0, if_neg (by simp [Fin.ext_iff, hi0])]; simp
      have hblk_hi : ∀ i ≤ M, ∀ k ≥ st.a + M + 1, phiInner H0 1 (blk i) (gs k) = 0 :=
        fun i hi k hk => by
          by_cases hi0 : i = 0
          · subst hi0
            rw [phiInner_comm, hb0_in _ (hgs k).1, phiInner_comm _ st.r, st.hro k (by omega),
              phiInner_comm _ (y 0), hy_hi 0 k hk]; simp
          · have hbi : blk i = y ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [blk, hi0, hi]
            rw [hbi, hy_hi _ k hk]
      have horth_prev : ∀ u, InHPhi H0 1 u → phiInner H0 1 u st.r = 0 →
          (∀ k ∈ Finset.Ico st.a (st.a + M + 1), phiInner H0 1 u (gs k) = 0) →
          (∀ i ≤ M, phiInner H0 1 u (blk i) = 0) ∧ phiInner H0 1 u r' = 0 :=
        fun u hu hur hugs => by
          have huy : ∀ a, phiInner H0 1 u (y a) = 0 := fun a => by
            rw [hy_inner u hu a]
            exact Finset.sum_eq_zero fun b _ => by
              rw [hugs _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), mul_zero]
          refine ⟨fun i hi => ?_, by rw [hr_in u hu, hur, huy 0]; simp⟩
          by_cases hi0 : i = 0
          · subst hi0; rw [hb0_in u hu, hur, huy 0]; simp
          · have hbi : blk i = y ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [blk, hi0, hi]
            rw [hbi, huy]
      have hr_proj : ∀ i ≤ M, phiInner H0 1 st.r (blk i) =
          if i = 0 then Real.cos θ else 0 := fun i hi => by
        by_cases hi0 : i = 0
        · subst hi0; rw [hb0_in _ hri, st.hrn, hyr 0]; simp
        · have hbi : blk i = y ⟨i, Nat.lt_succ_of_le hi⟩ := by simp [blk, hi0, hi]
          rw [hbi, hyr, if_neg hi0]
      have hrem_eq : ∀ s ∈ I01, st.c * st.r s -
          (∑ i ∈ Finset.range (M + 1), (st.c * phiInner H0 1 st.r (blk i)) * blk i s) =
          c' * r' s := fun s _ => by
        rw [Finset.sum_eq_single 0 (fun i hi h0 => by
          rw [hr_proj i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), if_neg h0, mul_zero,
            zero_mul])
          (fun h => (h (Finset.mem_range.mpr (Nat.zero_lt_succ M))).elim),
          hr_proj 0 (Nat.zero_le M), if_pos rfl]
        have hb0s : blk 0 s = Real.cos θ * st.r s + Real.sin θ * y 0 s := by simp [blk]
        rw [hb0s]; dsimp only [c', r']
        have h1 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by linarith
        calc st.c * st.r s - st.c * Real.cos θ * (Real.cos θ * st.r s + Real.sin θ * y 0 s)
            = st.c * (1 - (Real.cos θ) ^ 2) * st.r s -
                st.c * Real.cos θ * Real.sin θ * y 0 s := by ring
          _ = -st.c * Real.sin θ * (-Real.sin θ * st.r s + Real.cos θ * y 0 s) := by
                rw [h1]; ring
      have hell_eq : -ell (fun s => c' * r' s) = (2 * (m : ℝ) + 1) * Real.pi := by
        have hr'_add : r' = (fun s => -Real.sin θ * st.r s) + fun s => Real.cos θ * y 0 s := rfl
        rw [ell_smul, hr'_add, ell_add
          (show ContinuousOn (fun s => -Real.sin θ * st.r s) I01 from continuousOn_const.mul st.hrc)
          (show ContinuousOn (fun s => Real.cos θ * y 0 s) I01 from continuousOn_const.mul (hyc 0)),
          ell_smul, ell_smul, helly0]
        dsimp only [c']; linarith [hθeq]
      have hpars_step : ∀ g, InHPhi H0 1 g →
          (∑ i ∈ Finset.range (M + 1), (phiInner H0 1 g (blk i)) ^ 2) + (phiInner H0 1 g r') ^ 2 =
            (phiInner H0 1 g st.r) ^ 2 +
              ∑ k ∈ Finset.Ico st.a (st.a + M + 1), (phiInner H0 1 g (gs k)) ^ 2 :=
        fun g hg => by
          have hrot : (phiInner H0 1 g (blk 0)) ^ 2 + (phiInner H0 1 g r') ^ 2 =
              (phiInner H0 1 g st.r) ^ 2 + (phiInner H0 1 g (y 0)) ^ 2 := by
            rw [hb0_in g hg, hr_in g hg]
            calc (Real.cos θ * phiInner H0 1 g st.r + Real.sin θ * phiInner H0 1 g (y 0)) ^ 2 +
                  (-Real.sin θ * phiInner H0 1 g st.r + Real.cos θ * phiInner H0 1 g (y 0)) ^ 2
                = ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) *
                    ((phiInner H0 1 g st.r) ^ 2 + (phiInner H0 1 g (y 0)) ^ 2) := by ring
              _ = _ := by rw [htrig, one_mul]
          have hsum_y : (phiInner H0 1 g (y 0)) ^ 2 +
              (∑ i ∈ Finset.Ico 1 (M + 1), (phiInner H0 1 g (blk i)) ^ 2) =
              ∑ a : Fin (M + 1), (phiInner H0 1 g (y a)) ^ 2 := by
            rw [Fin.sum_univ_succ]
            congr 1
            have hrng : ∑ i ∈ Finset.Ico 1 (M + 1), (phiInner H0 1 g (blk i)) ^ 2 =
                ∑ j : Fin M, (phiInner H0 1 g (blk (j.1 + 1))) ^ 2 := by
              rw [Fin.sum_univ_eq_sum_range (fun j => (phiInner H0 1 g (blk (j + 1))) ^ 2)]
              exact Finset.sum_bij (fun i _ => i - 1)
                (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
                (fun i₁ h₁ i₂ h₂ _ => by
                  have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
                (fun j hj => ⟨j + 1, Finset.mem_Ico.mpr
                  ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                fun i hi => by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1]
            rw [hrng]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hbj : blk (j.1 + 1) = y j.succ := by
              dsimp only [blk]
              rw [dif_neg (Nat.succ_ne_zero j.1), dif_pos (Nat.succ_le_of_lt j.2)]; rfl
            rw [hbj]
          have hsp_b : ∑ i ∈ Finset.range (M + 1), (phiInner H0 1 g (blk i)) ^ 2 =
              (phiInner H0 1 g (blk 0)) ^ 2 +
                ∑ i ∈ Finset.Ico 1 (M + 1), (phiInner H0 1 g (blk i)) ^ 2 := by
            rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.zero_le M)),
              Finset.sum_range_one]
          have hy_gs : ∑ a : Fin (M + 1), (phiInner H0 1 g (y a)) ^ 2 =
              ∑ k ∈ Finset.Ico st.a (st.a + M + 1), (phiInner H0 1 g (gs k)) ^ 2 := by
            simp_rw [hy_inner g hg]
            rw [hOpars (fun b => phiInner H0 1 g (gs (st.a + b.1))),
              Fin.sum_univ_eq_sum_range (fun i => (phiInner H0 1 g (gs (st.a + i))) ^ 2)]
            exact Finset.sum_bij (fun i _ => st.a + i)
              (fun i hi => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
              (fun _ _ _ _ h => by omega)
              (fun k hk => ⟨k - st.a, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
                by have := Finset.mem_Ico.mp hk; omega⟩)
              (fun _ _ => rfl)
          linarith
      have hshrink : ∀ g, InHPhi H0 1 g →
          (∀ k ∈ Finset.Ico st.a (st.a + M + 1), phiInner H0 1 g (gs k) = 0) →
          (phiInner H0 1 g r') ^ 2 ≤ (1 / 2 : ℝ) * (phiInner H0 1 g st.r) ^ 2 :=
        fun g hg hugs => by
          have huy0 : phiInner H0 1 g (y 0) = 0 := by
            rw [hy_inner g hg 0]
            exact Finset.sum_eq_zero fun b _ => by
              rw [hugs _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), mul_zero]
          rw [hr_in g hg, huy0, mul_zero, add_zero, mul_pow, neg_sq]
          exact mul_le_mul_of_nonneg_right hsinsq (sq_nonneg _)
      exact ⟨(st', M, m, blk), rfl, hblkc, hblko, hrblk, hblk_hi, horth_prev,
        hrem_eq, hell_eq, hpars_step, hshrink⟩
  let st0 : CascadeState gs :=
    ⟨1, le_rfl, 1, one_ne_zero, gs 0, (hgs 0).2, by simp [hgso],
      fun k hk => by rw [hgso, if_neg (by omega)]⟩
  let stSeq : ℕ → CascadeState gs := Nat.rec st0 fun _ st => (nextStep st).1.1
  let Mseq : ℕ → ℕ := fun j => (nextStep (stSeq j)).1.2.1
  let mseq : ℕ → ℤ := fun j => (nextStep (stSeq j)).1.2.2.1
  let blkSeq : ℕ → ℕ → ℝ → ℝ := fun j => (nextStep (stSeq j)).1.2.2.2
  have ha_succ : ∀ j, (stSeq (j + 1)).a = (stSeq j).a + Mseq j + 1 :=
    fun j => (nextStep (stSeq j)).2.1
  have ha_mono : StrictMono (fun j => (stSeq j).a) :=
    strictMono_nat_of_lt_succ fun j => by rw [ha_succ]; omega
  let Kseq : ℕ → ℕ := fun j => (stSeq (j + 1)).a - 1
  have hK_mono : StrictMono Kseq := fun i j hij => by
    have hlt : (stSeq (i + 1)).a < (stSeq (j + 1)).a := ha_mono (Nat.succ_lt_succ hij)
    have h1 := (stSeq (i + 1)).ha; have h2 := (stSeq (j + 1)).ha; dsimp only [Kseq]; omega
  have hex_idx : ∀ k : ℕ, ∃ j, (stSeq j).a - 1 ≤ k ∧ k < (stSeq (j + 1)).a - 1 := fun k => by
    have hex : ∃ j, k < (stSeq (j + 1)).a - 1 := by
      refine ⟨k, ?_⟩

      have hge : ∀ n, n + 1 ≤ (stSeq n).a := fun n => by
        induction n with
        | zero => exact le_rfl
        | succ n ih => have h1 : (stSeq (n + 1)).a = (stSeq n).a + Mseq n + 1 := ha_succ n; omega
      have := hge (k + 1); omega
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases heq : Nat.find hex with _ | j'
    · change 0 ≤ k; exact Nat.zero_le k
    · exact not_lt.mp (Nat.find_min hex (show j' < Nat.find hex by omega))
  have huniq_idx : ∀ k j₁ j₂,
      (stSeq j₁).a - 1 ≤ k → k < (stSeq (j₁ + 1)).a - 1 →
      (stSeq j₂).a - 1 ≤ k → k < (stSeq (j₂ + 1)).a - 1 → j₁ = j₂ :=
    fun k j₁ j₂ h1l h1u h2l h2u => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (stSeq (j₁ + 1)).a ≤ (stSeq j₂).a := ha_mono.monotone (Nat.succ_le_of_lt h); omega
      · have : (stSeq (j₂ + 1)).a ≤ (stSeq j₁).a := ha_mono.monotone (Nat.succ_le_of_lt h); omega
  let jOf : ℕ → ℕ := fun k => (hex_idx k).choose
  let e : ℕ → ℝ → ℝ := fun k => blkSeq (jOf k) (k - ((stSeq (jOf k)).a - 1))
  have he_eq : ∀ j i, i ≤ Mseq j → e ((stSeq j).a - 1 + i) = blkSeq j i := fun j i hi => by
    have hk1 : (stSeq j).a - 1 ≤ (stSeq j).a - 1 + i := Nat.le_add_right _ _
    have hk2 : (stSeq j).a - 1 + i < (stSeq (j + 1)).a - 1 := by
      rw [ha_succ]; have := (stSeq j).ha; omega
    have hsp0 := (hex_idx ((stSeq j).a - 1 + i)).choose_spec
    have hj : jOf ((stSeq j).a - 1 + i) = j := huniq_idx _ _ j hsp0.1 hsp0.2 hk1 hk2
    dsimp only [e]; rw [hj, Nat.add_sub_cancel_left]
  have he_i_le : ∀ k, k - ((stSeq (jOf k)).a - 1) ≤ Mseq (jOf k) := fun k => by
    have h : (stSeq (jOf k)).a - 1 ≤ k ∧ k < (stSeq (jOf k + 1)).a - 1 := (hex_idx k).choose_spec
    have ha := ha_succ (jOf k); have h1 := (stSeq (jOf k)).ha; omega
  have hec : ∀ k, ContinuousOn (e k) I01 := fun k =>
    (nextStep (stSeq (jOf k))).2.2.1 _ (he_i_le k)
  have hei : ∀ k, InHPhi H0 1 (e k) := fun k => inHPhi_of_continuousOn (hec k)
  have he_orth_later : ∀ j k, k < (stSeq j).a - 1 →
      phiInner H0 1 (e k) (stSeq j).r = 0 ∧
        (∀ m ≥ (stSeq j).a, phiInner H0 1 (e k) (gs m) = 0) := by
    intro j
    induction j with
    | zero => intro k hk; simp [stSeq, st0] at hk
    | succ j ih =>
      intro k hk
      have hsp := (nextStep (stSeq j)).2
      rcases lt_or_ge k ((stSeq j).a - 1) with hlt | hge
      · obtain ⟨hr, hgm⟩ := ih k hlt
        refine ⟨(hsp.2.2.2.2.2.1 (e k) (hei k) hr fun m hm => hgm m (Finset.mem_Ico.mp hm).1).2,
          fun m hm => hgm m (by rw [ha_succ] at hm; omega)⟩
      · set i := k - ((stSeq j).a - 1)
        have hi : i ≤ Mseq j := by rw [ha_succ] at hk; have := (stSeq j).ha; omega
        have hk_eq : k = (stSeq j).a - 1 + i := by omega
        rw [hk_eq, he_eq j i hi]
        exact ⟨by rw [phiInner_comm]; exact hsp.2.2.2.1 i hi, hsp.2.2.2.2.1 i hi⟩
  have heo : ∀ k₁ k₂, phiInner H0 1 (e k₁) (e k₂) = if k₁ = k₂ then 1 else 0 := fun k₁ k₂ => by
    have hlt_zero : ∀ a b, a < b → phiInner H0 1 (e a) (e b) = 0 := fun a b hab => by
      set j₁ := jOf a; set j₂ := jOf b
      have ha := (hex_idx a).choose_spec; have hb := (hex_idx b).choose_spec
      change (stSeq j₁).a - 1 ≤ a ∧ a < (stSeq (j₁ + 1)).a - 1 at ha
      change (stSeq j₂).a - 1 ≤ b ∧ b < (stSeq (j₂ + 1)).a - 1 at hb
      rcases eq_or_lt_of_le (show j₁ ≤ j₂ by
        by_contra hgt; push Not at hgt
        have : (stSeq (j₂ + 1)).a ≤ (stSeq j₁).a := ha_mono.monotone (Nat.succ_le_of_lt hgt)
        omega) with heq | hlt
      · have hai : a - ((stSeq j₁).a - 1) ≤ Mseq j₁ := he_i_le a
        have he1 : e a = blkSeq j₁ (a - ((stSeq j₁).a - 1)) := rfl
        have he2 : e b = blkSeq j₁ (b - ((stSeq j₁).a - 1)) := by
          change blkSeq j₂ (b - ((stSeq j₂).a - 1)) = _; rw [heq]
        have hbi' : b - ((stSeq j₁).a - 1) ≤ Mseq j₁ := by rw [heq]; exact he_i_le b
        rw [he1, he2, (nextStep (stSeq j₁)).2.2.2.1 _ hai _ hbi', if_neg (by omega)]
      · have halt : a < (stSeq j₂).a - 1 := by
          have : (stSeq (j₁ + 1)).a ≤ (stSeq j₂).a := ha_mono.monotone (Nat.succ_le_of_lt hlt)
          omega
        obtain ⟨hr, hgm⟩ := he_orth_later j₂ a halt
        exact ((nextStep (stSeq j₂)).2.2.2.2.2.2.1 (e a) (hei a) hr
          fun m hm => hgm m (Finset.mem_Ico.mp hm).1).1 _ (he_i_le b)
    rcases lt_trichotomy k₁ k₂ with h | rfl | h
    · rw [hlt_zero k₁ k₂ h, if_neg h.ne]
    · rw [if_pos rfl]
      exact ((nextStep (stSeq (jOf k₁))).2.2.2.1 _ (he_i_le k₁) _ (he_i_le k₁)).trans (if_pos rfl)
    · rw [phiInner_comm, hlt_zero k₂ k₁ h, if_neg h.ne']
  let f : ℝ → ℝ := gs 0
  have hfi : InHPhi H0 1 f := (hgs 0).1
  have hfc : ContinuousOn f I01 := (hgs 0).2
  have hf_rem : ∀ j s, s ∈ I01 →
      f s - (∑ k ∈ Finset.range ((stSeq j).a - 1), phiInner H0 1 f (e k) * e k s) =
        (stSeq j).c * (stSeq j).r s := by
    intro j
    induction j with
    | zero => intro s _; simp [stSeq, st0, f]
    | succ j ih =>
      intro s hs
      have hsp := (nextStep (stSeq j)).2
      have hsplit : (stSeq (j + 1)).a - 1 = ((stSeq j).a - 1) + (Mseq j + 1) := by
        rw [ha_succ]; have := (stSeq j).ha; omega
      rw [hsplit, Finset.sum_range_add, ← sub_sub, ih s hs]
      have hproj : ∀ i ≤ Mseq j,
          phiInner H0 1 f (blkSeq j i) = (stSeq j).c * phiInner H0 1 (stSeq j).r (blkSeq j i) :=
        fun i hi => by
          let pJ : ℝ → ℝ := fun x => ∑ k ∈ Finset.range ((stSeq j).a - 1),
            phiInner H0 1 f (e k) * e k x
          have hpJi : InHPhi H0 1 pJ :=
            inHPhi_sum (Finset.range _) fun k _ => inHPhi_smul _ (hei k)
          have hbi : InHPhi H0 1 (blkSeq j i) := inHPhi_of_continuousOn (hsp.2.1 i hi)
          have heq_f : phiInner H0 1 (f - pJ) (blkSeq j i) =
              phiInner H0 1 (fun x => (stSeq j).c * (stSeq j).r x) (blkSeq j i) :=
            setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun q hq => by
              dsimp only [Pi.sub_apply]; rw [ih q.1 hq.1]
          rw [phiInner_sub_left hfi hpJi hbi, phiInner_smul_left] at heq_f
          have hp0 : phiInner H0 1 pJ (blkSeq j i) = 0 := by
            rw [phiInner_sum_left (Finset.range _) (fun k _ => inHPhi_smul _ (hei k)) hbi]
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [phiInner_smul_left, ← he_eq j i hi, heo,
              if_neg (by have := Finset.mem_range.mp hk; omega), mul_zero]
          linarith
      have hsum_eq : ∑ i ∈ Finset.range (Mseq j + 1),
          phiInner H0 1 f (e ((stSeq j).a - 1 + i)) * e ((stSeq j).a - 1 + i) s =
          ∑ i ∈ Finset.range (Mseq j + 1),
            ((stSeq j).c * phiInner H0 1 (stSeq j).r (blkSeq j i)) * blkSeq j i s :=
        Finset.sum_congr rfl fun i hi => by
          have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [he_eq j i hle, hproj i hle]
      exact (congrArg (fun z =>
        (stSeq j).c * (stSeq j).r s - z) hsum_eq).trans (hsp.2.2.2.2.2.2.1 s hs)
  have hf_ell : ∀ j : ℕ,
      ell (fun s => ∑ k ∈ Finset.range (Kseq j), phiInner H0 1 f (e k) * e k s) - ell f =
        (2 * (mseq j : ℝ) + 1) * Real.pi := fun j => by
    let pK : ℝ → ℝ := fun s => ∑ k ∈ Finset.range (Kseq j), phiInner H0 1 f (e k) * e k s
    have hpKc : ContinuousOn pK I01 :=
      continuousOn_finsetSum (Finset.range _) fun k _ => continuousOn_const.mul (hec k)
    have : ell pK - ell f = -ell (f - pK) := by rw [ell_sub hfc hpKc]; ring
    rw [this]
    have hcongr : ell (f - pK) = ell (fun s => (stSeq (j + 1)).c * (stSeq (j + 1)).r s) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs => by
        dsimp only [Pi.sub_apply, pK, Kseq]; rw [hf_rem (j + 1) s hs]
    rw [hcongr]; exact (nextStep (stSeq j)).2.2.2.2.2.2.2.2.1
  have he_pars : ∀ j g, InHPhi H0 1 g →
      (∑ k ∈ Finset.range ((stSeq j).a - 1), (phiInner H0 1 g (e k)) ^ 2) +
        (phiInner H0 1 g (stSeq j).r) ^ 2 =
        ∑ k ∈ Finset.range (stSeq j).a, (phiInner H0 1 g (gs k)) ^ 2 := by
    intro j
    induction j with
    | zero => intro g _; simp [stSeq, st0]
    | succ j ih =>
      intro g hg
      have hsp := (nextStep (stSeq j)).2
      have hsplit : (stSeq (j + 1)).a - 1 = ((stSeq j).a - 1) + (Mseq j + 1) := by
        rw [ha_succ]; have := (stSeq j).ha; omega
      rw [hsplit, Finset.sum_range_add, add_assoc]
      have hblk_sum : ∑ i ∈ Finset.range (Mseq j + 1),
        (phiInner H0 1 g (e ((stSeq j).a - 1 + i))) ^ 2 =
          ∑ i ∈ Finset.range (Mseq j + 1), (phiInner H0 1 g (blkSeq j i)) ^ 2 :=
        Finset.sum_congr rfl fun i hi => by
          rw [he_eq j i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      rw [hblk_sum, hsp.2.2.2.2.2.2.2.2.1 g hg, ← add_assoc, ih g hg,
        Finset.sum_range_add_sum_Ico _ (ha_mono (Nat.lt_succ_self j)).le]
  have hgs_tend : ∀ m : ℕ, Tendsto (fun K => phiInner H0 1
      (gs m - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (gs m) (e k) * e k s)
      (gs m - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (gs m) (e k) * e k s)) atTop (𝓝 0) :=
    fun m => by
      have hma : m < (stSeq (m + 1)).a :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (ha_mono.id_le (m + 1))
      have hpow : ∀ t : ℕ, (phiInner H0 1 (gs m) (stSeq (m + 1 + t)).r) ^ 2 ≤
          (1 / 2 : ℝ) ^ t * (phiInner H0 1 (gs m) (stSeq (m + 1)).r) ^ 2 := fun t => by
        induction t with
        | zero => simp
        | succ t ih =>
          have hj : m < (stSeq (m + 1 + t)).a :=
            lt_of_lt_of_le hma (ha_mono.monotone (Nat.le_add_right (m + 1) t))
          have hsh := (nextStep (stSeq (m + 1 + t))).2.2.2.2.2.2.2.2.2.2 (gs m) (hgs m).1
            fun k hk => by rw [hgso, if_neg (by have := Finset.mem_Ico.mp hk; omega)]
          rw [show m + 1 + (t + 1) = m + 1 + t + 1 by omega]
          calc (phiInner H0 1 (gs m) (stSeq (m + 1 + t + 1)).r) ^ 2
              ≤ (1 / 2 : ℝ) * (phiInner H0 1 (gs m) (stSeq (m + 1 + t)).r) ^ 2 := hsh
            _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ t * (phiInner H0 1 (gs m) (stSeq (m + 1)).r) ^ 2) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = _ := by rw [pow_succ']; ring
      have hrem_eq : ∀ K, phiInner H0 1
          (gs m - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (gs m) (e k) * e k s)
          (gs m - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (gs m) (e k) * e k s) =
          1 - ∑ k ∈ Finset.range K, (phiInner H0 1 (gs m) (e k)) ^ 2 := fun K => by
        rw [(onb_pythagoras K (fun k _ => hei k) (fun j _ k _ => heo j k) (hgs m).1).2.2.2.2.1,
          hgso m m, if_pos rfl]
      have hlim0 : Tendsto (fun t : ℕ =>
          (1 / 2 : ℝ) ^ t * (phiInner H0 1 (gs m) (stSeq (m + 1)).r) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤
          1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
          ((phiInner H0 1 (gs m) (stSeq (m + 1)).r) ^ 2)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨t, ht⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
      have ht' : (1 / 2 : ℝ) ^ t * (phiInner H0 1 (gs m) (stSeq (m + 1)).r) ^ 2 < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (by positivity :
          0 ≤ (1 / 2 : ℝ) ^ t * (phiInner H0 1 (gs m) (stSeq (m + 1)).r) ^ 2)] using ht t le_rfl
      set K₀ := (stSeq (m + 1 + t)).a - 1
      refine ⟨K₀, fun K hK => ?_⟩
      have hnn : 0 ≤ 1 - ∑ k ∈ Finset.range K, (phiInner H0 1 (gs m) (e k)) ^ 2 := by
        rw [← hrem_eq K]
        exact phiInner_self_nonneg (inHPhi_sub (hgs m).1
          (inHPhi_sum (Finset.range K) fun k _ => inHPhi_smul _ (hei k)))
      rw [hrem_eq K, Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      have hmono : ∑ k ∈ Finset.range K₀, (phiInner H0 1 (gs m) (e k)) ^ 2 ≤
          ∑ k ∈ Finset.range K, (phiInner H0 1 (gs m) (e k)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) fun _ _ _ => sq_nonneg _
      have hp := he_pars (m + 1 + t) (gs m) (hgs m).1
      have hgs1 : ∑ k ∈ Finset.range (stSeq (m + 1 + t)).a, (phiInner H0 1 (gs m) (gs k)) ^ 2 = 1 :=
        by
        have hm' : m < (stSeq (m + 1 + t)).a :=
          lt_of_lt_of_le hma (ha_mono.monotone (Nat.le_add_right (m + 1) t))
        rw [Finset.sum_eq_single m (fun k _ hk => by rw [hgso, if_neg hk.symm]; norm_num)
          (fun h => (h (Finset.mem_range.mpr hm')).elim), hgso, if_pos rfl, one_pow]
      linarith [hpow t]
  have he_comp : ∀ g, InHPhi H0 1 g →
      Tendsto (fun K => phiInner H0 1
        (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (e k) * e k s)
        (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 g (e k) * e k s)) atTop (𝓝 0) :=
    fun g hg => by
      have hfin_tend : ∀ N : ℕ, ∀ a : ℕ → ℝ,
          let h : ℝ → ℝ := fun s => ∑ m ∈ Finset.range N, a m * gs m s
          Tendsto (fun K => phiInner H0 1
            (h - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h (e k) * e k s)
            (h - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h (e k) * e k s)) atTop (𝓝 0) := by
        intro N a
        induction N with
        | zero =>
          intro h
          have h0 : h = 0 := by ext s; simp [h]
          refine tendsto_const_nhds.congr fun K => ?_
          rw [h0]; simp [phiInner]
        | succ N ih =>
          intro h
          let h1 : ℝ → ℝ := fun s => ∑ m ∈ Finset.range N, a m * gs m s
          let h2 : ℝ → ℝ := fun s => a N * gs N s
          have hh1 : InHPhi H0 1 h1 := inHPhi_sum (Finset.range N) fun m _ =>
            inHPhi_smul _ (hgs m).1
          have hh2 : InHPhi H0 1 h2 := inHPhi_smul _ (hgs N).1
          have hheq : h = h1 + h2 := by ext s; simp [h, h1, h2, Finset.sum_range_succ]
          refine squeeze_zero
            (fun K => phiInner_self_nonneg (inHPhi_sub (hheq ▸ inHPhi_add hh1 hh2)
              (inHPhi_sum (Finset.range K) fun k _ => inHPhi_smul _ (hei k))))
            (fun K => ?_)
            (by
              have hlim := (ih.const_mul 2).add (((hgs_tend N).const_mul ((a N) ^ 2)).const_mul 2)
              simpa using hlim)
          have hrem : (h - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h (e k) * e k s) =
              (h1 - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h1 (e k) * e k s) +
              (h2 - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h2 (e k) * e k s) := by
            ext s; simp only [Pi.sub_apply, Pi.add_apply, hheq]
            simp_rw [phiInner_add_left hh1 hh2 (hei _), add_mul, Finset.sum_add_distrib]; ring
          have h2eq : phiInner H0 1
              (h2 - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h2 (e k) * e k s)
              (h2 - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h2 (e k) * e k s) =
              (a N) ^ 2 * phiInner H0 1
                (gs N - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (gs N) (e k) * e k s)
                (gs N - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 (gs N) (e k) * e k s) := by
            have : (h2 - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h2 (e k) * e k s) =
                fun s => a N * (gs N s -
                  ∑ k ∈ Finset.range K, phiInner H0 1 (gs N) (e k) * e k s) := by
              ext s; simp only [Pi.sub_apply, h2, phiInner_smul_left, mul_sub, Finset.mul_sum,
                mul_assoc]
            rw [this, phiInner_smul_left, phiInner_smul_right, sq, mul_assoc]; rfl
          rw [hrem, ← h2eq]
          exact phiInner_self_add_le
            (inHPhi_sub hh1 (inHPhi_sum (Finset.range K) fun k _ => inHPhi_smul _ (hei k)))
            (inHPhi_sub hh2 (inHPhi_sum (Finset.range K) fun k _ => inHPhi_smul _ (hei k)))
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgs_lim := (hasSum_iff_tendsto_nat_of_nonneg (fun k =>
        sq_nonneg (phiInner H0 1 g (gs k))) _).mp (hpars g hg)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgs_lim (ε / 4) (by positivity)
      let h : ℝ → ℝ := fun s => ∑ m ∈ Finset.range N, phiInner H0 1 g (gs m) * gs m s
      have hhi : InHPhi H0 1 h := inHPhi_sum (Finset.range N) fun m _ => inHPhi_smul _ (hgs m).1
      have hgh : phiInner H0 1 (g - h) (g - h) < ε / 4 := by
        have hd := (onb_pythagoras N (fun k _ => (hgs k).1) (fun j _ k _ => hgso j k) hg).2.2.2.2.1
        have hnn := phiInner_self_nonneg (inHPhi_sub hg hhi)
        have := hN N le_rfl
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at this
        linarith
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
        (hfin_tend N fun m => phiInner H0 1 g (gs m)) (ε / 4) (by positivity)
      refine ⟨K₀, fun K hK => ?_⟩
      have hpy := onb_pythagoras K (fun k _ => hei k) (fun j _ k _ => heo j k) hg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (phiInner_self_nonneg (inHPhi_sub hg hpy.1))]
      have hle := hpy.2.2.2.2.2 (fun k => phiInner H0 1 h (e k))
      have hhk : phiInner H0 1 (h - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h (e k) * e k s)
          (h - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h (e k) * e k s) < ε / 4 := by
        have hK' := hK₀ K hK
        rw [Real.dist_eq, sub_zero] at hK'
        exact (le_abs_self _).trans_lt hK'
      have hsplit : (g - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h (e k) * e k s) =
          (g - h) + (h - fun s => ∑ k ∈ Finset.range K, phiInner H0 1 h (e k) * e k s) := by
        ext s; simp
      have hadd := phiInner_self_add_le (inHPhi_sub hg hhi)
        (inHPhi_sub hhi (inHPhi_sum (Finset.range K)
          (f := fun k s => phiInner H0 1 h (e k) * e k s) fun k _ => inHPhi_smul _ (hei k)))
      rw [← hsplit] at hadd
      linarith
  exact ⟨e, f, Kseq, mseq, fun k => ⟨hei k, hec k⟩, heo, he_comp, hfi, hfc, hK_mono, hf_ell⟩

private noncomputable def ind0 (t : ℝ) : ℝ → ℝ :=
  (Icc 0 t).indicator (fun _ => (1 : ℝ))

private lemma ind0_inHPhi (t : ℝ) : InHPhi H0 1 (ind0 t) :=
  (inHPhi_of_bounded (aestronglyMeasurable_const.indicator measurableSet_Icc) fun s _ => by
    change |(Icc 0 t).indicator (fun _ => (1 : ℝ)) s| ≤ 1
    by_cases h : s ∈ Icc 0 t
    · rw [indicator_of_mem h]; norm_num
    · rw [indicator_of_notMem h]; norm_num).1

private lemma phiInner_ind0 {s t : ℝ} (hs : s ∈ I01) (ht : t ∈ I01) :
    phiInner H0 1 (ind0 s) (ind0 t) =
      (s ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ) - |s - t| ^ (3 / 2 : ℝ)) / 2 := by
  have hle_case : ∀ {a b : ℝ}, a ∈ I01 → b ∈ I01 → a ≤ b →
      phiInner H0 1 (ind0 a) (ind0 b) =
        (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) - (b - a) ^ (3 / 2 : ℝ)) / 2 :=
    fun {a b} ha hb hab => by
      have hsub : Icc 0 a ×ˢ Icc 0 b ⊆ Q01 :=
        Set.prod_mono (Icc_subset_Icc_right ha.2) (Icc_subset_Icc_right hb.2)
      have hker_int : IntegrableOn (fun q : ℝ × ℝ => phiKernel H0 q.1 q.2)
          (Icc 0 a ×ˢ Icc 0 b) :=
        ((inHPhi_of_continuousOn (g := fun _ => (1 : ℝ)) continuousOn_const).2.congr_fun
          (fun q _ => by simp) (measurableSet_Icc.prod measurableSet_Icc)).mono_set hsub
      have hred : phiInner H0 1 (ind0 a) (ind0 b) =
          ∫ q in Icc 0 a ×ˢ Icc 0 b, phiKernel H0 q.1 q.2 := by
        have hind : (fun q : ℝ × ℝ => ind0 a q.1 * ind0 b q.2 * phiKernel H0 q.1 q.2) =
            (Icc 0 a ×ˢ Icc 0 b).indicator (fun q => phiKernel H0 q.1 q.2) := by
          ext q; dsimp only [ind0]
          by_cases h1 : q.1 ∈ Icc 0 a <;> by_cases h2 : q.2 ∈ Icc 0 b
          · have hp : q ∈ Icc 0 a ×ˢ Icc 0 b := ⟨h1, h2⟩
            rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem hp, one_mul, one_mul]
          · have hp : q ∉ Icc 0 a ×ˢ Icc 0 b := fun h => h2 h.2
            rw [indicator_of_notMem h2, indicator_of_notMem hp, mul_zero, zero_mul]
          · have hp : q ∉ Icc 0 a ×ˢ Icc 0 b := fun h => h1 h.1
            rw [indicator_of_notMem h1, indicator_of_notMem hp, zero_mul, zero_mul]
          · have hp : q ∉ Icc 0 a ×ˢ Icc 0 b := fun h => h1 h.1
            rw [indicator_of_notMem h1, indicator_of_notMem hp, zero_mul, zero_mul]
        rw [phiInner, hind, setIntegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
          inter_eq_self_of_subset_right hsub]
      have hfib : ∀ u ∈ Icc 0 a,
          ∫ v in Icc 0 b, phiKernel H0 u v =
            (3 / 4 : ℝ) * (u ^ (1 / 2 : ℝ) + (b - u) ^ (1 / 2 : ℝ)) := fun u hu => by
        have hub : u ≤ b := hu.2.trans hab
        have hl0 : IntegrableOn (fun v : ℝ => (u - v) ^ (-(1 / 2 : ℝ))) (Icc 0 u) := by
          simpa only [sub_self] using integrableOn_rpow_sub_left u u hu.1
        have hl : IntegrableOn (fun v : ℝ => |u - v| ^ (-(1 / 2 : ℝ))) (Icc 0 u) :=
          hl0.congr_fun (fun v hv => congrArg (· ^ (-(1 / 2 : ℝ)))
            (abs_of_nonneg (sub_nonneg.mpr hv.2)).symm) measurableSet_Icc
        have hr0 : IntegrableOn (fun v : ℝ => (v - u) ^ (-(1 / 2 : ℝ))) (Icc u b) := by
          simpa only [add_sub_cancel] using integrableOn_rpow_sub_right u (b -
            u) (sub_nonneg.mpr hub)
        have hr : IntegrableOn (fun v : ℝ => |u - v| ^ (-(1 / 2 : ℝ))) (Icc u b) :=
          hr0.congr_fun (fun v hv => congrArg (· ^ (-(1 / 2 : ℝ)))
            ((abs_sub_comm u v).trans (abs_of_nonneg (sub_nonneg.mpr hv.1))).symm)
            measurableSet_Icc
        have el : ∫ v in (0 : ℝ)..u, |u - v| ^ (-(1 / 2 : ℝ)) = 2 * u ^ (1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_congr fun v hv =>
                congrArg (· ^ (-(1 / 2 : ℝ))) (abs_of_nonneg (sub_nonneg.mpr (uIcc_of_le hu.1 ▸
                  hv).2)),
            intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) u,
            sub_self, sub_zero, intervalIntegral.integral_of_le hu.1,
            ← integral_Icc_eq_integral_Ioc, (integral_rpow_neg_half u hu.1).2]
        have er : ∫ v in u..b, |u - v| ^ (-(1 / 2 : ℝ)) = 2 * (b - u) ^ (1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_congr fun v hv =>
                congrArg (· ^ (-(1 / 2 : ℝ)))
                  ((abs_sub_comm u v).trans (abs_of_nonneg (sub_nonneg.mpr (uIcc_of_le hub ▸
                    hv).1))),
            intervalIntegral.integral_comp_sub_right (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) u,
            sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hub),
            ← integral_Icc_eq_integral_Ioc,
            (integral_rpow_neg_half (b - u) (sub_nonneg.mpr hub)).2]
        simp_rw [phiKernel_H0]
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hb.1,
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr
              (hl.mono_set Ioc_subset_Icc_self))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hub).mpr
              (hr.mono_set Ioc_subset_Icc_self)), el, er]; ring
      rw [hred, restrict_prod, integral_prod _ (by rwa [← restrict_prod] : Integrable _ _),
        setIntegral_congr_fun measurableSet_Icc hfib, integral_const_mul,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.1,
        intervalIntegral.integral_add
          (f := fun x : ℝ => x ^ (1 / 2 : ℝ)) (g := fun x : ℝ => (b - x) ^ (1 / 2 : ℝ))
          ((Continuous.rpow_const continuous_id fun _ =>
            Or.inr (by norm_num)).intervalIntegrable 0 a)
          ((Continuous.rpow_const (continuous_const.sub continuous_id)
            fun _ => Or.inr (by norm_num)).intervalIntegrable 0 a),
        integral_rpow (Or.inl (by norm_num)),
        intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (1 / 2 : ℝ)) b,
        sub_zero, integral_rpow (Or.inl (by norm_num)),
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.zero_rpow (by norm_num)]
      ring
  rcases le_total s t with h | h
  · rw [hle_case hs ht h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [phiInner_comm, hle_case ht hs h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma exists_cov_factors :
    ∃ gk : ℕ → ℝ → ℝ,
      (∀ k, gk k 0 = 0) ∧
      (∀ t ∈ I01, Summable (fun k => (gk k t) ^ 2)) ∧
      (∀ s ∈ I01, ∀ t ∈ I01,
        HasSum (fun k => gk k s * gk k t)
          ((s ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ) - |s - t| ^ (3 / 2 : ℝ)) / 2)) ∧
      (∀ s ∈ I01, ∀ t ∈ I01,
        HasSum (fun k => (gk k t - gk k s) ^ 2) (|t - s| ^ (3 / 2 : ℝ))) := by
  obtain ⟨gs, hgs, _, _, hpars, _⟩ := exists_gs_onb
  let gk : ℕ → ℝ → ℝ := fun k t => phiInner H0 1 (ind0 t) (gs k)
  have hgk0 : ∀ k, gk k 0 = 0 := fun k => by
    have hcs := phiInner_cauchy_schwarz (ind0_inHPhi 0) (hgs k).1
    rw [phiInner_ind0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩,
      sub_self, abs_zero, Real.zero_rpow (by norm_num)] at hcs
    have h0 : (gk k 0) ^ 2 ≤ 0 := by dsimp only [gk]; linarith
    exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
  have hsum : ∀ t ∈ I01, Summable (fun k => (gk k t) ^ 2) := fun t _ =>
    (hpars (ind0 t) (ind0_inHPhi t)).summable
  have hpol : ∀ s ∈ I01, ∀ t ∈ I01,
      HasSum (fun k => gk k s * gk k t)
        ((s ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ) - |s - t| ^ (3 / 2 : ℝ)) / 2) :=
    fun s hs t ht => by
      have hp := hpars (ind0 s + ind0 t) (inHPhi_add (ind0_inHPhi s) (ind0_inHPhi t))
      have hm := hpars (ind0 s - ind0 t) (inHPhi_sub (ind0_inHPhi s) (ind0_inHPhi t))
      have h4 := (hp.sub hm).div_const 4
      have hfn : (fun k => ((phiInner H0 1 (ind0 s + ind0 t) (gs k)) ^ 2 -
          (phiInner H0 1 (ind0 s - ind0 t) (gs k)) ^ 2) / 4) =
          fun k => gk k s * gk k t := by
        ext k
        rw [phiInner_add_left (ind0_inHPhi s) (ind0_inHPhi t) (hgs k).1,
          phiInner_sub_left (ind0_inHPhi s) (ind0_inHPhi t) (hgs k).1]
        dsimp only [gk]; ring
      have hval : (phiInner H0 1 (ind0 s + ind0 t) (ind0 s + ind0 t) -
          phiInner H0 1 (ind0 s - ind0 t) (ind0 s - ind0 t)) / 4 =
          (s ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ) - |s - t| ^ (3 / 2 : ℝ)) / 2 := by
        rw [phiInner_self_add (ind0_inHPhi s) (ind0_inHPhi t),
          phiInner_self_sub (ind0_inHPhi s) (ind0_inHPhi t), ← phiInner_ind0 hs ht]; ring
      rwa [hfn, hval] at h4
  have hinc : ∀ s ∈ I01, ∀ t ∈ I01,
      HasSum (fun k => (gk k t - gk k s) ^ 2) (|t - s| ^ (3 / 2 : ℝ)) :=
    fun s hs t ht => by
      have h := hpars (ind0 t - ind0 s) (inHPhi_sub (ind0_inHPhi t) (ind0_inHPhi s))
      have hfn : (fun k => (phiInner H0 1 (ind0 t - ind0 s) (gs k)) ^ 2) =
          fun k => (gk k t - gk k s) ^ 2 := by
        ext k; rw [phiInner_sub_left (ind0_inHPhi t) (ind0_inHPhi s) (hgs k).1]
      have hval : phiInner H0 1 (ind0 t - ind0 s) (ind0 t - ind0 s) =
          |t - s| ^ (3 / 2 : ℝ) := by
        rw [phiInner_self_sub (ind0_inHPhi t) (ind0_inHPhi s),
          phiInner_ind0 ht ht, phiInner_ind0 hs hs, phiInner_ind0 ht hs,
          sub_self, sub_self, abs_zero, Real.zero_rpow (by norm_num)]; ring
      rwa [hfn, hval] at h
  exact ⟨gk, hgk0, hsum, hpol, hinc⟩

private abbrev Omega0 : Type := ℕ → ℝ

private noncomputable def mu0 : Measure Omega0 :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

private lemma mu0_isProb : IsProbabilityMeasure mu0 := by
  unfold mu0; infer_instance

private noncomputable def finGauss (α : ℕ → ℝ) (N : ℕ) (ξ : Omega0) : ℝ :=
  ∑ k ∈ Finset.range N, α k * ξ k

private lemma finGauss_map (α : ℕ → ℝ) (N : ℕ) :
    mu0.map (finGauss α N) =
      gaussianReal 0 ⟨∑ k ∈ Finset.range N, (α k) ^ 2,
        Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
  have hprob := mu0_isProb
  have hind : iIndepFun (fun k (ξ : Omega0) => ξ k) mu0 :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) fun _ => measurable_id
  induction N with
  | zero =>
    have hf0 : finGauss α 0 = fun _ => 0 := by ext ξ; simp [finGauss]
    have hv0 : (⟨∑ k ∈ Finset.range 0, (α k) ^ 2, Finset.sum_nonneg fun _ _ =>
      sq_nonneg _⟩ : NNReal) = 0 := Subtype.ext (by simp)
    rw [hf0, hv0, Measure.map_const, measure_univ, one_smul]
    exact (gaussianReal_zero_var 0).symm
  | succ N ih =>
    have hcoord : mu0.map (fun ξ : Omega0 => ξ N) = gaussianReal 0 1 := by
      have hr := Measure.infinitePi_map_restrict (μ := fun _ : ℕ => gaussianReal 0 1)
        (I := ({N} : Finset ℕ))
      have hev : (fun ξ : Omega0 => ξ N) =
          (fun f : ({N} : Finset ℕ) → ℝ => f ⟨N, Finset.mem_singleton_self N⟩) ∘
            ({N} : Finset ℕ).restrict := rfl
      rw [hev, ← Measure.map_map (measurable_pi_apply _) (by fun_prop), mu0, hr]
      exact (MeasureTheory.measurePreserving_eval
        (fun _ : ({N} : Finset ℕ) => gaussianReal 0 1) ⟨N, Finset.mem_singleton_self N⟩).map_eq
    have hg_map : mu0.map (fun ξ : Omega0 => α N * ξ N) =
        gaussianReal 0 ⟨(α N) ^ 2, sq_nonneg _⟩ := by
      have : mu0.map (fun ξ : Omega0 => α N * ξ N) =
          (mu0.map (fun ξ : Omega0 => ξ N)).map (fun x => α N * x) :=
        (Measure.map_map (measurable_const.mul measurable_id) (measurable_pi_apply N)).symm
      rw [this, hcoord, gaussianReal_map_const_mul]
      congr 1
      · simp
      · exact Subtype.ext (by simp [sq])
    have hindN : IndepFun (finGauss α N) (fun ξ : Omega0 => α N * ξ N) mu0 := by
      have hdisj : Disjoint (Finset.range N) ({N} : Finset ℕ) := by simp
      have h1 := hind.indepFun_finset (Finset.range N) {N} hdisj (fun k => measurable_pi_apply k)
      let φ1 : (Finset.range N → ℝ) → ℝ := fun u => ∑ k : Finset.range N, α k.1 * u k
      let φ2 : (({N} : Finset ℕ) → ℝ) → ℝ := fun u => α N * u ⟨N, Finset.mem_singleton_self N⟩
      have hm1 : Measurable φ1 :=
        Finset.measurable_sum Finset.univ fun k _ => measurable_const.mul (measurable_pi_apply k)
      have hm2 : Measurable φ2 := measurable_const.mul (measurable_pi_apply _)
      refine (h1.comp hm1 hm2).congr ?_ ?_
      · exact Eventually.of_forall fun ξ => by
          dsimp only [Function.comp_apply, φ1, finGauss]
          exact Finset.sum_attach (Finset.range N) fun k => α k * ξ k
      · exact Eventually.of_forall fun _ => rfl
    have heq : finGauss α (N + 1) = finGauss α N + fun ξ => α N * ξ N := by
      ext ξ; simp [finGauss, Finset.sum_range_succ]
    rw [heq]
    rw [gaussianReal_add_gaussianReal_of_indepFun hindN ih hg_map]
    congr 1
    · simp
    · exact Subtype.ext (by
        change (∑ k ∈ Finset.range N, (α k) ^ 2) + (α N) ^ 2 =
          ∑ k ∈ Finset.range (N + 1), (α k) ^ 2
        rw [← Finset.sum_range_succ])

private lemma gaussianReal_second_moment (v : NNReal) :
    MemLp id 2 (gaussianReal 0 v) ∧ ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have hlp : MemLp id 2 (gaussianReal 0 v) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := v) (2 : NNReal)
  have hv : variance id (gaussianReal 0 v) = (v : ℝ) := variance_id_gaussianReal
  have hm0 : ∫ x : ℝ, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [variance_eq_integral hlp.aemeasurable, hm0] at hv
  exact ⟨hlp, by simpa using hv⟩

private lemma gaussianReal_fourth_moment_le (v : NNReal) :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) ∧
      ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v ≤ 192 * (v : ℝ) ^ 2 := by
  have hpt : ∀ y : ℝ, y ^ 4 ≤ 24 * (Real.exp y + Real.exp (-y)) := fun y => by
    have hle : |y| ^ 4 / 24 ≤ Real.exp |y| := by
      have h := Real.sum_le_exp_of_nonneg (abs_nonneg y) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      have h1 := abs_nonneg y
      have h2 : 0 ≤ |y| ^ 2 := sq_nonneg _
      have h3 : 0 ≤ |y| ^ 3 := pow_nonneg h1 3
      linarith
    have hy4 : y ^ 4 = |y| ^ 4 := by
      calc y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |y| ^ 4 := by ring
    have hexp : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-y)]
      · rw [abs_of_nonpos h]; linarith [Real.exp_pos y]
    linarith
  have hstd : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 1) ∧
      ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 1 ≤ 192 := by
    have he1 : Integrable (fun y : ℝ => Real.exp (1 * y)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
    have he2 : Integrable (fun y : ℝ => Real.exp ((-1) * y)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
    have hdom : Integrable (fun y : ℝ => 24 * (Real.exp y + Real.exp (-y))) (gaussianReal 0 1) :=
      ((by simpa using he1 : Integrable Real.exp _).add
        (by simpa using he2 : Integrable (fun y => Real.exp (-y)) _)).const_mul 24
    have hint : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 1) :=
      hdom.mono' (continuous_id.pow 4).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpt y)
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    have hi1 : ∫ y : ℝ, Real.exp y ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
    have hi2 : ∫ y : ℝ, Real.exp (-y) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
      simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-1)
    rw [integral_const_mul, integral_add (by simpa using he1) (by simpa using he2), hi1, hi2]
    have he_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [← inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _), ← Real.exp_neg]
      norm_num1
      exact (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) + 1).trans (Real.add_one_le_exp _)
    linarith
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ2 : σ ^ 2 = (v : ℝ) := Real.sq_sqrt v.2
  have hmap : (gaussianReal 0 1).map (fun y => σ * y) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · exact Subtype.ext (by change σ ^ 2 * (1 : ℝ) = (v : ℝ); rw [hσ2, mul_one])
  have h4m : AEStronglyMeasurable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by fun_prop
  have hint : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have h4m' : AEStronglyMeasurable (fun x : ℝ => x ^ 4) ((gaussianReal 0 1).map (fun y =>
      σ * y)) := by rwa [hmap]
    rw [← hmap]
    exact (integrable_map_measure h4m' (by fun_prop)).mpr
      ((hstd.1.const_mul (σ ^ 4)).congr (Eventually.of_forall fun y => by dsimp; ring))
  refine ⟨hint, ?_⟩
  have hev4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = ∫ y : ℝ, (σ * y) ^ 4 ∂gaussianReal 0 1 := by
    rw [← hmap]; exact integral_map (by fun_prop) (by rw [hmap]; exact h4m)
  rw [hev4,
    show (fun y : ℝ => (σ * y) ^ 4) = fun y => σ ^ 4 * y ^ 4 by ext y; ring,
    integral_const_mul, show σ ^ 4 = (v : ℝ) ^ 2 by rw [← hσ2]; ring]
  have := mul_le_mul_of_nonneg_left hstd.2 (sq_nonneg (v : ℝ))
  linarith

private lemma finGauss_memLp (α : ℕ → ℝ) (N : ℕ) :
    MemLp (finGauss α N) 2 mu0 ∧
      ∫ ξ, (finGauss α N ξ) ^ 2 ∂mu0 = ∑ k ∈ Finset.range N, (α k) ^ 2 := by
  have hm : Measurable (finGauss α N) :=
    Finset.measurable_sum (Finset.range N) fun k _ => measurable_const.mul (measurable_pi_apply k)
  set v : NNReal := ⟨∑ k ∈ Finset.range N, (α k) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  have h2 := gaussianReal_second_moment v
  have hmap : mu0.map (finGauss α N) = gaussianReal 0 v := finGauss_map α N
  have hlp : MemLp (finGauss α N) 2 mu0 := by
    have := h2.1; rw [← hmap] at this
    exact (memLp_map_measure_iff this.1 hm.aemeasurable).mp this
  have hint : ∫ ξ, (finGauss α N ξ) ^ 2 ∂mu0 = (v : ℝ) := by
    rw [← h2.2, ← hmap]
    exact (integral_map hm.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)).symm
  exact ⟨hlp, hint⟩

private lemma lp2_norm_sq {f : Omega0 → ℝ} (hf : MemLp f 2 mu0) :
    ‖hf.toLp f‖ ^ 2 = ∫ ξ, (f ξ) ^ 2 ∂mu0 := by
  rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    ENNReal.toReal_ofNat]
  have hlt : ∫⁻ ξ, ‖f ξ‖ₑ ^ (2 : ℝ) ∂mu0 ≠ ⊤ := by
    have := hf.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat] at this
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at this; exact lt_irrefl _ this
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul ENNReal.toReal_nonneg, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
    Real.rpow_one, ← ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg
      (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.ofReal_toReal hlt,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (Eventually.of_forall fun _ =>
      sq_nonneg _)]
  exact lintegral_congr_ae (Eventually.of_forall fun ξ => by
    dsimp only
    rw [← ofReal_norm, Real.norm_eq_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.rpow_two])

private lemma gaussSeries_exists {α : ℕ → ℝ} (hα : Summable (fun k => (α k) ^ 2)) :
    ∃ L : Lp ℝ 2 mu0,
      Tendsto (fun N => (finGauss_memLp α N).1.toLp (finGauss α N)) atTop (𝓝 L) := by
  let u : ℕ → Lp ℝ 2 mu0 := fun N => (finGauss_memLp α N).1.toLp (finGauss α N)
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim := (hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg (α k)) _).mp hα.hasSum
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ((ε ^ 2) / 4) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    have hdist_le : ∀ a b : ℕ, K ≤ a → a ≤ b → dist (u b) (u a) < ε := fun a b ha hab => by
      let β : ℕ → ℝ := fun k => if a ≤ k then α k else 0
      have hdiff : finGauss α b - finGauss α a = finGauss β b := by
        ext ξ; dsimp only [Pi.sub_apply, finGauss, β]
        rw [← Finset.sum_range_add_sum_Ico _ hab, add_sub_cancel_left]
        conv_rhs => rw [← Finset.sum_range_add_sum_Ico _ hab]
        have h0 : ∑ k ∈ Finset.range a, (if a ≤ k then α k else 0) * ξ k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            rw [if_neg (not_le.mpr (Finset.mem_range.mp hk)), zero_mul]
        rw [h0, zero_add]
        exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_Ico.mp hk).1]
      have hsub : u b - u a = (finGauss_memLp β b).1.toLp (finGauss β b) := by
        rw [← MemLp.toLp_sub (finGauss_memLp α b).1 (finGauss_memLp α a).1]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun hdiff))
      have hsq : (dist (u b) (u a)) ^ 2 = ∑ k ∈ Finset.Ico a b, (α k) ^ 2 := by
        rw [dist_eq_norm, hsub, lp2_norm_sq, (finGauss_memLp β b).2,
          ← Finset.sum_range_add_sum_Ico _ hab]
        have h0 : ∑ k ∈ Finset.range a, (β k) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            simp [β, not_le.mpr (Finset.mem_range.mp hk)]
        rw [h0, zero_add]
        exact Finset.sum_congr rfl fun k hk => by simp [β, (Finset.mem_Ico.mp hk).1]
      have ha' := hK a ha; have hb' := hK b (ha.trans hab)
      rw [Real.dist_eq] at ha' hb'
      have hico : ∑ k ∈ Finset.Ico a b, (α k) ^ 2 =
          (∑ k ∈ Finset.range b, (α k) ^ 2) - ∑ k ∈ Finset.range a, (α k) ^ 2 := by
        rw [← Finset.sum_range_add_sum_Ico _ hab]; ring
      have hlt : (dist (u b) (u a)) ^ 2 < ε ^ 2 := by
        linarith [(abs_lt.mp ha').1, (abs_lt.mp ha').2, (abs_lt.mp hb').1, (abs_lt.mp hb').2]
      nlinarith [dist_nonneg (x := u b) (y := u a)]
    rcases le_total m n with h | h
    · rw [dist_comm]; exact hdist_le m n hm h
    · exact hdist_le n m hn h
  exact cauchySeq_tendsto_of_complete hcau

private noncomputable def gaussSeriesLp (α : ℕ → ℝ) : Lp ℝ 2 mu0 :=
  @dite _ (Summable (fun k => (α k) ^ 2)) (Classical.propDecidable _)
    (fun h => (gaussSeries_exists h).choose) (fun _ => 0)

private noncomputable def gaussSeries (α : ℕ → ℝ) : Omega0 → ℝ :=
  (gaussSeriesLp α : Omega0 → ℝ)

private lemma gaussSeries_tendsto {α : ℕ → ℝ} (hα : Summable (fun k => (α k) ^ 2)) :
    Tendsto (fun N => (finGauss_memLp α N).1.toLp (finGauss α N)) atTop (𝓝 (gaussSeriesLp α)) := by
  have he : gaussSeriesLp α = (gaussSeries_exists hα).choose := by
    unfold gaussSeriesLp; exact dif_pos hα
  rw [he]; exact (gaussSeries_exists hα).choose_spec

private lemma gaussSeries_map {α : ℕ → ℝ} (hα : Summable (fun k => (α k) ^ 2)) :
    mu0.map (gaussSeries α) =
      gaussianReal 0 ⟨∑' k, (α k) ^ 2, tsum_nonneg fun _ => sq_nonneg _⟩ := by
  have hprob := mu0_isProb
  set v : NNReal := ⟨∑' k, (α k) ^ 2, tsum_nonneg fun _ => sq_nonneg _⟩
  have hgm : AEMeasurable (gaussSeries α) mu0 := (Lp.aestronglyMeasurable _).aemeasurable
  have _ : IsProbabilityMeasure (mu0.map (gaussSeries α)) :=
    Measure.isProbabilityMeasure_map hgm
  refine Measure.ext_of_charFun (funext fun u : ℝ => ?_)
  let vN : ℕ → NNReal := fun N =>
    ⟨∑ k ∈ Finset.range N, (α k) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  have hlimR : Tendsto (fun N => charFun (mu0.map (finGauss α N)) u) atTop
      (𝓝 (charFun (gaussianReal 0 v) u)) := by
    rw [charFun_gaussianReal]
    have hsum : Tendsto (fun N => ((vN N : ℝ) : ℂ)) atTop (𝓝 ((v : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg (α k)) _).mp hα.hasSum)
    have hexp : Tendsto (fun N => Complex.exp
        ((u : ℂ) * (0 : ℝ) * Complex.I - ((vN N : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2)) atTop
        (𝓝 (Complex.exp ((u : ℂ) * (0 : ℝ) * Complex.I - ((v : ℝ) : ℂ) * (u : ℂ) ^ 2 / 2))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((hsum.mul_const _).div_const _))
    exact hexp.congr fun N => by
      rw [finGauss_map α N]; exact (charFun_gaussianReal (μ := 0) (v := vN N) u).symm
  have hlimL : Tendsto (fun N => charFun (mu0.map (finGauss α N)) u) atTop
      (𝓝 (charFun (mu0.map (gaussSeries α)) u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htlp := Metric.tendsto_atTop.mp (gaussSeries_tendsto hα)
      (ε / (|u| + 1)) (div_pos hε (by positivity))
    obtain ⟨K, hK⟩ := htlp
    refine ⟨K, fun N hN => ?_⟩
    have hfN_m : Measurable (finGauss α N) :=
      Finset.measurable_sum (Finset.range N) fun k _ => measurable_const.mul (measurable_pi_apply k)
    have hcf_eq : ∀ g : Omega0 → ℝ, AEMeasurable g mu0 →
        charFun (mu0.map g) u = ∫ ξ, Complex.exp (((u * g ξ : ℝ) : ℂ) * Complex.I) ∂mu0 :=
      fun g hg => by
        rw [charFun_apply_real, integral_map hg (by fun_prop)]
        exact integral_congr_ae (Eventually.of_forall fun ξ => by push_cast; ring_nf)
    have hexp_lip : ∀ a b : ℝ,
        ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| :=
      fun a b => by
        have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
            Complex.exp ((b : ℂ) * Complex.I) *
              (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        set θ : ℝ := a - b
        have hnsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
            4 * (Real.sin (θ / 2)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.exp_mul_I, Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re,
            Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
            Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.one_re,
            Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add,
            Complex.one_im]
          have hc2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
            have h1 := Real.cos_two_mul (θ / 2)
            have h2 := Real.cos_sq_add_sin_sq (θ / 2)
            rw [show 2 * (θ / 2) = θ by ring] at h1; linarith
          have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
            simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
          have hcs := Real.cos_sq_add_sin_sq (θ / 2)
          rw [hc2, hs2]
          calc (1 - 2 * Real.sin (θ / 2) ^ 2 - 1) * (1 - 2 * Real.sin (θ / 2) ^ 2 - 1) +
                2 * Real.sin (θ / 2) * Real.cos (θ / 2) *
                  (2 * Real.sin (θ / 2) * Real.cos (θ / 2))
              = 4 * Real.sin (θ / 2) ^ 2 * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by
                ring
            _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcs, mul_one]
        have hsle : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
          rw [← sq_abs (Real.sin _), ← sq_abs (θ / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
          rw [sq_abs, hnsq]; linarith
        nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]
    have hci : ∀ g : Omega0 → ℝ, AEMeasurable g mu0 →
        Integrable (fun ξ => Complex.exp (((u * g ξ : ℝ) : ℂ) * Complex.I)) mu0 :=
      fun g hg => (integrable_const (1 : ℝ)).mono'
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).comp_aestronglyMeasurable hg.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by rw [Complex.norm_exp_ofReal_mul_I])
    set δ : ℝ := ε / (|u| + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hdlp : MemLp (fun ξ => finGauss α N ξ - gaussSeries α ξ) 2 mu0 :=
      (finGauss_memLp α N).1.sub (Lp.memLp _)
    have hd_norm : ‖hdlp.toLp _‖ < δ := by
      have hsub : hdlp.toLp (fun ξ => finGauss α N ξ - gaussSeries α ξ) =
          (finGauss_memLp α N).1.toLp (finGauss α N) - gaussSeriesLp α := by
        exact (MemLp.toLp_sub (finGauss_memLp α N).1 (Lp.memLp (gaussSeriesLp α))).trans
          (by rw [Lp.toLp_coeFn])
      rw [hsub, ← dist_eq_norm]; exact hK N hN
    have hdom : Integrable (fun ξ => δ / 2 +
        (finGauss α N ξ - gaussSeries α ξ) ^ 2 / (2 * δ)) mu0 :=
      (integrable_const (δ / 2)).add (hdlp.integrable_sq.div_const (2 * δ))
    have hpt : ∀ ξ, |finGauss α N ξ - gaussSeries α ξ| ≤
        δ / 2 + (finGauss α N ξ - gaussSeries α ξ) ^ 2 / (2 * δ) := fun ξ => by
      set r := |finGauss α N ξ - gaussSeries α ξ|
      have h1 : r ≤ (δ ^ 2 + r ^ 2) / (2 * δ) :=
        (le_div_iff₀' (by positivity)).mpr (by nlinarith [sq_nonneg (r - δ)])
      refine h1.trans_eq ?_
      have h2d : (2 : ℝ) * δ ≠ 0 := by positivity
      rw [add_div, show δ ^ 2 / (2 * δ) = δ / 2 by field_simp [hδ.ne'], sq_abs]
    have hli : Integrable (fun ξ => |finGauss α N ξ - gaussSeries α ξ|) mu0 :=
      hdom.mono' hdlp.1.norm (Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ξ)
    have hl1 : ∫ ξ, |finGauss α N ξ - gaussSeries α ξ| ∂mu0 ≤ δ := by
      refine (integral_mono hli hdom hpt).trans ?_
      rw [integral_add (integrable_const _) (hdlp.integrable_sq.div_const _),
        integral_const, integral_div, ← lp2_norm_sq hdlp]
      simp only [probReal_univ, one_smul]
      have hsq : ‖hdlp.toLp _‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd_norm.le 2
      have hdv : ‖hdlp.toLp _‖ ^ 2 / (2 * δ) ≤ δ ^ 2 / (2 * δ) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have he : δ ^ 2 / (2 * δ) = δ / 2 := by field_simp [hδ.ne']
      linarith
    rw [dist_eq_norm, hcf_eq _ hfN_m.aemeasurable, hcf_eq _ hgm,
      ← integral_sub (hci _ hfN_m.aemeasurable) (hci _ hgm)]
    have hnb : ‖∫ ξ, (Complex.exp (((u * finGauss α N ξ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((u * gaussSeries α ξ : ℝ) : ℂ) * Complex.I)) ∂mu0‖ ≤ |u| * δ :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono ((hci _ hfN_m.aemeasurable).sub (hci _ hgm)).norm
          (hli.const_mul |u|) fun ξ =>
            (hexp_lip _ _).trans_eq (by rw [← mul_sub, abs_mul])).trans
          (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hl1 (abs_nonneg u)))
    have hlt : |u| * δ < ε := by
      dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg u]
    exact lt_of_le_of_lt hnb hlt
  exact tendsto_nhds_unique hlimL hlimR

private lemma gaussSeries_zero : gaussSeries 0 =ᵐ[mu0] 0 := by
  have _ := mu0_isProb
  have h0 : Summable (fun k : ℕ => ((0 : ℕ → ℝ) k) ^ 2) := by simp
  have hm := gaussSeries_map h0
  have hv : (⟨∑' k : ℕ, ((0 : ℕ → ℝ) k) ^ 2, tsum_nonneg fun _ => sq_nonneg _⟩ : NNReal) = 0 :=
    Subtype.ext (by simp)
  have hm' : mu0.map (gaussSeries 0) = Measure.dirac 0 :=
    (hv ▸ hm).trans (gaussianReal_zero_var 0)
  have hgm : AEMeasurable (gaussSeries 0) mu0 := (Lp.aestronglyMeasurable _).aemeasurable
  have hnull : mu0 {ξ | gaussSeries 0 ξ ≠ 0} = 0 := by
    have : (mu0.map (gaussSeries 0)) ({0}ᶜ) = 0 := by rw [hm']; simp
    rwa [Measure.map_apply_of_aemeasurable hgm (measurableSet_singleton (0 : ℝ)).compl] at this
  exact ae_iff.mpr hnull

private lemma gaussSeries_linear {α β : ℕ → ℝ} (c d : ℝ)
    (hα : Summable (fun k => (α k) ^ 2)) (hβ : Summable (fun k => (β k) ^ 2)) :
    Summable (fun k => (c * α k + d * β k) ^ 2) ∧
      gaussSeries (fun k => c * α k + d * β k) =ᵐ[mu0]
        fun ξ => c * gaussSeries α ξ + d * gaussSeries β ξ := by
  have hsum : Summable (fun k => (c * α k + d * β k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => show (c * α k + d * β k) ^ 2 ≤ 2 * c ^ 2 * (α k) ^ 2 + 2 * d ^ 2 * (β k) ^ 2 by
        nlinarith [sq_nonneg (c * α k - d * β k)])
      ((hα.mul_left _).add (hβ.mul_left _))
  refine ⟨hsum, ?_⟩
  have h1 := gaussSeries_tendsto hsum
  have h2 : Tendsto (fun N => c • (finGauss_memLp α N).1.toLp (finGauss α N) +
      d • (finGauss_memLp β N).1.toLp (finGauss β N)) atTop
      (𝓝 (c • gaussSeriesLp α + d • gaussSeriesLp β)) :=
    ((gaussSeries_tendsto hα).const_smul c).add ((gaussSeries_tendsto hβ).const_smul d)
  have hfn : (fun N => (finGauss_memLp (fun k => c * α k + d * β k) N).1.toLp
      (finGauss (fun k => c * α k + d * β k) N)) =
      fun N => c • (finGauss_memLp α N).1.toLp (finGauss α N) +
        d • (finGauss_memLp β N).1.toLp (finGauss β N) := by
    ext1 N
    have hpt : finGauss (fun k => c * α k + d * β k) N =
        c • finGauss α N + d • finGauss β N := by
      ext ξ; simp only [finGauss, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hca := (finGauss_memLp α N).1.const_smul c
    have hdb := (finGauss_memLp β N).1.const_smul d
    rw [MemLp.toLp_congr _ (hca.add hdb) (Eventually.of_forall (congrFun hpt)),
      MemLp.toLp_add hca hdb, MemLp.toLp_const_smul c (finGauss_memLp α N).1,
      MemLp.toLp_const_smul d (finGauss_memLp β N).1]
  rw [hfn] at h1
  have hL : gaussSeriesLp (fun k => c * α k + d * β k) =
      c • gaussSeriesLp α + d • gaussSeriesLp β := tendsto_nhds_unique h1 h2
  filter_upwards [Lp.coeFn_add (c • gaussSeriesLp α) (d • gaussSeriesLp β),
    Lp.coeFn_smul c (gaussSeriesLp α), Lp.coeFn_smul d (gaussSeriesLp β)] with ξ ha hca hdb
  change (gaussSeriesLp (fun k => c * α k + d * β k) : Omega0 → ℝ) ξ = _
  rw [hL]; unfold gaussSeries; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hca, hdb] using ha

private lemma gaussSeries_finset_sum {ι : Type*} (I : Finset ι) (c : ι → ℝ) (α : ι → ℕ → ℝ)
    (hα : ∀ q ∈ I, Summable (fun k => (α q k) ^ 2)) :
    Summable (fun k => (∑ q ∈ I, c q * α q k) ^ 2) ∧
      gaussSeries (fun k => ∑ q ∈ I, c q * α q k) =ᵐ[mu0]
        fun ξ => ∑ q ∈ I, c q * gaussSeries (α q) ξ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have hfn : (fun k : ℕ => ∑ q ∈ (∅ : Finset ι), c q * α q k) = 0 := by ext k; simp
    rw [hfn]; filter_upwards [gaussSeries_zero] with ξ hξ; simpa using hξ
  | @insert a s ha ih =>
    obtain ⟨hs, hae⟩ := ih fun q hq => hα q (Finset.mem_insert_of_mem hq)
    obtain ⟨hlin_s, hlin_ae⟩ := gaussSeries_linear (c a) 1
      (hα a (Finset.mem_insert_self a s)) hs
    have hfn : (fun k => ∑ q ∈ insert a s, c q * α q k) =
        fun k => c a * α a k + 1 * ∑ q ∈ s, c q * α q k := by
      ext k; simp [Finset.sum_insert ha]
    have hfn2 : (fun k => (∑ q ∈ insert a s, c q * α q k) ^ 2) =
        fun k => (c a * α a k + 1 * ∑ q ∈ s, c q * α q k) ^ 2 := by
      ext k; rw [congrFun hfn k]
    refine ⟨hfn2.symm ▸ hlin_s, ?_⟩
    rw [hfn]
    filter_upwards [hlin_ae, hae] with ξ h1 h2
    rw [h1, h2, one_mul, Finset.sum_insert ha]

private lemma gaussSeries_moments {α : ℕ → ℝ} (hα : Summable (fun k => (α k) ^ 2)) :
    MemLp (gaussSeries α) 2 mu0 ∧
      ∫ ξ, gaussSeries α ξ ∂mu0 = 0 ∧
      ∫ ξ, (gaussSeries α ξ) ^ 2 ∂mu0 = ∑' k, (α k) ^ 2 ∧
      variance (gaussSeries α) mu0 = ∑' k, (α k) ^ 2 ∧
      Integrable (fun ξ => (gaussSeries α ξ) ^ 4) mu0 ∧
      ∫ ξ, (gaussSeries α ξ) ^ 4 ∂mu0 ≤ 192 * (∑' k, (α k) ^ 2) ^ 2 := by
  set v : NNReal := ⟨∑' k, (α k) ^ 2, tsum_nonneg fun _ => sq_nonneg _⟩
  have hmap : mu0.map (gaussSeries α) = gaussianReal 0 v := gaussSeries_map hα
  have hgm : AEMeasurable (gaussSeries α) mu0 := (Lp.aestronglyMeasurable _).aemeasurable
  have hlp : MemLp (gaussSeries α) 2 mu0 := Lp.memLp _
  have hm1 : ∫ ξ, gaussSeries α ξ ∂mu0 = 0 := by
    have := integral_id_gaussianReal (μ := 0) (v := v)
    rw [← this, ← hmap]; exact (integral_map hgm (f := fun x : ℝ => x) (by fun_prop)).symm
  have hm2 : ∫ ξ, (gaussSeries α ξ) ^ 2 ∂mu0 = (v : ℝ) := by
    rw [← (gaussianReal_second_moment v).2, ← hmap]
    exact (integral_map hgm (f := fun x : ℝ => x ^ 2) (by fun_prop)).symm
  have hvar : variance (gaussSeries α) mu0 = (v : ℝ) := by
    rw [variance_eq_integral hgm, hm1]; simpa using hm2
  have h4 := gaussianReal_fourth_moment_le v
  have hi4 : Integrable (fun ξ => (gaussSeries α ξ) ^ 4) mu0 := by
    have h4i := h4.1; rw [← hmap] at h4i
    have h4m : AEStronglyMeasurable (fun x : ℝ => x ^ 4) (mu0.map (gaussSeries α)) := by fun_prop
    exact (integrable_map_measure h4m hgm).mp h4i
  have hm4 : ∫ ξ, (gaussSeries α ξ) ^ 4 ∂mu0 ≤ 192 * (v : ℝ) ^ 2 := by
    refine (le_of_eq ?_).trans h4.2
    rw [← hmap]; exact (integral_map hgm (f := fun x : ℝ => x ^ 4) (by fun_prop)).symm
  exact ⟨hlp, hm1, hm2, hvar, hi4, hm4⟩

private lemma gaussSeries_cov {α β : ℕ → ℝ}
    (hα : Summable (fun k => (α k) ^ 2)) (hβ : Summable (fun k => (β k) ^ 2)) :
    covariance (gaussSeries α) (gaussSeries β) mu0 = ∑' k, α k * β k := by
  have hprob := mu0_isProb
  obtain ⟨hp_s, hp_ae⟩ := gaussSeries_linear 1 1 hα hβ
  obtain ⟨hm_s, hm_ae⟩ := gaussSeries_linear 1 (-1) hα hβ
  have hvp : variance (gaussSeries α + gaussSeries β) mu0 = ∑' k, (α k + β k) ^ 2 := by
    have heq : gaussSeries (fun k => 1 * α k + 1 * β k) =ᵐ[mu0]
        gaussSeries α + gaussSeries β := by
      filter_upwards [hp_ae] with ξ h; simpa [Pi.add_apply] using h
    rw [← variance_congr heq, (gaussSeries_moments hp_s).2.2.2.1]
    simp only [one_mul]
  have hvm : variance (gaussSeries α - gaussSeries β) mu0 = ∑' k, (α k - β k) ^ 2 := by
    have heq : gaussSeries (fun k => 1 * α k + (-1) * β k) =ᵐ[mu0]
        gaussSeries α - gaussSeries β := by
      filter_upwards [hm_ae] with ξ h; simpa [Pi.sub_apply, sub_eq_add_neg] using h
    rw [← variance_congr heq, (gaussSeries_moments hm_s).2.2.2.1]
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
  have hlpα : MemLp (gaussSeries α) 2 mu0 := Lp.memLp _
  have hlpβ : MemLp (gaussSeries β) 2 mu0 := Lp.memLp _
  rw [variance_add hlpα hlpβ] at hvp
  rw [variance_sub hlpα hlpβ] at hvm
  have hsp : Summable (fun k => (α k + β k) ^ 2) := by simpa only [one_mul] using hp_s
  have hsm : Summable (fun k => (α k - β k) ^ 2) := by
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using hm_s
  have hts : (∑' k, (α k + β k) ^ 2) - (∑' k, (α k - β k) ^ 2) = 4 * ∑' k, α k * β k := by
    have hdiff := (hsp.hasSum.sub hsm.hasSum).div_const 4
    have hfn : (fun k => ((α k + β k) ^ 2 - (α k - β k) ^ 2) / 4) = fun k => α k * β k := by
      ext k; ring
    rw [hfn] at hdiff; linarith [hdiff.tsum_eq]
  linarith

private noncomputable def tentFn (n : ℕ) (k : Fin (2 ^ n + 1)) : C(I01, ℝ) :=
  ⟨fun t => max 0 (1 - |(2 : ℝ) ^ n * (t : ℝ) - (k.1 : ℝ)|),
    continuous_const.sup (continuous_const.sub
      ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)⟩

private lemma tentFn_sum (n : ℕ) (a : Fin (2 ^ n + 1) → ℝ) (t : I01) :
    ∃ j : Fin (2 ^ n), ∃ lam : ℝ, lam ∈ I01 ∧
      (t : ℝ) = (1 - lam) * ((j.1 : ℝ) / (2 : ℝ) ^ n) +
        lam * (((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ∧
      ∑ k : Fin (2 ^ n + 1), a k * tentFn n k t =
        (1 - lam) * a ⟨j.1, by omega⟩ + lam * a ⟨j.1 + 1, by omega⟩ := by
  have h2p : 0 < (2 : ℝ) ^ n := by positivity
  set u : ℝ := (2 : ℝ) ^ n * (t : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg h2p.le t.2.1
  have hu1 : u ≤ (2 ^ n : ℕ) := by simpa [u] using mul_le_of_le_one_right h2p.le t.2.2
  by_cases htop : u = (2 ^ n : ℕ)
  · have hjlt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) zero_lt_one
    have hjs : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (Nat.one_le_two_pow)
    refine ⟨⟨2 ^ n - 1, hjlt⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · simp only [sub_self, zero_mul, zero_add, one_mul, hjs, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℝ) ^ n * (t : ℝ) = (2 : ℝ) ^ n := by simpa [u] using htop
      exact (eq_div_iff h2p.ne').mpr (by linarith)
    · simp only [sub_self, zero_mul, zero_add, one_mul]
      rw [Finset.sum_eq_single ⟨2 ^ n, Nat.lt_succ_self _⟩ (fun k _ hk => ?_)
        (fun h => (h (Finset.mem_univ _)).elim)]
      · have hke : (⟨2 ^ n - 1 + 1, by omega⟩ : Fin (2 ^ n + 1)) = ⟨2 ^ n, Nat.lt_succ_self _⟩ :=
          Fin.ext hjs
        rw [hke]; change a _ * max 0 (1 - |u - ((2 ^ n : ℕ) : ℝ)|) = _; simp [htop]
      · have hkne : k.1 + 1 ≤ 2 ^ n := by
          have hk1 : k.1 < 2 ^ n + 1 := k.2
          have hk2 : k.1 ≠ 2 ^ n := Fin.val_ne_of_ne hk
          omega
        have hkne' : (k.1 : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hkne
        have hge : (1 : ℝ) ≤ |u - (k.1 : ℝ)| := by
          rw [htop, abs_of_nonneg (by linarith)]; linarith
        change a k * max 0 (1 - |u - (k.1 : ℝ)|) = 0
        rw [max_eq_left (by linarith), mul_zero]
  · have hult : u < (2 ^ n : ℕ) := lt_of_le_of_ne hu1 htop
    set j : ℕ := ⌊u⌋₊
    have hjlt : j < 2 ^ n := (Nat.floor_lt hu0).mpr hult
    have hjle : (j : ℝ) ≤ u := Nat.floor_le hu0
    have hj1 : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
    set lam : ℝ := u - (j : ℝ)
    refine ⟨⟨j, hjlt⟩, lam, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have : (1 - lam) * (j : ℝ) + lam * ((j + 1 : ℕ) : ℝ) = u := by
        push_cast; dsimp only [lam]; ring
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, this]
      dsimp only [u]; rw [mul_div_cancel_left₀ _ h2p.ne']
    · let k0 : Fin (2 ^ n + 1) := ⟨j, by omega⟩
      let k1 : Fin (2 ^ n + 1) := ⟨j + 1, by omega⟩
      have hk01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase k0).erase k1, a k * tentFn n k t = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne1 : k.1 ≠ j + 1 :=
            Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1
          have hne0 : k.1 ≠ j :=
            Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hge : (1 : ℝ) ≤ |u - (k.1 : ℝ)| := by
            rcases lt_or_gt_of_ne hne0 with h | h
            · have : (k.1 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
              rw [abs_of_nonneg (by linarith)]; linarith
            · have : j + 2 ≤ k.1 := by omega
              have : (j : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast this
              rw [abs_of_nonpos (by linarith)]; linarith
          change a k * max 0 (1 - |u - (k.1 : ℝ)|) = 0
          rw [max_eq_left (by linarith), mul_zero]
      rw [hrest, add_zero]
      have he0 : tentFn n k0 t = 1 - lam := by
        change max 0 (1 - |u - (j : ℝ)|) = 1 - lam
        rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      have he1 : tentFn n k1 t = lam := by
        change max 0 (1 - |u - ((j + 1 : ℕ) : ℝ)|) = lam
        push_cast
        rw [abs_of_nonpos (by linarith),
          show 1 - -(u - ((j : ℝ) + 1)) = lam by dsimp only [lam]; ring,
          max_eq_right (by dsimp only [lam]; linarith)]
      rw [he0, he1]; dsimp only [k0, k1]; ring

private lemma tentFn_at_grid (n : ℕ) (a : Fin (2 ^ n + 1) → ℝ) (m : Fin (2 ^ n + 1)) :
    let tm : I01 := ⟨(m.1 : ℝ) / (2 : ℝ) ^ n, by positivity,
      div_le_one_of_le₀ (by simpa using (Nat.cast_le (α :=
        ℝ).mpr (Nat.le_of_lt_succ m.2))) (by positivity)⟩
    ∑ k : Fin (2 ^ n + 1), a k * tentFn n k tm = a m := by
  intro tm
  have hu : (2 : ℝ) ^ n * (tm : ℝ) = (m.1 : ℝ) := mul_div_cancel₀ _ (by positivity)
  rw [Finset.sum_eq_single m (fun k _ hk => ?_) (fun h => (h (Finset.mem_univ m)).elim)]
  · change a m * max 0 (1 - |(2 : ℝ) ^ n * (tm : ℝ) - (m.1 : ℝ)|) = a m; simp [hu]
  · have hne : k.1 ≠ m.1 := Fin.val_ne_of_ne hk
    have hge : (1 : ℝ) ≤ |(m.1 : ℝ) - (k.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (m.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
    change a k * max 0 (1 - |(2 : ℝ) ^ n * (tm : ℝ) - (k.1 : ℝ)|) = 0
    rw [hu, max_eq_left (by linarith), mul_zero]

private lemma tentFn_at_midpoint (n : ℕ) (a : Fin (2 ^ n + 1) → ℝ) (j : Fin (2 ^ n)) :
    let tm : I01 := ⟨((2 * j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
      div_le_one_of_le₀ (by
        have hj2 : j.1 < 2 ^ n := j.2
        have h1 : 2 * j.1 + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
        have h1' : ((2 * j.1 + 1 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1
        simpa using h1') (by positivity)⟩
    ∑ k : Fin (2 ^ n + 1), a k * tentFn n k tm =
      (a ⟨j.1, by omega⟩ + a ⟨j.1 + 1, by omega⟩) / 2 := by
  intro tm
  have hu : (2 : ℝ) ^ n * (tm : ℝ) = (j.1 : ℝ) + 1 / 2 := by
    dsimp only [tm]; rw [pow_succ]; push_cast
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2]
  obtain ⟨j', lam, hlam, hteq, hsum⟩ := tentFn_sum n a tm
  have hmul : (2 : ℝ) ^ n * (tm : ℝ) = (j'.1 : ℝ) + lam := by
    rw [hteq]; have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast; field_simp [h2]; ring
  have hjj : j'.1 = j.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (j'.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
      linarith [hlam.2]
    · have : (j.1 : ℝ) + 1 ≤ (j'.1 : ℝ) := by exact_mod_cast h
      linarith [hlam.1]
  have hlam_eq : lam = 1 / 2 := by
    have : (j'.1 : ℝ) = (j.1 : ℝ) := by exact_mod_cast hjj
    linarith
  rw [hsum, hlam_eq]
  have e0 : (⟨j'.1, by omega⟩ : Fin (2 ^ n + 1)) = ⟨j.1, by omega⟩ := Fin.ext hjj
  have e1 : (⟨j'.1 + 1, by omega⟩ : Fin (2 ^ n + 1)) = ⟨j.1 + 1, by omega⟩ :=
    Fin.ext (congrArg (· + 1) hjj)
  rw [e0, e1]; ring

private lemma tentFn_refine_bound (n : ℕ) (a : Fin (2 ^ n + 1) → ℝ)
    (b : Fin (2 ^ (n + 1) + 1) → ℝ)
    (heven : ∀ k : Fin (2 ^ n + 1), b ⟨2 * k.1, by
      rw [pow_succ]; have : k.1 < 2 ^ n + 1 := k.2; omega⟩ = a k)
    {B : ℝ} (hB : 0 ≤ B)
    (hinc : ∀ r : Fin (2 ^ (n + 1)),
      |b ⟨r.1 + 1, by omega⟩ - b ⟨r.1, by omega⟩| ≤ B) :
    ‖(∑ k : Fin (2 ^ (n + 1) + 1), b k • tentFn (n + 1) k) -
      (∑ k : Fin (2 ^ n + 1), a k • tentFn n k)‖ ≤ B := by
  refine (ContinuousMap.norm_le _ hB).mpr fun t => ?_
  have hgrid : ∀ m : Fin (2 ^ (n + 1) + 1),
      let tm : I01 := ⟨(m.1 : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
        div_le_one_of_le₀ (by simpa using (Nat.cast_le (α :=
          ℝ).mpr (Nat.le_of_lt_succ m.2))) (by positivity)⟩
      |b m - ∑ k : Fin (2 ^ n + 1), a k * tentFn n k tm| ≤ B := fun m => by
    intro tm
    rcases Nat.even_or_odd' m.1 with ⟨q, hq | hq⟩
    · have hm2 : m.1 < 2 ^ n * 2 + 1 := by simpa only [pow_succ] using m.2
      have hqlt : q < 2 ^ n + 1 := by omega
      have htm : tm = ⟨(q : ℝ) / (2 : ℝ) ^ n, by positivity,
          div_le_one_of_le₀ (by simpa using (Nat.cast_le (α :=
            ℝ).mpr (Nat.le_of_lt_succ hqlt))) (by positivity)⟩ := by
        ext; dsimp only [tm]; rw [hq, pow_succ]; push_cast
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2]
      have hbm : b m = a ⟨q, hqlt⟩ := by
        rw [← heven ⟨q, hqlt⟩]; congr 1; exact Fin.ext hq
      rw [htm, tentFn_at_grid n a ⟨q, hqlt⟩, hbm, sub_self, abs_zero]; exact hB
    · have hm2 : m.1 < 2 ^ n * 2 + 1 := by simpa only [pow_succ] using m.2
      have hqlt : q < 2 ^ n := by omega
      have h2q1 : 2 * q + 1 < 2 ^ (n + 1) := by rw [pow_succ]; omega
      have h2q0 : 2 * q < 2 ^ (n + 1) := by omega
      have htm : tm = ⟨((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
          div_le_one_of_le₀ (by
            simpa using (Nat.cast_le (α := ℝ).mpr h2q1.le)) (by positivity)⟩ := by
        ext; simp [tm, hq]
      rw [htm, tentFn_at_midpoint n a ⟨q, hqlt⟩,
        ← heven ⟨q, by omega⟩, ← heven ⟨q + 1, by omega⟩]
      have h1 := hinc ⟨2 * q, h2q0⟩
      have h2 := hinc ⟨2 * q + 1, h2q1⟩
      have em1 : (⟨2 * q + 1, by omega⟩ : Fin (2 ^ (n + 1) + 1)) = m := Fin.ext hq.symm
      have h2q2 : 2 * (q + 1) < 2 ^ (n + 1) + 1 := by rw [pow_succ]; omega
      have em2 : (⟨2 * q + 1 + 1, by omega⟩ : Fin (2 ^ (n + 1) + 1)) =
          ⟨2 * (q + 1), h2q2⟩ := Fin.ext (by dsimp only; omega)
      have hb1 : |b m - b ⟨2 * q, by omega⟩| ≤ B := by simpa only [em1] using h1
      have hb2 : |b ⟨2 * (q + 1), by omega⟩ - b m| ≤ B := by simpa only [em1, em2] using h2
      rw [show b m - (b ⟨2 * q, _⟩ + b ⟨2 * (q + 1), _⟩) / 2 =
        ((b m - b ⟨2 * q, _⟩) - (b ⟨2 * (q + 1), _⟩ - b m)) / 2 by ring]
      have := abs_le.mp hb1; have := abs_le.mp hb2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlin_n : ∀ (r : Fin (2 ^ (n + 1))) (lam : ℝ) (hlam : lam ∈ I01),
      let t0 : I01 := ⟨(r.1 : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
        div_le_one_of_le₀ (by simpa using (Nat.cast_le (α := ℝ).mpr r.2.le)) (by positivity)⟩
      let t1 : I01 := ⟨((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
        div_le_one_of_le₀ (by simpa using (Nat.cast_le (α :=
          ℝ).mpr (Nat.succ_le_of_lt r.2))) (by positivity)⟩
      let tl : I01 := ⟨(1 - lam) * (t0 : ℝ) + lam * (t1 : ℝ),
        add_nonneg (mul_nonneg (sub_nonneg.mpr hlam.2) t0.2.1) (mul_nonneg hlam.1 t1.2.1),
        by nlinarith [hlam.1, hlam.2, t0.2.2, t1.2.2]⟩
      ∑ k : Fin (2 ^ n + 1), a k * tentFn n k tl =
        (1 - lam) * (∑ k : Fin (2 ^ n + 1), a k * tentFn n k t0) +
        lam * (∑ k : Fin (2 ^ n + 1), a k * tentFn n k t1) := by
    intro r lam hlam t0 t1 tl
    set q := r.1 / 2
    have hr2 : r.1 < 2 ^ n * 2 := by simpa only [pow_succ] using r.2
    have hqlt : q < 2 ^ n := by omega
    have hpair : ∀ x : I01, (q : ℝ) ≤ (2 : ℝ) ^ n * (x : ℝ) →
        (2 : ℝ) ^ n * (x : ℝ) ≤ (q : ℝ) + 1 →
        ∑ k : Fin (2 ^ n + 1), a k * tentFn n k x =
          (1 - ((2 : ℝ) ^ n * (x : ℝ) - (q : ℝ))) * a ⟨q, by omega⟩ +
          ((2 : ℝ) ^ n * (x : ℝ) - (q : ℝ)) * a ⟨q + 1, by omega⟩ := fun x hx1 hx2 => by
      set u := (2 : ℝ) ^ n * (x : ℝ)
      let k0 : Fin (2 ^ n + 1) := ⟨q, by omega⟩
      let k1 : Fin (2 ^ n + 1) := ⟨q + 1, by omega⟩
      have hk01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k1⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase k0).erase k1, a k * tentFn n k x = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne1 : k.1 ≠ q + 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hk).1
          have hne0 : k.1 ≠ q :=
            Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hge : (1 : ℝ) ≤ |u - (k.1 : ℝ)| := by
            rcases lt_or_gt_of_ne hne0 with h | h
            · have : (k.1 : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h
              rw [abs_of_nonneg (by linarith)]; linarith
            · have : (q : ℝ) + 2 ≤ (k.1 : ℝ) := by exact_mod_cast (show q + 2 ≤ k.1 by omega)
              rw [abs_of_nonpos (by linarith)]; linarith
          change a k * max 0 (1 - |u - (k.1 : ℝ)|) = 0
          rw [max_eq_left (by linarith), mul_zero]
      rw [hrest, add_zero]
      have e0 : tentFn n k0 x = 1 - (u - (q : ℝ)) := by
        change max 0 (1 - |u - (q : ℝ)|) = _
        rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      have e1 : tentFn n k1 x = u - (q : ℝ) := by
        change max 0 (1 - |u - ((q + 1 : ℕ) : ℝ)|) = _; push_cast
        rw [abs_of_nonpos (by linarith), show 1 - -(u - ((q : ℝ) + 1)) = u - (q : ℝ) by ring,
          max_eq_right (sub_nonneg.mpr hx1)]
      rw [e0, e1]; dsimp only [k0, k1]; ring
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have ht0_b : (q : ℝ) ≤ (2 : ℝ) ^ n * (t0 : ℝ) ∧ (2 : ℝ) ^ n * (t0 : ℝ) ≤ (q : ℝ) + 1 := by
      have he : (2 : ℝ) ^ n * (t0 : ℝ) = (r.1 : ℝ) / 2 := by
        have h21 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ 2 n
        change (2 : ℝ) ^ n * ((r.1 : ℝ) / (2 : ℝ) ^ (n + 1)) = _
        rw [h21]; field_simp [h2n]
      have h1 : 2 * q ≤ r.1 := by omega
      have h2 : r.1 ≤ 2 * q + 2 := by omega
      have h1' : (2 : ℝ) * q ≤ r.1 := by exact_mod_cast h1
      have h2' : (r.1 : ℝ) ≤ 2 * q + 2 := by exact_mod_cast h2
      rw [he]; constructor <;> linarith
    have ht1_b : (q : ℝ) ≤ (2 : ℝ) ^ n * (t1 : ℝ) ∧ (2 : ℝ) ^ n * (t1 : ℝ) ≤ (q : ℝ) + 1 := by
      have he : (2 : ℝ) ^ n * (t1 : ℝ) = ((r.1 : ℝ) + 1) / 2 := by
        have h21 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ 2 n
        change (2 : ℝ) ^ n * (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) = _
        rw [h21]; push_cast; field_simp [h2n]
      have h1 : 2 * q ≤ r.1 + 1 := by omega
      have h2 : r.1 + 1 ≤ 2 * q + 2 := by omega
      have h1' : (2 : ℝ) * q ≤ (r.1 : ℝ) + 1 := by exact_mod_cast h1
      have h2' : (r.1 : ℝ) + 1 ≤ 2 * q + 2 := by exact_mod_cast h2
      rw [he]; constructor <;> linarith
    have htl_e : (2 : ℝ) ^ n * (tl : ℝ) =
        (1 - lam) * ((2 : ℝ) ^ n * (t0 : ℝ)) + lam * ((2 : ℝ) ^ n * (t1 : ℝ)) := by
      dsimp only [tl]; ring
    rw [hpair t0 ht0_b.1 ht0_b.2, hpair t1 ht1_b.1 ht1_b.2,
      hpair tl (by rw [htl_e]; nlinarith [hlam.1, hlam.2, ht0_b.1, ht1_b.1])
        (by rw [htl_e]; nlinarith [hlam.1, hlam.2, ht0_b.2, ht1_b.2]), htl_e]; ring
  simp only [ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, Real.norm_eq_abs]
  obtain ⟨r, lam, hlam, hteq, hbsum⟩ := tentFn_sum (n + 1) b t
  rw [hbsum]
  have htl : t = ⟨(1 - lam) * ((r.1 : ℝ) / (2 : ℝ) ^ (n + 1)) +
      lam * (((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)), by rw [← hteq]; exact t.2⟩ := by
    ext; exact hteq
  have hlin := hlin_n r lam hlam
  have hte : ∑ k : Fin (2 ^ n + 1), a k * tentFn n k t =
      (1 - lam) * (∑ k : Fin (2 ^ n + 1), a k * tentFn n k
        ⟨(r.1 : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
          div_le_one_of_le₀ (by simpa using (Nat.cast_le (α := ℝ).mpr r.2.le)) (by positivity)⟩) +
      lam * (∑ k : Fin (2 ^ n + 1), a k * tentFn n k
        ⟨((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
          div_le_one_of_le₀ (by simpa using (Nat.cast_le (α :=
            ℝ).mpr (Nat.succ_le_of_lt r.2))) (by positivity)⟩) := by
    exact (Finset.sum_congr rfl fun k _ =>
      congrArg (fun z => a k * tentFn n k z) htl).trans hlin
  set b0 := b ⟨r.1, Nat.lt_succ_of_le r.2.le⟩
  set b1 := b ⟨r.1 + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt r.2)⟩
  set s0 := ∑ k : Fin (2 ^ n + 1), a k * tentFn n k
    ⟨(r.1 : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
      div_le_one_of_le₀ (by simpa using (Nat.cast_le (α := ℝ).mpr r.2.le)) (by positivity)⟩
  set s1 := ∑ k : Fin (2 ^ n + 1), a k * tentFn n k
    ⟨((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1), by positivity,
      div_le_one_of_le₀ (by simpa using (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt r.2)))
        (by positivity)⟩
  rw [hte, show (1 - lam) * b0 + lam * b1 - ((1 - lam) * s0 + lam * s1) =
    (1 - lam) * (b0 - s0) + lam * (b1 - s1) by ring]
  have g0 : |b0 - s0| ≤ B := hgrid ⟨r.1, Nat.lt_succ_of_le r.2.le⟩
  have g1 : |b1 - s1| ≤ B := hgrid ⟨r.1 + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt r.2)⟩
  calc |(1 - lam) * (b0 - s0) + lam * (b1 - s1)|
      ≤ |(1 - lam) * (b0 - s0)| + |lam * (b1 - s1)| := abs_add_le _ _
    _ = (1 - lam) * |b0 - s0| + lam * |b1 - s1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam.2), abs_of_nonneg hlam.1]
    _ ≤ (1 - lam) * B + lam * B :=
        add_le_add (mul_le_mul_of_nonneg_left g0 (sub_nonneg.mpr hlam.2))
          (mul_le_mul_of_nonneg_left g1 hlam.1)
    _ = B := by ring

private lemma exists_fbm_law :
    ∃ P : @Measure (OMA.S_mo_405499.PathSpace 1 1) (borel _),
      @OMA.S_mo_405499.IsFractionalBrownianMotionLaw H0 1 zero_lt_one 1
        (borel _) (@BorelSpace.mk _ _ (borel _) rfl) P := by
  let _ : MeasurableSpace (OMA.S_mo_405499.PathSpace 1 1) := borel _
  have _ : BorelSpace (OMA.S_mo_405499.PathSpace 1 1) := ⟨rfl⟩
  let _ : MeasurableSpace C(I01, ℝ) := borel _
  have _ : BorelSpace C(I01, ℝ) := ⟨rfl⟩
  have _ := mu0_isProb
  obtain ⟨gk, hgk0, hgks, hgkpol, hgkinc⟩ := exists_cov_factors
  let X0 : ℝ → Omega0 → ℝ := fun t =>
    if t = 0 then 0 else gaussSeries (fun k => gk k t)
  have hX0_ae : ∀ t ∈ I01, X0 t =ᵐ[mu0] gaussSeries (fun k => gk k t) := fun t _ => by
    by_cases ht0 : t = 0
    · subst ht0; simp only [X0, ↓reduceIte, hgk0]
      exact gaussSeries_zero.symm
    · simp only [X0, if_neg ht0]; exact Eventually.of_forall fun _ => rfl
  let valN : ∀ n : ℕ, Fin (2 ^ n + 1) → Omega0 → ℝ :=
    fun n k => X0 ((k.1 : ℝ) / (2 : ℝ) ^ n)
  let Yn : ℕ → Omega0 → C(I01, ℝ) := fun n ξ =>
    ∑ k : Fin (2 ^ n + 1), valN n k ξ • tentFn n k
  have hYn_meas : ∀ n, AEMeasurable (Yn n) mu0 := fun n => by
    have hvec : AEMeasurable (fun ξ (k : Fin (2 ^ n + 1)) => valN n k ξ) mu0 :=
      aemeasurable_pi_lambda _ fun k => by
        dsimp only [valN, X0]; split_ifs
        · exact aemeasurable_const
        · exact (Lp.aestronglyMeasurable _).aemeasurable
    have hlin_c : Continuous (fun v : Fin (2 ^ n + 1) → ℝ =>
        ∑ k : Fin (2 ^ n + 1), v k • tentFn n k) :=
      continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).smul continuous_const
    exact hlin_c.measurable.comp_aemeasurable hvec
  have hYn0 : ∀ n ξ, Yn n ξ ⟨0, le_rfl, zero_le_one⟩ = 0 := fun n ξ => by
    have hg := tentFn_at_grid n (fun k => valN n k ξ) ⟨0, Nat.zero_lt_succ _⟩
    have happ : Yn n ξ ⟨0, le_rfl, zero_le_one⟩ =
        ∑ k : Fin (2 ^ n + 1), valN n k ξ * tentFn n k ⟨0, le_rfl, zero_le_one⟩ := by
      simp [Yn]
    rw [happ]
    have he : (⟨((0 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity,
        div_le_one_of_le₀ (by norm_num) (by positivity)⟩ : I01) = ⟨0, le_rfl, zero_le_one⟩ := by
      ext; simp
    rw [← he]; exact hg.trans (by simp [valN, X0])
  have hstep_tail : ∀ n : ℕ,
      mu0 {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤ ‖Yn (n + 1) ξ - Yn n ξ‖} ≤
        ENNReal.ofReal (192 * (1 / 2 : ℝ) ^ n) := fun n => by
    set thr : ℝ := ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n
    have hthrp : 0 < thr := by positivity
    have hthr4 : thr ^ 4 = ((2 : ℝ) ^ n)⁻¹ := by
      dsimp only [thr]
      rw [← pow_mul, mul_comm n 4, pow_mul, ← Real.rpow_natCast _ 4,
        ← Real.rpow_mul zero_le_two, show -(1 / 4 : ℝ) * (4 : ℕ) = -1 by norm_num,
        Real.rpow_neg zero_le_two, Real.rpow_one, inv_pow]
    have hsub : {ξ | thr ≤ ‖Yn (n + 1) ξ - Yn n ξ‖} ⊆
        ⋃ r : Fin (2 ^ (n + 1)),
          {ξ | thr ≤ |valN (n + 1) ⟨r.1 + 1, by omega⟩ ξ -
            valN (n + 1) ⟨r.1, by omega⟩ ξ|} := fun ξ hξ => by
      by_contra hno
      simp only [mem_iUnion, mem_ofPred, not_exists, not_le] at hno
      have hbd : ∃ B < thr, 0 ≤ B ∧ ∀ r : Fin (2 ^ (n + 1)),
          |valN (n + 1) ⟨r.1 + 1, by omega⟩ ξ - valN (n + 1) ⟨r.1, by omega⟩ ξ| ≤ B := by
        let s : Finset ℝ := Finset.univ.image fun r : Fin (2 ^ (n + 1)) =>
          |valN (n + 1) ⟨r.1 + 1, by omega⟩ ξ - valN (n + 1) ⟨r.1, by omega⟩ ξ|
        have hne : s.Nonempty := Finset.Nonempty.image ⟨⟨0, by positivity⟩, Finset.mem_univ _⟩ _
        refine ⟨s.max' hne, (Finset.max'_lt_iff s hne).mpr fun x hx => ?_,
          (abs_nonneg _).trans (Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0,
            by positivity⟩))),
          fun r => Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hno r
      obtain ⟨B, hBlt, hB0, hBr⟩ := hbd
      have href := tentFn_refine_bound n (fun k => valN n k ξ) (fun k => valN (n + 1) k ξ)
        (fun k => by
          dsimp only [valN]; congr 1; rw [pow_succ]; push_cast
          have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2]) hB0 hBr
      exact (lt_of_le_of_lt href hBlt).not_ge hξ
    have hr_bound : ∀ r : Fin (2 ^ (n + 1)),
        mu0 {ξ | thr ≤ |valN (n + 1) ⟨r.1 + 1, by omega⟩ ξ -
          valN (n + 1) ⟨r.1, by omega⟩ ξ|} ≤
          ENNReal.ofReal (192 * ((2 : ℝ) ^ (3 * n + 3))⁻¹ * (2 : ℝ) ^ n) := fun r => by
      set s0 : ℝ := (r.1 : ℝ) / (2 : ℝ) ^ (n + 1)
      set s1 : ℝ := ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
      have hs0 : s0 ∈ I01 := ⟨by positivity,
        div_le_one_of_le₀ (by simpa using (Nat.cast_le (α := ℝ).mpr r.2.le)) (by positivity)⟩
      have hs1 : s1 ∈ I01 := ⟨by positivity,
        div_le_one_of_le₀ (by simpa using (Nat.cast_le (α :=
          ℝ).mpr (Nat.succ_le_of_lt r.2))) (by positivity)⟩
      let δα : ℕ → ℝ := fun k => 1 * gk k s1 + (-1) * gk k s0
      obtain ⟨hδs, hδae⟩ := gaussSeries_linear 1 (-1) (hgks s1 hs1) (hgks s0 hs0)
      have hinc_ae : (fun ξ => valN (n + 1) ⟨r.1 + 1, by omega⟩ ξ -
          valN (n + 1) ⟨r.1, by omega⟩ ξ) =ᵐ[mu0] gaussSeries δα := by
        filter_upwards [hX0_ae s1 hs1, hX0_ae s0 hs0, hδae] with ξ e1 e0 ed
        change X0 s1 ξ - X0 s0 ξ = _; rw [e1, e0, ed]; ring
      have hvar_eq : ∑' k, (δα k) ^ 2 = ((2 : ℝ) ^ (n + 1)) ^ (-(3 / 2 : ℝ)) := by
        have h1 : (fun k => (δα k) ^ 2) = fun k => (gk k s1 - gk k s0) ^ 2 := by
          ext k; dsimp only [δα]; ring
        have hds : |s1 - s0| = ((2 : ℝ) ^ (n + 1))⁻¹ := by
          have : s1 - s0 = ((2 : ℝ) ^ (n + 1))⁻¹ := by
            dsimp only [s0, s1]; push_cast
            have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
            field_simp [h2]; ring
          rw [this, abs_of_pos (by positivity)]
        rw [h1, (hgkinc s0 hs0 s1 hs1).tsum_eq, hds, Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity)]
      have hvar_sq : (∑' k, (δα k) ^ 2) ^ 2 = ((2 : ℝ) ^ (3 * n + 3))⁻¹ := by
        rw [hvar_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show -(3 / 2 : ℝ) * (2 : ℕ) = -3 by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_ofNat, ← pow_mul,
          show (n + 1) * 3 = 3 * n + 3 by ring]
      have hmom := gaussSeries_moments hδs
      have hmark := mul_meas_ge_le_integral_of_nonneg (μ := mu0)
        (f := fun ξ => (gaussSeries δα ξ) ^ 4)
        (Eventually.of_forall fun _ => by positivity) hmom.2.2.2.2.1 (thr ^ 4)
      have hmeas_eq : mu0 {ξ | thr ≤ |valN (n + 1) ⟨r.1 + 1, by omega⟩ ξ -
          valN (n + 1) ⟨r.1, by omega⟩ ξ|} =
          mu0 {ξ | thr ^ 4 ≤ (gaussSeries δα ξ) ^ 4} :=
        measure_congr (hinc_ae.mono fun ξ hξ => propext (by
          have hξ' : valN (n + 1) ⟨r.1 + 1, by omega⟩ ξ - valN (n + 1) ⟨r.1, by omega⟩ ξ =
              gaussSeries δα ξ := hξ
          change (thr ≤ _) ↔ (thr ^ 4 ≤ _); rw [hξ']
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have : thr ^ 4 ≤ |gaussSeries δα ξ| ^ 4 := pow_le_pow_left₀ hthrp.le h 4
            rwa [show |gaussSeries δα ξ| ^ 4 = (gaussSeries δα ξ) ^ 4 by
              calc |gaussSeries δα ξ| ^ 4 = (|gaussSeries δα ξ| ^ 2) ^ 2 := by ring
                _ = ((gaussSeries δα ξ) ^ 2) ^ 2 := by rw [sq_abs]
                _ = _ := by ring] at this
          · by_contra hlt; push Not at hlt
            have : |gaussSeries δα ξ| ^ 4 < thr ^ 4 :=
              pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)
            have he : |gaussSeries δα ξ| ^ 4 = (gaussSeries δα ξ) ^ 4 := by
              calc |gaussSeries δα ξ| ^ 4 = (|gaussSeries δα ξ| ^ 2) ^ 2 := by ring
                _ = ((gaussSeries δα ξ) ^ 2) ^ 2 := by rw [sq_abs]
                _ = _ := by ring
            linarith))
      rw [hmeas_eq]
      have hreal : (mu0 {ξ | thr ^ 4 ≤ (gaussSeries δα ξ) ^ 4}).toReal ≤
          192 * ((2 : ℝ) ^ (3 * n + 3))⁻¹ * (2 : ℝ) ^ n := by
        have h1 : thr ^ 4 * (mu0 {ξ | thr ^ 4 ≤ (gaussSeries δα ξ) ^ 4}).toReal ≤
            192 * ((2 : ℝ) ^ (3 * n + 3))⁻¹ := by
          rw [← hvar_sq]; exact hmark.trans hmom.2.2.2.2.2
        set p0 : ℝ := (mu0 {ξ | thr ^ 4 ≤ (gaussSeries δα ξ) ^ 4}).toReal
        change thr ^ 4 * p0 ≤ _ at h1
        rw [hthr4] at h1
        have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ n)
        rwa [mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul] at hm
      rw [← ENNReal.ofReal_toReal (measure_ne_top mu0 _)]
      exact ENNReal.ofReal_le_ofReal hreal
    refine ((measure_mono hsub).trans (measure_iUnion_le _)).trans ?_
    simp only [tsum_fintype]
    refine (Finset.sum_le_sum fun r _ => hr_bound r).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : ((2 ^ (n + 1) : ℕ) : ℝ) * (192 * ((2 : ℝ) ^ (3 * n + 3))⁻¹ * (2 : ℝ) ^ n) =
        48 * (1 / 2 : ℝ) ^ n := by
      rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
        show 3 * n + 3 = (n + 1) + n + n + 2 by ring, pow_add, pow_add, pow_add]
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h21 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp [h2, h21]; ring
    rw [heq]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hsum_tail : ∑' n : ℕ,
      mu0 {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤ ‖Yn (n + 1) ξ - Yn n ξ‖} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hstep_tail) ?_)
    have hs : Summable (fun n : ℕ => (192 : ℝ) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 192
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have hbc : ∀ᵐ ξ ∂mu0, ∀ᶠ n in atTop,
      ‖Yn (n + 1) ξ - Yn n ξ‖ < ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
    have := ae_eventually_notMem hsum_tail
    filter_upwards [this] with ξ hξ
    exact hξ.mono fun n hn => not_le.mp hn
  have hq1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hconv_ae : ∀ᵐ ξ ∂mu0, ∃ y : C(I01, ℝ), Tendsto (fun n => Yn n ξ) atTop (𝓝 y) := by
    filter_upwards [hbc] with ξ hξ
    obtain ⟨N, hN⟩ := eventually_atTop.mp hξ
    have hcau : CauchySeq (fun k => Yn (N + k) ξ) :=
      cauchySeq_of_le_geometric ((2 : ℝ) ^ (-(1 / 4 : ℝ)))
        (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ N) hq1 fun k => by
          rw [dist_comm, dist_eq_norm, show N + (k + 1) = N + k + 1 by omega, ← pow_add]
          exact (hN (N + k) (Nat.le_add_right N k)).le
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
    exact ⟨y, (tendsto_add_atTop_iff_nat N).mp (by simpa only [add_comm N] using hy)⟩
  let Yraw : Omega0 → C(I01, ℝ) := fun ξ => limUnder atTop (fun n => Yn n ξ)
  have hYraw_tend : ∀ᵐ ξ ∂mu0, Tendsto (fun n => Yn n ξ) atTop (𝓝 (Yraw ξ)) := by
    filter_upwards [hconv_ae] with ξ ⟨y, hy⟩
    dsimp only [Yraw]; rwa [hy.limUnder_eq]
  have hYraw_aem : AEMeasurable Yraw mu0 :=
    aemeasurable_of_tendsto_metrizable_ae atTop hYn_meas hYraw_tend
  let Y0 : Omega0 → C(I01, ℝ) := hYraw_aem.mk Yraw
  have hY0_meas : Measurable Y0 := hYraw_aem.measurable_mk
  have hY0_tend : ∀ᵐ ξ ∂mu0, Tendsto (fun n => Yn n ξ) atTop (𝓝 (Y0 ξ)) := by
    filter_upwards [hYraw_tend, hYraw_aem.ae_eq_mk] with ξ ht heq
    have heq' : Yraw ξ = Y0 ξ := heq
    rwa [← heq']
  have hY0_zero : ∀ᵐ ξ ∂mu0, Y0 ξ ⟨0, le_rfl, zero_le_one⟩ = 0 := by
    filter_upwards [hY0_tend] with ξ ht
    have hpt : Tendsto (fun n => Yn n ξ ⟨0, le_rfl, zero_le_one⟩) atTop
        (𝓝 (Y0 ξ ⟨0, le_rfl, zero_le_one⟩)) :=
      (continuous_eval_const (⟨0, le_rfl, zero_le_one⟩ : I01)).continuousAt.tendsto.comp ht
    simp only [hYn0] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  have hY0_coord : ∀ t : I01, (fun ξ => Y0 ξ t) =ᵐ[mu0] gaussSeries (fun k => gk k t.1) :=
    fun t => by
      have htail_t : ∀ n : ℕ,
          mu0 {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤ |Yn n ξ t - gaussSeries (fun k =>
            gk k t.1) ξ|} ≤
            ENNReal.ofReal (4 * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) := fun n => by
        obtain ⟨j, lam, hlam, hteq, _⟩ := tentFn_sum n (fun _ => (0 : ℝ)) t
        set s0 : ℝ := (j.1 : ℝ) / (2 : ℝ) ^ n
        set s1 : ℝ := ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hs0 : s0 ∈ I01 := ⟨by positivity,
          div_le_one_of_le₀ (by simpa using (Nat.cast_le (α := ℝ).mpr j.2.le)) (by positivity)⟩
        have hs1 : s1 ∈ I01 := ⟨by positivity,
          div_le_one_of_le₀ (by simpa using (Nat.cast_le (α :=
            ℝ).mpr (Nat.succ_le_of_lt j.2))) (by positivity)⟩
        have hd0 : |s0 - t.1| ≤ ((2 : ℝ) ^ n)⁻¹ := by
          have : s0 - t.1 = -lam * ((2 : ℝ) ^ n)⁻¹ := by
            rw [hteq]; dsimp only [s0, s1]; push_cast
            have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2]; ring
          rw [this, abs_mul, abs_neg, abs_of_nonneg hlam.1, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_left (by positivity) hlam.2
        have hd1 : |s1 - t.1| ≤ ((2 : ℝ) ^ n)⁻¹ := by
          have : s1 - t.1 = (1 - lam) * ((2 : ℝ) ^ n)⁻¹ := by
            rw [hteq]; dsimp only [s0, s1]; push_cast
            have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2]; ring
          rw [this, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam.2), abs_of_pos (by positivity)]
          exact mul_le_of_le_one_left (by positivity) (sub_le_self 1 hlam.1)
        have hpiece : ∀ u ∈ I01, |u - t.1| ≤ ((2 : ℝ) ^ n)⁻¹ →
            mu0 {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤
              |X0 u ξ - gaussSeries (fun k => gk k t.1) ξ|} ≤
              ENNReal.ofReal (2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) := fun u hu hdu => by
          obtain ⟨hδs, hδae⟩ := gaussSeries_linear 1 (-1) (hgks u hu) (hgks t.1 t.2)
          let δα : ℕ → ℝ := fun k => 1 * gk k u + (-1) * gk k t.1
          have hae : (fun ξ => X0 u ξ - gaussSeries (fun k => gk k t.1) ξ) =ᵐ[mu0]
              gaussSeries δα := by
            filter_upwards [hX0_ae u hu, hδae] with ξ eu ed
            rw [eu, ed]; ring
          have hve : ∑' k, (δα k) ^ 2 ≤ ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ n := by
            have h1 : (fun k => (δα k) ^ 2) = fun k => (gk k u - gk k t.1) ^ 2 := by
              ext k; dsimp only [δα]; ring
            rw [h1, (hgkinc t.1 t.2 u hu).tsum_eq]
            refine (Real.rpow_le_rpow (abs_nonneg _) hdu (by norm_num)).trans_eq ?_
            rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 2 : ℝ))) n, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          set thr : ℝ := ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n
          have hthrp : 0 < thr := by positivity
          have hmom := gaussSeries_moments hδs
          have hmark := mul_meas_ge_le_integral_of_nonneg (μ := mu0)
            (f := fun ξ => (gaussSeries δα ξ) ^ 2)
            (Eventually.of_forall fun _ => sq_nonneg _) hmom.1.integrable_sq (thr ^ 2)
          have hmeq : mu0 {ξ | thr ≤ |X0 u ξ - gaussSeries (fun k => gk k t.1) ξ|} =
              mu0 {ξ | thr ^ 2 ≤ (gaussSeries δα ξ) ^ 2} :=
            measure_congr (hae.mono fun ξ hξ => propext (by
              have hξ' : X0 u ξ - gaussSeries (fun k => gk k t.1) ξ = gaussSeries δα ξ := hξ
              change (thr ≤ _) ↔ (thr ^ 2 ≤ _); rw [hξ', ← sq_abs (gaussSeries δα ξ)]
              exact ⟨fun h => pow_le_pow_left₀ hthrp.le h 2,
                fun h => le_of_not_gt fun hlt =>
                  (pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)).not_ge h⟩))
          rw [hmeq, ← ENNReal.ofReal_toReal (measure_ne_top mu0 _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : thr ^ 2 * (mu0 {ξ | thr ^ 2 ≤ (gaussSeries δα ξ) ^ 2}).toReal ≤
              ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ n :=
            hmark.trans (hmom.2.2.1.le.trans hve)
          have hdiv : ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ n / thr ^ 2 ≤ thr := by
            dsimp only [thr]
            have hpow : ∀ r : ℝ, ((2 : ℝ) ^ r) ^ n = (2 : ℝ) ^ (r * n) := fun r => by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ r), ← Real.rpow_mul zero_le_two]
            rw [← pow_mul, hpow, hpow,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_sub zero_lt_two]
            refine Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
          set p0 : ℝ := (mu0 {ξ | thr ^ 2 ≤ (gaussSeries δα ξ) ^ 2}).toReal
          change thr ^ 2 * p0 ≤ _ at h1
          have hle1 : p0 ≤ ((2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ n / thr ^ 2 :=
            (le_div_iff₀' (sq_pos_of_pos hthrp)).mpr h1
          linarith [hle1.trans hdiv, hthrp]
        have hsub : {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤
            |Yn n ξ t - gaussSeries (fun k => gk k t.1) ξ|} ⊆
            {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤
              |X0 s0 ξ - gaussSeries (fun k => gk k t.1) ξ|} ∪
            {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤
              |X0 s1 ξ - gaussSeries (fun k => gk k t.1) ξ|} := fun ξ hξ => by
          change ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤ _ at hξ
          obtain ⟨j', lam', hlam', hteq', hsum'⟩ := tentFn_sum n (fun k => valN n k ξ) t
          have hYn_val : Yn n ξ t = (1 - lam) * X0 s0 ξ + lam * X0 s1 ξ := by
            have happ : Yn n ξ t = ∑ k, valN n k ξ * tentFn n k t := by simp [Yn]
            rw [happ]
            by_cases hjj : j' = j
            · subst hjj
              have hl : lam' = lam := by
                have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
                have e := hteq.symm.trans hteq'
                have : (1 - lam) * (j'.1 : ℝ) + lam * ((j'.1 + 1 : ℕ) : ℝ) =
                    (1 - lam') * (j'.1 : ℝ) + lam' * ((j'.1 + 1 : ℕ) : ℝ) := by
                  have hmul := congrArg (· * (2 : ℝ) ^ n) e
                  rw [add_mul, mul_assoc, div_mul_cancel₀ _ h2, mul_assoc, div_mul_cancel₀ _ h2,
                    add_mul, mul_assoc, div_mul_cancel₀ _ h2, mul_assoc, div_mul_cancel₀ _ h2]
                    at hmul
                  exact hmul
                push_cast at this; linarith
              subst hl; exact hsum'
            · have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
              have e := hteq.symm.trans hteq'
              have he : (j.1 : ℝ) + lam = (j'.1 : ℝ) + lam' := by
                have : (1 - lam) * (j.1 : ℝ) + lam * ((j.1 + 1 : ℕ) : ℝ) =
                    (1 - lam') * (j'.1 : ℝ) + lam' * ((j'.1 + 1 : ℕ) : ℝ) := by
                  have hmul := congrArg (· * (2 : ℝ) ^ n) e
                  rw [add_mul, mul_assoc, div_mul_cancel₀ _ h2, mul_assoc, div_mul_cancel₀ _ h2,
                    add_mul, mul_assoc, div_mul_cancel₀ _ h2, mul_assoc, div_mul_cancel₀ _ h2]
                    at hmul
                  exact hmul
                push_cast at this; linarith
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with h | h
              · have hj1 : j'.1 + 1 = j.1 := by
                  by_contra hne
                  have : (j'.1 : ℝ) + 2 ≤ (j.1 : ℝ) := by exact_mod_cast (show j'.1 + 2 ≤ j.1 by
                    omega)
                  linarith [hlam.1, hlam'.2]
                have hl0 : lam = 0 := by
                  have : (j'.1 : ℝ) + 1 = (j.1 : ℝ) := by exact_mod_cast hj1
                  linarith [hlam.1, hlam'.2]
                have hl1 : lam' = 1 := by
                  have : (j'.1 : ℝ) + 1 = (j.1 : ℝ) := by exact_mod_cast hj1
                  linarith
                rw [hsum', hl0, hl1]; simp [valN, s0, hj1]
              · have hj1 : j.1 + 1 = j'.1 := by
                  by_contra hne
                  have : (j.1 : ℝ) + 2 ≤ (j'.1 : ℝ) := by exact_mod_cast (show j.1 + 2 ≤ j'.1 by
                    omega)
                  linarith [hlam'.1, hlam.2]
                have hl1 : lam = 1 := by
                  have : (j.1 : ℝ) + 1 = (j'.1 : ℝ) := by exact_mod_cast hj1
                  linarith [hlam'.1, hlam.2]
                have hl0 : lam' = 0 := by
                  have : (j.1 : ℝ) + 1 = (j'.1 : ℝ) := by exact_mod_cast hj1
                  linarith
                rw [hsum', hl0, hl1]; simp [valN, s1, ← hj1]
          rw [hYn_val, show (1 - lam) * X0 s0 ξ + lam * X0 s1 ξ - gaussSeries (fun k =>
            gk k t.1) ξ =
            (1 - lam) * (X0 s0 ξ - gaussSeries (fun k => gk k t.1) ξ) +
            lam * (X0 s1 ξ - gaussSeries (fun k => gk k t.1) ξ) by ring] at hξ
          have htri := (abs_add_le
            ((1 - lam) * (X0 s0 ξ - gaussSeries (fun k => gk k t.1) ξ))
            (lam * (X0 s1 ξ - gaussSeries (fun k => gk k t.1) ξ)))
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlam.2), abs_of_nonneg hlam.1] at htri
          by_contra hnor
          simp only [mem_union, mem_ofPred, not_or, not_le] at hnor
          set c0 := ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n
          have hlt_c : (1 - lam) * |X0 s0 ξ - gaussSeries (fun k => gk k t.1) ξ| +
              lam * |X0 s1 ξ - gaussSeries (fun k => gk k t.1) ξ| < c0 := by
            rcases eq_or_lt_of_le hlam.1 with hl0 | hlp
            · rw [← hl0, sub_zero, one_mul, zero_mul, add_zero]; exact hnor.1
            · have h1 := mul_le_mul_of_nonneg_left hnor.1.le (sub_nonneg.mpr hlam.2)
              have h2 := mul_lt_mul_of_pos_left hnor.2 hlp
              linarith
          exact (hξ.trans htri).not_gt hlt_c
        refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
        refine (add_le_add (hpiece s0 hs0 hd0) (hpiece s1 hs1 hd1)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      have hst : ∑' n : ℕ, mu0 {ξ | ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n ≤
          |Yn n ξ t - gaussSeries (fun k => gk k t.1) ξ|} ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum htail_t) ?_)
        have hs : Summable (fun n : ℕ => 4 * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) :=
          (summable_geometric_of_lt_one (by positivity) hq1).mul_left 4
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
        exact ENNReal.ofReal_lt_top
      filter_upwards [hY0_tend, ae_eventually_notMem hst] with ξ ht hclose
      have hpt1 : Tendsto (fun n => Yn n ξ t) atTop (𝓝 (Y0 ξ t)) :=
        (continuous_eval_const t).continuousAt.tendsto.comp ht
      have hpt2 : Tendsto (fun n => Yn n ξ t) atTop (𝓝 (gaussSeries (fun k => gk k t.1) ξ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hclose
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1) ε hε
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have h1 := not_le.mp (hN₁ n ((le_max_left _ _).trans hn))
        have h2 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n < ε := by
          have h20 := hN₂ n ((le_max_right _ _).trans hn)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h20
        rw [Real.dist_eq]; exact h1.trans h2
      exact tendsto_nhds_unique hpt1 hpt2
  let toPath : C(I01, ℝ) → OMA.S_mo_405499.PathSpace 1 1 :=
    fun y => ⟨fun t _ => y t, continuous_pi fun _ => y.continuous⟩
  have htoPath_cont : Continuous toPath := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun _ => continuous_eval.comp (continuous_fst.prodMk continuous_snd)
  let Y : Omega0 → OMA.S_mo_405499.PathSpace 1 1 := toPath ∘ Y0
  have hY_meas : Measurable Y := htoPath_cont.measurable.comp hY0_meas
  let P : Measure (OMA.S_mo_405499.PathSpace 1 1) := mu0.map Y
  have hP_prob : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hY_meas.aemeasurable
  have hP_zero : ∀ᵐ ω ∂P, ω ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    rw [ae_map_iff hY_meas.aemeasurable
      (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet]
    filter_upwards [hY0_zero] with ξ hξ
    ext i; exact hξ
  have hP_gp : IsGaussianProcess
      (fun (q : I01 × Fin 1) (ω : OMA.S_mo_405499.PathSpace 1 1) => ω q.1 q.2) P := by
    refine ⟨fun I => ⟨isGaussian_of_isGaussian_map fun L => ?_⟩⟩
    have hproj_m : Measurable (fun ω : OMA.S_mo_405499.PathSpace 1 1 =>
        fun q : I => ω q.1.1 q.1.2) :=
      measurable_pi_lambda _ fun q =>
        (Continuous.comp (continuous_apply q.1.2) (continuous_eval_const q.1.1) :
          Continuous fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω q.1.1 q.1.2).measurable
    have hmapI : P.map (fun ω => I.restrict (fun q => ω q.1 q.2)) =
        mu0.map (fun ξ (q : I) => Y0 ξ q.1.1) :=
      Measure.map_map hproj_m hY_meas
    have hlin_L : ∀ u : I → ℝ, L u = ∑ q : I, L (Pi.single q 1) * u q := fun u => by
      conv_lhs => rw [show u = ∑ q : I, u q • Pi.single q (1 : ℝ) by
        ext q'; simp [Pi.single_apply]]
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    let c : I → ℝ := fun q => L (Pi.single q 1)
    obtain ⟨hsumL, haeL⟩ := gaussSeries_finset_sum Finset.univ c
      (fun q k => gk k q.1.1.1) (fun q _ => hgks q.1.1.1 q.1.1.2)
    have hLY_ae : (fun ξ => L (fun q : I => Y0 ξ q.1.1)) =ᵐ[mu0]
        gaussSeries (fun k => ∑ q : I, c q * gk k q.1.1.1) := by
      have hall : ∀ᵐ ξ ∂mu0, ∀ q : I, Y0 ξ q.1.1 = gaussSeries (fun k => gk k q.1.1.1) ξ :=
        eventually_all.mpr fun q => hY0_coord q.1.1
      filter_upwards [hall, haeL] with ξ h1 h2
      rw [hlin_L, h2]
      exact Finset.sum_congr rfl fun q _ => by rw [h1 q]
    let vL : NNReal := ⟨∑' k, (∑ q : I, c q * gk k q.1.1.1) ^ 2,
      tsum_nonneg fun _ => sq_nonneg _⟩
    have hmapL : (P.map (fun ω => I.restrict (fun q => ω q.1 q.2))).map L =
        gaussianReal 0 vL := by
      have hYm : Measurable (fun ξ (q : I) => Y0 ξ q.1.1) :=
        measurable_pi_lambda _ fun q =>
          (continuous_eval_const q.1.1).measurable.comp hY0_meas
      rw [hmapI, Measure.map_map L.continuous.measurable hYm]
      exact (Measure.map_congr hLY_ae).trans (gaussSeries_map hsumL)
    rw [hmapL]; exact isGaussian_gaussianReal 0 vL
  have hP_mean : ∀ (t : I01) (i : Fin 1), ∫ ω, ω t i ∂P = 0 := fun t i => by
    have hm : Measurable (fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω t i) :=
      (Continuous.comp (continuous_apply i) (continuous_eval_const t) :
        Continuous fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω t i).measurable
    rw [integral_map hY_meas.aemeasurable hm.aestronglyMeasurable]
    change ∫ ξ, Y0 ξ t ∂mu0 = 0
    rw [integral_congr_ae (hY0_coord t)]
    exact (gaussSeries_moments (hgks t.1 t.2)).2.1
  have hP_cov : ∀ (s t : I01) (i j : Fin 1),
      covariance (fun ω => ω s i) (fun ω => ω t j) P =
        if i = j then
          ((s : ℝ) ^ (2 * H0) + (t : ℝ) ^ (2 * H0) - |(s : ℝ) - (t : ℝ)| ^ (2 * H0)) / 2
        else 0 := fun s t i j => by
    have hij : i = j := Subsingleton.elim i j
    rw [if_pos hij, show (2 : ℝ) * H0 = 3 / 2 by unfold H0; norm_num]
    have hms : Measurable (fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω s i) :=
      (Continuous.comp (continuous_apply i) (continuous_eval_const s) :
        Continuous fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω s i).measurable
    have hmt : Measurable (fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω t j) :=
      (Continuous.comp (continuous_apply j) (continuous_eval_const t) :
        Continuous fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω t j).measurable
    rw [covariance_map hms.aestronglyMeasurable hmt.aestronglyMeasurable hY_meas.aemeasurable]
    have hcov_eq : covariance ((fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω s i) ∘ Y)
        ((fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω t j) ∘ Y) mu0 =
        covariance (gaussSeries (fun k => gk k s.1)) (gaussSeries (fun k => gk k t.1)) mu0 := by
      rw [covariance, covariance]
      have hs' : ((fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω s i) ∘ Y) =ᵐ[mu0]
          gaussSeries (fun k => gk k s.1) := hY0_coord s
      have ht' : ((fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω t j) ∘ Y) =ᵐ[mu0]
          gaussSeries (fun k => gk k t.1) := hY0_coord t
      rw [integral_congr_ae hs', integral_congr_ae ht']
      refine integral_congr_ae ?_
      filter_upwards [hs', ht'] with ξ h1 h2
      rw [h1, h2]
    rw [hcov_eq, gaussSeries_cov (hgks s.1 s.2) (hgks t.1 t.2), (hgkpol s.1 s.2 t.1 t.2).tsum_eq]
  exact ⟨P, hP_prob, hP_zero, hP_gp, hP_mean, hP_cov⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405499.main) := by
  intro hmain
  let _ : MeasurableSpace (OMA.S_mo_405499.PathSpace 1 1) := borel _
  have _ : BorelSpace (OMA.S_mo_405499.PathSpace 1 1) := ⟨rfl⟩
  obtain ⟨P, hP⟩ := exists_fbm_law
  obtain ⟨e, f, Kseq, mseq, he, heo, hecomp, hfi, hfc, hKmono, hfell⟩ := exists_bad_onb
  have hONB : OMA.S_mo_405499.IsContinuousPhiONB H0 1 e := ⟨he, heo, hecomp⟩
  have hΦf : ContinuousOn (OMA.S_mo_405499.phiOp H0 1 f) I01 := phiOp_continuousOn hfc
  have hΦK : ∀ K : ℕ, ContinuousOn
      (OMA.S_mo_405499.phiOp H0 1 (OMA.S_mo_405499.phiPartialSum H0 1 e f K)) I01 := fun K =>
    phiOp_continuousOn (continuousOn_finsetSum (Finset.range K)
      fun k _ => continuousOn_const.mul (he k).2)
  let tHalf : I01 := ⟨1 / 2, half_mem_I01⟩
  let evalHalf : OMA.S_mo_405499.PathSpace 1 1 → ℝ := fun ω => ω tHalf 0
  have heval_cont : Continuous evalHalf :=
    (continuous_apply 0).comp (continuous_eval_const tHalf)
  let X : OMA.S_mo_405499.PathSpace 1 1 → ℝ := fun ω => Real.cos (evalHalf ω)
  have hXc : Continuous X := Real.continuous_cos.comp heval_cont
  have hXb : ∃ M : ℝ, ∀ ω, |X ω| ≤ M := ⟨1, fun ω => Real.abs_cos_le_one _⟩
  obtain ⟨p, hp0, htend⟩ := @hmain H0 1 zero_lt_one 1 (by unfold H0; norm_num)
    (by unfold H0; norm_num) le_rfl (borel _) (@BorelSpace.mk _ _ (borel _) rfl)
    P hP e hONB f hfi hfc hΦf hΦK X hXc hXb
  have hprob : IsProbabilityMeasure P := hP.1
  have hdiff_j : ∀ j (ω : OMA.S_mo_405499.PathSpace 1 1),
      |OMA.S_mo_405499.translateOp H0 1 1
          (OMA.S_mo_405499.phiPartialSum H0 1 e f (Kseq j)) (hΦK (Kseq j)) X ω -
        OMA.S_mo_405499.translateOp H0 1 1 f hΦf X ω| =
      2 * |Real.cos (evalHalf ω + ell f)| := fun j ω => by
    have hsh : OMA.S_mo_405499.phiOp H0 1
        (OMA.S_mo_405499.phiPartialSum H0 1 e f (Kseq j)) (1 / 2) =
        ell f + (2 * (mseq j : ℝ) + 1) * Real.pi := by
      have hfj : OMA.S_mo_405499.phiOp H0 1
          (OMA.S_mo_405499.phiPartialSum H0 1 e f (Kseq j)) (1 / 2) - ell f =
          (2 * (mseq j : ℝ) + 1) * Real.pi := hfell j
      linarith
    change |Real.cos (evalHalf ω +
        OMA.S_mo_405499.phiOp H0 1 (OMA.S_mo_405499.phiPartialSum H0 1 e f (Kseq j)) (1 / 2)) -
      Real.cos (evalHalf ω + ell f)| = _
    rw [hsh, show evalHalf ω + (ell f + (2 * (mseq j : ℝ) + 1) * Real.pi) =
      (evalHalf ω + ell f + Real.pi) + (mseq j : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_add_pi,
      show -Real.cos (evalHalf ω + ell f) - Real.cos (evalHalf ω + ell f) =
        -(2 * Real.cos (evalHalf ω + ell f)) by ring,
      abs_neg, abs_mul, abs_of_pos zero_lt_two]
  let S : Set (OMA.S_mo_405499.PathSpace 1 1) :=
    evalHalf ⁻¹' Ioo (-ell f - 1 / 2) (-ell f + 1 / 2)
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage heval_cont.measurable
  have hS_ge : ∀ ω ∈ S, (1 : ℝ) ≤ 2 * |Real.cos (evalHalf ω + ell f)| := fun ω hω => by
    have hab : |evalHalf ω + ell f| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hpi3 : (1 / 2 : ℝ) ≤ Real.pi / 3 := by linarith [Real.two_le_pi]
    have hc : Real.cos (Real.pi / 3) ≤ Real.cos |evalHalf ω + ell f| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) (hab.trans hpi3)
    rw [Real.cos_abs, Real.cos_pi_div_three] at hc
    linarith [le_abs_self (Real.cos (evalHalf ω + ell f))]
  have hPS_pos : 0 < P S := by
    have hmap : P.map evalHalf =
        gaussianReal (∫ ω, evalHalf ω ∂P) (variance evalHalf P).toNNReal := by
      let I0 : Finset (I01 × Fin 1) := {(tHalf, 0)}
      let rI : OMA.S_mo_405499.PathSpace 1 1 → (I0 → ℝ) :=
        fun ω => I0.restrict (fun q => ω q.1 q.2)
      have hrI : Measurable rI := measurable_pi_lambda _ fun q =>
        (Continuous.comp (continuous_apply q.1.2) (continuous_eval_const q.1.1) :
          Continuous fun ω : OMA.S_mo_405499.PathSpace 1 1 => ω q.1.1 q.1.2).measurable
      let L : (I0 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj ⟨(tHalf, 0), Finset.mem_singleton_self _⟩
      have hI := hP.2.2.1.hasGaussianLaw I0
      have hL := (@IsGaussian.map_eq_gaussianReal _ _ _ _ _ (P.map rI) hI.isGaussian_map) L
      rw [Measure.map_map L.continuous.measurable hrI,
        integral_map hrI.aemeasurable L.continuous.aestronglyMeasurable,
        variance_map L.continuous.aemeasurable hrI.aemeasurable] at hL
      exact hL
    have hm : ∫ ω, evalHalf ω ∂P = 0 := hP.2.2.2.1 tHalf 0
    have hvar : variance evalHalf P = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
      have hc := hP.2.2.2.2 tHalf tHalf 0 0
      rw [covariance_self heval_cont.measurable.aemeasurable, if_pos rfl,
        sub_self, abs_zero, show (2 : ℝ) * H0 = 3 / 2 by unfold H0; norm_num,
        Real.zero_rpow (by norm_num)] at hc
      change variance evalHalf P = _; dsimp only [tHalf] at hc; linarith
    have hv_ne : Real.toNNReal (variance evalHalf P) ≠ 0 := by
      rw [hvar]; exact (Real.toNNReal_pos.mpr (by positivity)).ne'
    rw [← Measure.map_apply heval_cont.measurable measurableSet_Ioo, hmap, hm,
      gaussianReal_of_var_ne_zero 0 hv_ne, withDensity_apply _ measurableSet_Ioo]
    have hpos : 0 < ∫⁻ x in Ioo (-ell f - 1 / 2) (-ell f + 1 / 2),
        gaussianPDF 0 (Real.toNNReal (variance evalHalf P)) x := by
      rw [lintegral_pos_iff_support (measurable_gaussianPDF _ _)]
      have hsupp : Function.support (gaussianPDF 0 (Real.toNNReal (variance evalHalf P))) =
          Set.univ :=
        Set.eq_univ_of_forall fun x => (gaussianPDF_pos 0 hv_ne x).ne'
      rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos
  let gj : ℕ → OMA.S_mo_405499.PathSpace 1 1 → ℝ := fun j ω =>
    OMA.S_mo_405499.translateOp H0 1 1
      (OMA.S_mo_405499.phiPartialSum H0 1 e f (Kseq j)) (hΦK (Kseq j)) X ω -
    OMA.S_mo_405499.translateOp H0 1 1 f hΦf X ω
  have hsub_tend : Tendsto (fun j => eLpNorm (gj j) p P) atTop (𝓝 0) :=
    htend.comp hKmono.tendsto_atTop
  have hge_c : ∃ c : ENNReal, 0 < c ∧ ∀ j, c ≤ eLpNorm (gj j) p P := by
    refine ⟨eLpNorm (S.indicator fun _ => (1 : ℝ)) p P, ?_, fun j =>
      eLpNorm_mono fun ω => ?_⟩
    · rw [eLpNorm_indicator_const' hSm hPS_pos.ne' hp0.ne', enorm_one, one_mul]
      exact ENNReal.rpow_pos hPS_pos (measure_ne_top P S)
    · by_cases hω : ω ∈ S
      · rw [indicator_of_mem hω, norm_one, Real.norm_eq_abs, hdiff_j j ω]
        exact hS_ge ω hω
      · rw [indicator_of_notMem hω, norm_zero]; exact norm_nonneg _
  obtain ⟨c, hc0, hcle⟩ := hge_c
  exact not_le_of_gt hc0 (ge_of_tendsto' hsub_tend hcle)

end
