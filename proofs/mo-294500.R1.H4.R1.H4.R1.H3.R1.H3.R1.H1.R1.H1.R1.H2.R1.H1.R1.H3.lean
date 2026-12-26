import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Metric Set
open scoped FourierTransform RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def char (t : ℝ) : ℂ := Real.fourierChar t

private theorem continuous_char : Continuous char :=
  continuous_subtype_val.comp Real.continuous_fourierChar

private theorem norm_char (t : ℝ) : ‖char t‖ = 1 :=
  Circle.norm_coe _

private theorem char_add (a b : ℝ) : char (a + b) = char a * char b := by
  simp only [char, AddChar.map_add_eq_mul, Circle.coe_mul]

private def horiz {d : ℕ} (x : Euc (d + 1)) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d => x i.castSucc)

private theorem horiz_norm {d : ℕ} (x : Euc (d + 1)) : ‖horiz x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  have h : ∑ j : Fin d, (horiz x j) ^ 2 = ∑ j : Fin d, (x j.castSucc) ^ 2 := rfl
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

private def pt {d : ℕ} (φ : Euc d → ℝ) (u : Euc d) : Euc (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private theorem measurable_pt {d : ℕ} {φ : Euc d → ℝ} (hφ : Measurable φ) :
    Measurable (pt φ) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hφ
  · simpa only [Fin.snoc_castSucc] using
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable

private theorem fourier_windowed_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]
    {a : Z → E} (ha : Measurable a) {g : Z → ℂ} (hg : Measurable g) (hgi : Integrable g ν)
    {W : E → ℂ} (hW : Measurable W) (hWi : Integrable W) (ξ : E) :
    𝓕⁻ (fun x => W x * ∫ z, char (-⟪x, a z⟫) * g z ∂ν) ξ =
      ∫ z, 𝓕⁻ W (ξ - a z) * g z ∂ν := by
  let K : E → Z → ℂ := fun x z => char ⟪x, ξ - a z⟫ * W x * g z
  have hK : Integrable (Function.uncurry K) (volume.prod ν) := by
    refine (hWi.norm.mul_prod hgi.norm).mono ?_ ?_
    · exact (((continuous_char.measurable.comp
        (measurable_fst.inner (measurable_const.sub (ha.comp measurable_snd)))).mul
        (hW.comp measurable_fst)).mul (hg.comp measurable_snd)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro p
      simp [K, Function.uncurry, norm_mul, norm_char]
  have hx (x : E) :
      char ⟪x, ξ⟫ * (W x * ∫ z, char (-⟪x, a z⟫) * g z ∂ν) = ∫ z, K x z ∂ν := by
    rw [← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [K]
    rw [show ⟪x, ξ - a z⟫ = ⟪x, ξ⟫ + (-⟪x, a z⟫) by rw [inner_sub_right, sub_eq_add_neg],
      char_add]
    ring
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  change (∫ x, char ⟪x, ξ⟫ * (W x * ∫ z, char (-⟪x, a z⟫) * g z ∂ν)) =
    ∫ z, (∫ x, char ⟪x, ξ - a z⟫ * W x) * g z ∂ν
  simp_rw [hx]
  rw [integral_integral_swap hK]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact integral_mul_const _ _

private theorem inv_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : E → ℂ) {R : ℝ} (hR : R ≠ 0) (ξ : E) :
    𝓕⁻ (fun x => W (R⁻¹ • x)) ξ =
      |R ^ Module.finrank ℝ E| • 𝓕⁻ W (R • ξ) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  rw [← Measure.integral_comp_inv_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hR, one_mul]

private theorem main_support
    (d : ℕ) (W : SchwartzMap (Euc (d + 1)) ℂ)
    (hW : Function.support (𝓕⁻ (W : Euc (d + 1) → ℂ)) ⊆ closedBall 0 1)
    (φ : Euc d → ℝ) (hφ : ContinuousOn φ (ball (0 : Euc d) 1))
    (g : Euc d → ℂ) (hg : Measurable g) (hgle : ∀ u ∈ ball (0 : Euc d) (1 / 2), ‖g u‖ ≤ 1)
    (U V : Set (Euc d)) (hU : MeasurableSet U) (hU' : U ⊆ ball (0 : Euc d) (1 / 2))
    (hV : MeasurableSet V) (hV' : V ⊆ ball (0 : Euc d) (1 / 2))
    (c : Euc d) (b : ℝ) (hband : ∀ u ∈ U, ∀ v ∈ V, ‖(u + v) - c‖ ≤ b)
    (R : ℝ) (hR : 1 ≤ R) :
    let F : Euc (d + 1) → ℂ := fun x =>
      (∫ u in U, char (-⟪x, pt φ u⟫) * g u) * (∫ v in V, char (-⟪x, pt φ v⟫) * g v)
    Measurable F ∧ Integrable (fun x => W (R⁻¹ • x) * F x) ∧
      ∀ ξ : Euc (d + 1), b + R⁻¹ < ‖horiz ξ - c‖ →
        𝓕⁻ (fun x => W (R⁻¹ • x) * F x) ξ = 0 := by
  classical
  dsimp only
  let D := Euc d
  let E := Euc (d + 1)
  let μ : Measure D := volume.restrict U
  let ν : Measure D := volume.restrict V
  have hUb : volume U < ⊤ := (measure_mono hU').trans_lt measure_ball_lt_top
  have hVb : volume V < ⊤ := (measure_mono hV').trans_lt measure_ball_lt_top
  have : IsFiniteMeasure μ := ⟨by simpa [μ, hU] using hUb⟩
  have : IsFiniteMeasure ν := ⟨by simpa [ν, hV] using hVb⟩
  have hμ : ∀ᵐ x ∂μ, x ∈ U := ae_restrict_mem hU
  have hν : ∀ᵐ x ∂ν, x ∈ V := ae_restrict_mem hV
  let φ' := (ball (0 : D) 1).indicator φ
  have hφ' : Measurable φ' :=
    hφ.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
  have hφeq (u : D) (hu : u ∈ ball (0 : D) (1 / 2)) : φ' u = φ u :=
    indicator_of_mem (ball_subset_ball (by norm_num) hu) _
  let a : D × D → E := fun z => pt φ' z.1 + pt φ' z.2
  have ha : Measurable a :=
    ((measurable_pt hφ').comp measurable_fst).add ((measurable_pt hφ').comp measurable_snd)
  let G : D × D → ℂ := fun z => g z.1 * g z.2
  have hG : Measurable G := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have hGi : Integrable G (μ.prod ν) :=
    (Integrable.of_bound hg.aestronglyMeasurable 1 (hμ.mono fun u hu => hgle u (hU' hu))).mul_prod
      (Integrable.of_bound hg.aestronglyMeasurable 1 (hν.mono fun v hv => hgle v (hV' hv)))
  let f : E → ℂ := fun x => ∫ z, char (-⟪x, a z⟫) * G z ∂(μ.prod ν)
  have hf_eq (x : E) : f x =
      (∫ u in U, char (-⟪x, pt φ u⟫) * g u) * (∫ v in V, char (-⟪x, pt φ v⟫) * g v) := by
    have heq (y : D) (hy : y ∈ ball (0 : D) (1 / 2)) :
        char (-⟪x, pt φ' y⟫) * g y = char (-⟪x, pt φ y⟫) * g y := by
      simp only [pt, hφeq y hy]
    rw [← integral_congr_ae (hμ.mono fun y hy => heq y (hU' hy)),
      ← integral_congr_ae (hν.mono fun y hy => heq y (hV' hy)), ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [a, G, inner_add_right, neg_add, char_add]
    ring
  simp_rw [← hf_eq]
  have hf : Measurable f := by
    have hm : Measurable (fun z : E × (D × D) => char (-⟪z.1, a z.2⟫) * G z.2) :=
      (continuous_char.measurable.comp (measurable_fst.inner (ha.comp measurable_snd)).neg).mul
        (hG.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  let W' : E → ℂ := fun x => W (R⁻¹ • x)
  have hRm : 0 < R := zero_lt_one.trans_le hR
  have hW'm : Measurable W' := W.continuous.measurable.comp (measurable_const_smul _)
  have hW'i : Integrable W' := W.integrable.comp_smul (inv_ne_zero hRm.ne')
  have hfi (x : E) : ‖f x‖ ≤ ∫ z, ‖G z‖ ∂(μ.prod ν) := by
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul, norm_char, one_mul])
  let mG : ℝ := ∫ z, ‖G z‖ ∂(μ.prod ν)
  have hmG : 0 ≤ mG := integral_nonneg (fun _ => norm_nonneg _)
  have hW'f : Integrable (fun x => W' x * f x) := by
    refine (hW'i.norm.mul_const mG).mono (hW'm.mul hf).aestronglyMeasurable ?_
    filter_upwards [] with x
    change ‖W' x * f x‖ ≤ ‖‖W' x‖ * mG‖
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hmG)]
    exact mul_le_mul_of_nonneg_left (hfi x) (norm_nonneg _)
  refine ⟨hf, hW'f, ?_⟩
  intro ξ hξ
  change 𝓕⁻ (fun x => W' x * f x) ξ = 0
  rw [fourier_windowed_integral ha hG hGi hW'm hW'i]
  refine integral_eq_zero_of_ae ?_
  have hUV : ∀ᵐ z ∂(μ.prod ν), z.1 ∈ U ∧ z.2 ∈ V := by
    have hm : MeasurableSet {z : D × D | z.1 ∈ U ∧ z.2 ∈ V} :=
      (hU.preimage measurable_fst).inter (hV.preimage measurable_snd)
    exact (Measure.ae_prod_iff_ae_ae hm).2
      (hμ.mono fun u hu => hν.mono fun v hv => ⟨hu, hv⟩)
  filter_upwards [hUV] with z hz
  rw [inv_scaled (W : E → ℂ) hRm.ne']
  have hhor : horiz ξ - c =
      horiz (ξ - a z) + ((z.1 + z.2) - c) := by
    ext i
    change ξ i.castSucc - c i =
      ξ i.castSucc -
        (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp z.1) (φ' z.1) i.castSucc +
         Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp z.2) (φ' z.2) i.castSucc) + (z.1 i + z.2 i - c i)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    ring
  have hh := (norm_add_le (horiz (ξ - a z)) ((z.1 + z.2) - c))
  have hfar : R⁻¹ < ‖ξ - a z‖ := by
    have hle := horiz_norm (ξ - a z)
    rw [hhor] at hξ
    linarith [hband z.1 hz.1 z.2 hz.2]
  have hfar' : R • (ξ - a z) ∉ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRm, not_le,
      ← inv_lt_iff_one_lt_mul₀' hRm]
    exact hfar
  have hz0 : 𝓕⁻ (W : E → ℂ) (R • (ξ - a z)) = 0 := by
    by_contra hn
    exact hfar' (hW hn)
  rw [hz0, smul_zero, zero_mul]
  rfl

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := main_support
