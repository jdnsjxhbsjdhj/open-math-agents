import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The sum of two separated graph patches has bounded density by polar
slicing. Gaussian regularization gives the Fourier bound for that density.
-/

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

open OMA.S_mo_294500

open MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform Topology

private noncomputable def pt {d : ℕ} (E : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) ((1 / 2 : ℝ) * ‖u‖ ^ 2 + E u))

private noncomputable def wave {n : ℕ} (x y : Space n) : ℂ :=
  Real.fourierChar (-⟪x, y⟫)

private lemma measurable_pt {d : ℕ} {E : Space d → ℝ} (hE : Measurable E) :
    Measurable (pt E) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using
      (show Measurable (fun c : Space d => (1 / 2 : ℝ) * ‖c‖ ^ 2 + E c) from
        (measurable_const.mul (measurable_norm.pow_const 2)).add hE)
  · simpa only [Fin.snoc_castSucc] using
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable

private lemma wave_add {n : ℕ} (x y z : Space n) :
    wave x (y + z) = wave x y * wave x z := by
  simp only [wave, inner_add_right, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

private lemma measurable_wave {n : ℕ} : Measurable (fun z : Space n × Space n => wave z.1 z.2) :=
  by
    simp only [wave, Real.fourierChar_apply]
    exact ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_fst.inner continuous_snd).neg))).mul
        continuous_const).cexp.measurable

private lemma norm_wave {n : ℕ} (x y : Space n) : ‖wave x y‖ = 1 :=
  Circle.norm_coe _

private lemma cutoff {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1)) :
    ∃ F : Space d → ℝ, Measurable F ∧
      EqOn F E (ball 0 1) ∧ ContDiffOn ℝ ∞ F (ball 0 1) := by
  let B : Set (Space d) := ball 0 1
  let F := B.indicator E
  have hEq : EqOn F E B := fun _ hx => indicator_of_mem hx _
  refine ⟨F, ?_, hEq, hE.congr hEq⟩
  apply measurable_of_isOpen
  intro W hW
  have hpre : F ⁻¹' W = (B ∩ E ⁻¹' W) ∪ (Bᶜ ∩ {x | (0 : ℝ) ∈ W}) := by
    ext x
    by_cases hx : x ∈ B <;> simp [F, hx]
  rw [hpre]
  refine ((hE.continuousOn.isOpen_inter_preimage isOpen_ball hW).measurableSet).union ?_
  by_cases hw : (0 : ℝ) ∈ W
  · simpa [hw] using (measurableSet_ball : MeasurableSet B).compl
  · simp [hw]

private lemma fderiv_distance {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1))
    (h₂ : ∀ u ∈ ball (0 : Space d) 1, ‖iteratedFDeriv ℝ 2 E u‖ ≤ (1 : ℝ) / 100)
    {u v : Space d} (hu : u ∈ ball 0 1) (hv : v ∈ ball 0 1) :
    ‖fderiv ℝ E u - fderiv ℝ E v‖ ≤ (1 : ℝ) / 100 * ‖u - v‖ := by
  have hcd : ContDiffOn ℝ 1 (fderiv ℝ E) (ball 0 1) :=
    (contDiffOn_infty.mp hE 2).fderiv_of_isOpen isOpen_ball (by norm_num)
  refine (convex_ball (0 : Space d) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hcd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hx))
    (fun x hx => ?_) hv hu
  have hb := h₂ x hx
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hb
  exact hb

private def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : ℝ, 0 < ν → ∃ c : ℝ, 0 < c ∧
    ∀ E : Space d → ℝ, Measurable E → ContDiffOn ℝ ∞ E (ball 0 1) →
      (∀ u ∈ ball (0 : Space d) 1, ∀ v ∈ ball (0 : Space d) 1,
        ‖fderiv ℝ E u - fderiv ℝ E v‖ ≤ (1 : ℝ) / 100 * ‖u - v‖) →
      ∀ U V : Set (Space d), MeasurableSet U → U ⊆ ball 0 (1 / 2) →
        MeasurableSet V → V ⊆ ball 0 (1 / 2) →
        (∀ u ∈ U, ∀ v ∈ V, ν ≤ ‖u - v‖) →
        Measure.map (fun z : Space d × Space d => pt E z.1 + pt E z.2)
          ((volume.restrict U).prod (volume.restrict V)) ≤ ENNReal.ofReal c • volume

private def H2 : Prop :=
  ∀ (d n : ℕ) (μ : Measure (Space d × Space d)), IsFiniteMeasure μ →
    ∀ (T : Space d × Space d → Space n) (g : Space d × Space d → ℂ) (c : ℝ≥0∞),
      Measurable T → Measurable g → (∀ᵐ z ∂μ, ‖g z‖ ≤ 1) →
      Measure.map T μ ≤ c • volume →
      eLpNorm (fun x => ∫ z, wave x (T z) * g z ∂μ) 2 volume ≤
        (c * μ univ) ^ (1 / 2 : ℝ)

private theorem assemble (geom : H1) (fourier : H2) : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro d hd ν hν
  obtain ⟨c, hc, hgeom⟩ := geom d hd ν hν
  let M : ℝ≥0∞ := (volume : Measure (Space d)) (ball 0 (1 / 2))
  let K : ℝ≥0∞ := (ENNReal.ofReal c * (M * M)) ^ (1 / 2 : ℝ)
  have hM : M < ⊤ := measure_ball_lt_top
  have hK : K < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hM.ne hM.ne))
  refine ⟨K.toReal + 1, by positivity, ?_⟩
  intro E hE hjet U V hUm hUs hVm hVs hsep g₁ g₂ hg₁ hg₂ h₁ h₂
  obtain ⟨F, hFm, hFE, hF⟩ := cutoff hE
  have hsmall : ball (0 : Space d) (1 / 2) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have hFderiv : ∀ u ∈ ball (0 : Space d) 1, fderiv ℝ F u = fderiv ℝ E u := by
    intro u hu
    exact (hFE.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu)).fderiv_eq
  have hlip : ∀ u ∈ ball (0 : Space d) 1, ∀ v ∈ ball (0 : Space d) 1,
      ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ (1 : ℝ) / 100 * ‖u - v‖ := by
    intro u hu v hv
    rw [hFderiv u hu, hFderiv v hv]
    exact fderiv_distance hE (hjet 2 le_rfl) hu hv
  let μ : Measure (Space d × Space d) := (volume.restrict U).prod (volume.restrict V)
  let T := fun z : Space d × Space d => pt F z.1 + pt F z.2
  let g := fun z : Space d × Space d => g₁ z.1 * g₂ z.2
  have hμ : μ univ ≤ M * M := by
    dsimp only [μ]
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
    exact mul_le_mul' (measure_mono hUs) (measure_mono hVs)
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt (ENNReal.mul_lt_top hM hM)⟩
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hVs).trans_lt hM⟩
  have hg : ∀ᵐ z ∂μ, ‖g z‖ ≤ 1 := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hUm.prod hVm)] with z hz
    exact (norm_mul _ _).le.trans
      (mul_le_one₀ (h₁ _ (hUs hz.1)) (norm_nonneg _) (h₂ _ (hVs hz.2)))
  have hb := fourier d (d + 1) μ inferInstance T g (ENNReal.ofReal c)
    (((measurable_pt hFm).comp measurable_fst).add ((measurable_pt hFm).comp measurable_snd))
    ((hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd)) hg
    (hgeom F hFm hF hlip U V hUm hUs hVm hVs hsep)
  have hfun : (fun x => ∫ z, wave x (T z) * g z ∂μ) =
      fun x => (∫ u in U, wave x (pt E u) * g₁ u) *
        (∫ v in V, wave x (pt E v) * g₂ v) := by
    funext x
    have hprod : (fun z => wave x (T z) * g z) =
        fun z => (wave x (pt F z.1) * g₁ z.1) * (wave x (pt F z.2) * g₂ z.2) := by
      funext z
      simp only [T, g, wave_add]
      ring
    rw [hprod]
    dsimp only [μ]
    rw [integral_prod_mul (fun u : Space d => wave x (pt F u) * g₁ u)
      (fun v : Space d => wave x (pt F v) * g₂ v)]
    congr 1
    · exact setIntegral_congr_fun hUm fun u hu => by rw [pt, pt, hFE (hsmall (hUs hu))]
    · exact setIntegral_congr_fun hVm fun v hv => by rw [pt, pt, hFE (hsmall (hVs hv))]
  rw [hfun] at hb
  refine hb.trans ((ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hμ) (by norm_num)).trans ?_)
  change K ≤ ENNReal.ofReal (K.toReal + 1)
  conv_lhs => rw [← ENNReal.ofReal_toReal hK.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private noncomputable def graphJoin {d : ℕ} (z : Space d × ℝ) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp z.1) z.2)

private lemma graphJoin_preserving (d : ℕ) :
    MeasurePreserving (@graphJoin d) ((volume : Measure (Space d)).prod volume) volume := by
  have h₁ := (PiLp.volume_preserving_ofLp (Fin d)).prod (MeasurePreserving.id (volume : Measure ℝ))
  have h₂ : MeasurePreserving Prod.swap ((volume : Measure (Fin d → ℝ)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) := Measure.measurePreserving_swap
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have h₃ := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ)
    (Fin.last d)).symm e
  have h := (PiLp.volume_preserving_toLp (Fin (d + 1))).comp (h₃.comp (h₂.comp h₁))
  have heq : @graphJoin d = WithLp.toLp 2 ∘ e.symm ∘ Prod.swap ∘ Prod.map WithLp.ofLp id := by
    funext z
    simp [graphJoin, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  rw [heq]
  exact h

private lemma graphJoin_add {d : ℕ} (a b : Space d) (x y : ℝ) :
    graphJoin (a, x) + graphJoin (b, y) = graphJoin (a + b, x + y) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [graphJoin]

private lemma radial_measure {d : ℕ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hJr : J ⊆ Ioc 0 1) {f f' : ℝ → ℝ} (hf : Measurable f)
    (hder : ∀ x ∈ J, HasDerivAt f (f' x) x) (hinj : InjOn f J)
    {b : ℝ} (hb : 0 < b) (hbound : ∀ x ∈ J, b ≤ f' x)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.volumeIoiPow (d - 1) {r | (r : ℝ) ∈ J ∩ f ⁻¹' A} ≤
      ENNReal.ofReal b⁻¹ * volume A := by
  let L : Set ℝ := J ∩ f ⁻¹' A
  have hL : MeasurableSet L := hJ.inter (hf hA)
  let L' : Set (Ioi (0 : ℝ)) := Subtype.val ⁻¹' L
  have hL' : MeasurableSet L' := measurable_subtype_coe hL
  have himage : Subtype.val '' L' = L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, (hJr hx.1).1⟩, hx, rfl⟩
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul hL
    (fun x hx => (hder x hx.1).hasDerivWithinAt) (hinj.mono inter_subset_left) 1
  simp only [Pi.one_apply, mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hchange
  have hlow : ENNReal.ofReal b * volume L ≤ volume A := by
    calc
      _ = ∫⁻ _ in L, ENNReal.ofReal b := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in L, ENNReal.ofReal |f' x| :=
        setLIntegral_mono' hL fun x hx => ENNReal.ofReal_le_ofReal
          ((hbound x hx.1).trans (le_abs_self _))
      _ = volume (f '' L) := hchange.symm
      _ ≤ volume A := measure_mono fun _ ⟨x, hx, he⟩ => he ▸ hx.2
  change Measure.volumeIoiPow (d - 1) L' ≤ _
  rw [Measure.volumeIoiPow, withDensity_apply _ hL', setLIntegral_subtype measurableSet_Ioi L' (fun x : ℝ => ENNReal.ofReal (x ^ (d - 1))), himage]
  refine (calc
    (∫⁻ x in L, ENNReal.ofReal (x ^ (d - 1))) ≤ ∫⁻ _ in L, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono' hL fun x hx => ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (hJr hx.1).1.le (hJr hx.1).2)
    _ = volume L := by simp).trans ?_
  rw [ENNReal.ofReal_inv_of_pos hb, ← ENNReal.div_eq_inv_mul]
  exact (ENNReal.le_div_iff_mul_le (a := volume L) (b := ENNReal.ofReal b) (c := volume A)
    (Or.inl (ENNReal.ofReal_pos.mpr hb).ne') (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa [mul_comm] using hlow)

private lemma polar_measure {d : ℕ} {S : Set (Space d)}
    (hS : MeasurableSet S) (hzero : (0 : Space d) ∉ S) (C : ℝ≥0∞)
    (h : ∀ θ : sphere (0 : Space d) 1,
      Measure.volumeIoiPow (d - 1) {r : Ioi (0 : ℝ) | (r : ℝ) • (θ : Space d) ∈ S} ≤ C) :
    volume S ≤ C * (volume : Measure (Space d)).toSphere univ := by
  let e := homeomorphUnitSphereProd (Space d)
  let R : Set (sphere (0 : Space d) 1 × Ioi (0 : ℝ)) :=
    {z | (z.2 : ℝ) • (z.1 : Space d) ∈ S}
  have hR : MeasurableSet R :=
    ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst)) hS
  have hpre : Subtype.val '' (e ⁻¹' R) = S := by
    have hr : e ⁻¹' R = Subtype.val ⁻¹' S := by
      ext z
      change (((e z).2 : ℝ) • ((e z).1 : Space d) ∈ S) ↔ ((z : Space d) ∈ S)
      rw [← homeomorphUnitSphereProd_symm_apply_coe, e.symm_apply_apply]
    rw [hr]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      have hz' : z ≠ 0 := fun heq => hzero (heq ▸ hz)
      exact ⟨⟨z, hz'⟩, hz, rfl⟩
  have hmap := (volume : Measure (Space d)).measurePreserving_homeomorphUnitSphereProd
  have hEq : volume S = ((volume : Measure (Space d)).toSphere.prod
      (Measure.volumeIoiPow (d - 1))) R := by
    have hmp : MeasurePreserving e ((volume : Measure (Space d)).comap Subtype.val)
        ((volume : Measure (Space d)).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
      simpa [e, finrank_euclideanSpace_fin] using hmap
    rw [← hmp.measure_preimage hR.nullMeasurableSet,
      comap_subtype_coe_apply (measurableSet_singleton _).compl, hpre]
  rw [hEq, Measure.prod_apply hR]
  exact (lintegral_mono h).trans_eq (by simp)

private noncomputable def midpointHalf {d : ℕ} (s : Space d) : Space d := (1 / 2 : ℝ) • s

private lemma midpointHalf_add_midpointHalf {d : ℕ} (s : Space d) : midpointHalf s + midpointHalf s = s := by
  rw [midpointHalf, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

private lemma midpointHalf_volume (d : ℕ) :
    MeasurePreserving (fun z : Space d × Space d => (z.1 + z.2, z.2 - midpointHalf (z.1 + z.2)))
      ((volume : Measure (Space d)).prod volume) ((volume : Measure (Space d)).prod volume) := by
  let μ : Measure (Space d) := volume
  have h : MeasurePreserving (fun z : Space d × Space d => (z.1, z.2 - midpointHalf z.1))
      (μ.prod μ) (μ.prod μ) := by
    refine (MeasurePreserving.id μ).skew_product (g := fun x y => y - midpointHalf x) ?_ ?_
    · have hmid : Continuous (@midpointHalf d) := continuous_const_smul _
      exact measurable_snd.sub (hmid.measurable.comp measurable_fst)
    · exact Filter.Eventually.of_forall fun x => by
        simpa [sub_eq_add_neg] using (measurePreserving_add_right μ (-midpointHalf x)).map_eq
  exact h.comp (measurePreserving_add_prod μ μ)

private noncomputable def height {d : ℕ} (E : Space d → ℝ) (a w : Space d) : ℝ :=
  ‖a‖ ^ 2 + ‖w‖ ^ 2 + E (a - w) + E (a + w)

private lemma pt_pair {d : ℕ} (E : Space d → ℝ) (s w : Space d) :
    pt E (midpointHalf s - w) + pt E (midpointHalf s + w) = graphJoin (s, height E (midpointHalf s) w) := by
  change graphJoin (midpointHalf s - w, _) + graphJoin (midpointHalf s + w, _) = _
  rw [graphJoin_add, show midpointHalf s - w + (midpointHalf s + w) = s by
    calc
      _ = midpointHalf s + midpointHalf s := by abel
      _ = s := midpointHalf_add_midpointHalf s]
  congr 2
  have hh := parallelogram_law_with_norm ℝ (midpointHalf s) w
  dsimp [height]
  linarith

private lemma radial_height {d : ℕ} {E : Space d → ℝ}
    (hE : ContDiffOn ℝ ∞ E (ball 0 1))
    (hLip : ∀ u ∈ ball (0 : Space d) 1, ∀ v ∈ ball (0 : Space d) 1,
      ‖fderiv ℝ E u - fderiv ℝ E v‖ ≤ (1 : ℝ) / 100 * ‖u - v‖)
    (a θ : Space d) (hθ : ‖θ‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hm : a - r • θ ∈ ball 0 1) (hp : a + r • θ ∈ ball 0 1) :
    ∃ b : ℝ, r ≤ b ∧ HasDerivAt (fun t : ℝ => height E a (t • θ)) b r := by
  have hs := (hasDerivAt_id r).smul_const θ
  have hh : HasDerivAt (fun t : ℝ => t • θ) θ r := by simpa using hs
  have hm' := (((hE.differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds hm)).hasFDerivAt).comp_hasDerivAt r (hh.const_sub a)
  have hp' := (((hE.differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds hp)).hasFDerivAt).comp_hasDerivAt r (hh.const_add a)
  have hLip' := hLip _ hp _ hm
  rw [show a + r • θ - (a - r • θ) = (2 * r) • θ by rw [mul_smul, two_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hθ, mul_one] at hLip'
  have heval := (fderiv ℝ E (a + r • θ) - fderiv ℝ E (a - r • θ)).le_opNorm θ
  rw [hθ, mul_one, sub_apply, Real.norm_eq_abs] at heval
  refine ⟨2 * r + (fderiv ℝ E (a + r • θ) θ - fderiv ℝ E (a - r • θ) θ), ?_, ?_⟩
  · linarith [neg_abs_le (fderiv ℝ E (a + r • θ) θ - fderiv ℝ E (a - r • θ) θ)]
  have hpoly : HasDerivAt (fun t : ℝ => ‖a‖ ^ 2 + t ^ 2) (2 * r) r := by
    simpa [id, pow_one] using ((hasDerivAt_id r).pow 2).const_add (‖a‖ ^ 2)
  have hfun : (fun t => height E a (t • θ)) =
      fun t : ℝ => (‖a‖ ^ 2 + t ^ 2 + E (a - t • θ)) + E (a + t • θ) := by
    funext t
    simp [height, norm_smul, hθ, Real.norm_eq_abs, sq_abs]
  rw [hfun]
  have heq : 2 * r + (fderiv ℝ E (a - r • θ)) (-θ) + (fderiv ℝ E (a + r • θ)) θ =
      2 * r + ((fderiv ℝ E (a + r • θ)) θ - (fderiv ℝ E (a - r • θ)) θ) := by
    rw [map_neg]
    ring
  rw [← heq]
  exact (hpoly.add hm').add hp' 

private theorem geometric : H1 := by
  intro d hd ν hν
  let σ : Measure (sphere (0 : Space d) 1) := (volume : Measure (Space d)).toSphere
  let c : ℝ≥0∞ := ENNReal.ofReal (ν / 2)⁻¹ * σ univ
  have hc : c < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ⟨c.toReal + 1, by positivity, ?_⟩
  intro E hEm hE hLip U V hUm hUs hVm hVs hsep
  let μ : Measure (Space d × Space d) := (volume : Measure (Space d)).prod volume
  let T := fun z : Space d × Space d => pt E z.1 + pt E z.2
  have hTm : Measurable T :=
    ((measurable_pt hEm).comp measurable_fst).add ((measurable_pt hEm).comp measurable_snd)
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply hTm hA, Measure.prod_restrict, Measure.restrict_apply (hTm hA),
    Measure.smul_apply, smul_eq_mul]
  have hsmall : ball (0 : Space d) (1 / 2) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  let Ω : Set (Space d × Space d) :=
    {z | midpointHalf z.1 - z.2 ∈ U ∧ midpointHalf z.1 + z.2 ∈ V ∧
      graphJoin (z.1, height E (midpointHalf z.1) z.2) ∈ A}
  have hcent : Measurable (@midpointHalf d) :=
    (continuous_const_smul (1 / 2 : ℝ)).measurable
  have hminus : Measurable (fun z : Space d × Space d => midpointHalf z.1 - z.2) :=
    (hcent.comp measurable_fst).sub measurable_snd
  have hplus : Measurable (fun z : Space d × Space d => midpointHalf z.1 + z.2) :=
    (hcent.comp measurable_fst).add measurable_snd
  have hh : Measurable (fun z : Space d × Space d => height E (midpointHalf z.1) z.2) := by
    unfold height
    exact ((((measurable_norm.comp (hcent.comp measurable_fst)).pow_const 2).add
      ((measurable_norm.comp measurable_snd).pow_const 2)).add (hEm.comp hminus)).add
      (hEm.comp hplus)
  have hgraphJoin := (graphJoin_preserving d).measurable
  have hΩ : MeasurableSet Ω :=
    (hminus hUm).inter ((hplus hVm).inter ((hgraphJoin.comp (measurable_fst.prodMk hh)) hA))
  have hΩpre : (fun z : Space d × Space d => (z.1 + z.2, z.2 - midpointHalf (z.1 + z.2))) ⁻¹' Ω =
      T ⁻¹' A ∩ U ×ˢ V := by
    ext z
    have h1 : midpointHalf (z.1 + z.2) - (z.2 - midpointHalf (z.1 + z.2)) = z.1 := by
      calc
        _ = midpointHalf (z.1 + z.2) + midpointHalf (z.1 + z.2) - z.2 := by abel
        _ = z.1 := by rw [midpointHalf_add_midpointHalf, add_sub_cancel_right]
    have h2 : midpointHalf (z.1 + z.2) + (z.2 - midpointHalf (z.1 + z.2)) = z.2 := by abel
    have h3 := pt_pair E (z.1 + z.2) (z.2 - midpointHalf (z.1 + z.2))
    rw [h1, h2] at h3
    change (midpointHalf (z.1 + z.2) - (z.2 - midpointHalf (z.1 + z.2)) ∈ U ∧
      midpointHalf (z.1 + z.2) + (z.2 - midpointHalf (z.1 + z.2)) ∈ V ∧ _ ∈ A) ↔
      T z ∈ A ∧ (z.1 ∈ U ∧ z.2 ∈ V)
    rw [h1, h2, ← h3]
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  have hμΩ : μ (T ⁻¹' A ∩ U ×ˢ V) = μ Ω := by
    rw [← hΩpre]
    exact (midpointHalf_volume d).measure_preimage hΩ.nullMeasurableSet
  change μ (T ⁻¹' A ∩ U ×ˢ V) ≤ _
  rw [hμΩ]
  dsimp only [μ]
  rw [Measure.prod_apply hΩ]
  let P := graphJoin ⁻¹' A
  have hP : MeasurableSet P := hgraphJoin hA
  have hslice : ∀ s : Space d, volume (Prod.mk s ⁻¹' Ω) ≤ c * volume (Prod.mk s ⁻¹' P) := by
    intro s
    let a := midpointHalf s
    let S := Prod.mk s ⁻¹' Ω
    let B := Prod.mk s ⁻¹' P
    have hSm : MeasurableSet S := (measurable_const.prodMk measurable_id) hΩ
    have hBm : MeasurableSet B := (measurable_const.prodMk measurable_id) hP
    have hdiff : ∀ w : Space d, a - w - (a + w) = -(2 : ℝ) • w := by
      intro w
      rw [neg_smul, two_smul]
      abel
    have hrange : ∀ w ∈ S, ν / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 := by
      intro w hw
      have hw' : a - w ∈ U ∧ a + w ∈ V ∧ _ ∈ A := hw
      have hsep' := hsep _ hw'.1 _ hw'.2.1
      have ham := hUs hw'.1
      have hap := hVs hw'.2.1
      rw [mem_ball, dist_zero_right] at ham hap
      have htriangle := norm_sub_le (a - w) (a + w)
      rw [hdiff, norm_smul, Real.norm_eq_abs, show |-(2 : ℝ)| = 2 by norm_num] at hsep' htriangle
      exact ⟨by linarith, by linarith⟩
    have hzero : (0 : Space d) ∉ S := by
      intro hz
      have h := (hrange 0 hz).1
      simp at h
      linarith
    refine (polar_measure hSm hzero (ENNReal.ofReal (ν / 2)⁻¹ * volume B) ?_).trans_eq ?_
    · intro θ
      have hθ : ‖(θ : Space d)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using θ.property
      let l := fun r : ℝ => a - r • (θ : Space d)
      let k := fun r : ℝ => a + r • (θ : Space d)
      let J := Icc (ν / 2) 1 ∩ (l ⁻¹' ball 0 1 ∩ k ⁻¹' ball 0 1)
      let f := fun r : ℝ => height E a (r • (θ : Space d))
      have hl : Continuous l := continuous_const.sub (continuous_id.smul continuous_const)
      have hk : Continuous k := continuous_const.add (continuous_id.smul continuous_const)
      have hJ : MeasurableSet J := measurableSet_Icc.inter
        ((hl.measurable measurableSet_ball).inter (hk.measurable measurableSet_ball))
      have hJr : J ⊆ Ioc 0 1 :=
        fun _ hr => ⟨(by positivity : 0 < ν / 2).trans_le hr.1.1, hr.1.2⟩
      have hcv : Convex ℝ J := by
        refine convex_Icc _ _ |>.inter (?_ : Convex ℝ (l ⁻¹' ball 0 1 ∩ k ⁻¹' ball 0 1))
        apply Convex.inter
        · intro x hx y hy b c hb hc hbc
          change a - (b • x + c • y) • (θ : Space d) ∈ ball 0 1
          have heq : a - (b • x + c • y) • (θ : Space d) = b • l x + c • l y := by
            have ha : b • a + c • a = a := by rw [← add_smul, hbc, one_smul]
            calc
              _ = (b • a + c • a) - (b • (x • (θ : Space d)) + c • (y • (θ : Space d))) := by
                rw [ha, add_smul, smul_assoc, smul_assoc]
              _ = _ := by simp only [l, smul_sub]; abel
          rw [heq]
          exact convex_ball _ _ hx hy hb hc hbc
        · intro x hx y hy b c hb hc hbc
          change a + (b • x + c • y) • (θ : Space d) ∈ ball 0 1
          have heq : a + (b • x + c • y) • (θ : Space d) = b • k x + c • k y := by
            have ha : b • a + c • a = a := by rw [← add_smul, hbc, one_smul]
            calc
              _ = (b • a + c • a) + (b • (x • (θ : Space d)) + c • (y • (θ : Space d))) := by
                rw [ha, add_smul, smul_assoc, smul_assoc]
              _ = _ := by simp only [k, smul_add]; abel
          rw [heq]
          exact convex_ball _ _ hx hy hb hc hbc
      have hfm : Measurable f := by
        unfold f height
        exact ((measurable_const.add ((measurable_norm.comp
          (measurable_id.smul measurable_const)).pow_const 2)).add
          (hEm.comp hl.measurable)).add (hEm.comp hk.measurable)
      have hder : ∀ r ∈ J, ν / 2 ≤ deriv f r ∧ HasDerivAt f (deriv f r) r := by
        intro r hr
        obtain ⟨v, hv, h⟩ := radial_height hE hLip a (θ : Space d) hθ (hJr hr).1.le
          hr.2.1 hr.2.2
        rw [h.deriv]
        exact ⟨hr.1.1.trans hv, h⟩
      have hmono : StrictMonoOn f J :=
        strictMonoOn_of_hasDerivWithinAt_pos hcv
          (fun r hr => (hder r hr).2.continuousAt.continuousWithinAt)
          (fun r hr => (hder r (interior_subset hr)).2.hasDerivWithinAt)
          (fun r hr => (by positivity : 0 < ν / 2).trans_le (hder r (interior_subset hr)).1)
      refine (measure_mono ?_).trans (radial_measure (d := d) hJ hJr hfm
        (fun r hr => (hder r hr).2) hmono.injOn (by positivity) (fun r hr => (hder r hr).1) hBm)
      intro r hr
      have hr' : l r ∈ U ∧ k r ∈ V ∧ f r ∈ B := hr
      have hrr := hrange _ hr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.property, hθ, mul_one] at hrr
      exact ⟨⟨hrr, hsmall (hUs hr'.1), hsmall (hVs hr'.2.1)⟩, hr'.2.2⟩
    · dsimp [c, σ]
      ac_rfl
  calc
    (∫⁻ s : Space d, volume (Prod.mk s ⁻¹' Ω)) ≤
        ∫⁻ s : Space d, c * volume (Prod.mk s ⁻¹' P) := lintegral_mono hslice
    _ = c * volume A := by
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left hP), ← Measure.prod_apply hP,
        (graphJoin_preserving d).measure_preimage hA.nullMeasurableSet]
    _ ≤ ENNReal.ofReal (c.toReal + 1) * volume A := by
      apply mul_le_mul' _ le_rfl
      conv_lhs => rw [← ENNReal.ofReal_toReal hc.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)

private noncomputable def gaussian {n : ℕ} (t : ℝ) (x : Space n) : ℝ :=
  Real.exp (-(Real.pi * t) * ‖x‖ ^ 2)

private noncomputable def kernel {n : ℕ} (t : ℝ) (y : Space n) : ℝ :=
  t⁻¹ ^ ((n : ℝ) / 2) * gaussian t⁻¹ y

private lemma gaussian_pos {n : ℕ} (t : ℝ) (x : Space n) : 0 < gaussian t x :=
  Real.exp_pos _

private lemma continuous_gaussian {n : ℕ} (t : ℝ) : Continuous (@gaussian n t) := by
  unfold gaussian
  fun_prop

private lemma continuous_kernel {n : ℕ} (t : ℝ) : Continuous (@kernel n t) :=
  continuous_const.mul (continuous_gaussian _)

private lemma gaussian_integrable {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (@gaussian n t) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space n) (b := ((Real.pi * t : ℝ) : ℂ))
    (by simpa using mul_pos Real.pi_pos ht) 0 0
  convert h.norm using 1
  funext x
  simp [gaussian, Complex.norm_exp, Complex.mul_re, Complex.neg_re, ← Complex.ofReal_pow]

private lemma kernel_mass {n : ℕ} {t : ℝ} (ht : 0 < t) :
    (∫⁻ y : Space n, ENNReal.ofReal (kernel t y)) = 1 := by
  unfold kernel
  rw [← ofReal_integral_eq_lintegral_ofReal ((gaussian_integrable (inv_pos.mpr ht)).const_mul _)
    (Filter.Eventually.of_forall fun y => mul_nonneg (by exact Real.rpow_nonneg (inv_nonneg.mpr ht.le) _) (gaussian_pos _ _).le)]
  unfold gaussian
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [finrank_euclideanSpace_fin]
  rw [show Real.pi / (Real.pi * t⁻¹) = t by field_simp [Real.pi_ne_zero, ht.ne'],
    Real.inv_rpow ht.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne', ENNReal.ofReal_one]

private lemma wave_conj {n : ℕ} (x y : Space n) :
    star (wave x y) = wave x (-y) := by
  change (starRingEnd ℂ) (wave x y) = wave x (-y)
  simp [wave, Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]

private lemma gaussian_fourier {n : ℕ} {t : ℝ} (ht : 0 < t) (y : Space n) :
    (∫ x : Space n, (gaussian t x : ℂ) * wave x y) = (kernel t y : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := Space n)
    (b := ((Real.pi * t : ℝ) : ℂ)) (by simpa using mul_pos Real.pi_pos ht) y
  have hbase : Real.pi / (Real.pi * t) = t⁻¹ := by field_simp [Real.pi_ne_zero, ht.ne']
  have harg : ∀ y : Space n,
      -(Real.pi ^ 2) * ‖y‖ ^ 2 / (Real.pi * t) = -(Real.pi * t⁻¹) * ‖y‖ ^ 2 := by
    intro y
    field_simp [Real.pi_ne_zero, ht.ne']
  have hh : (∫ x : Space n, (gaussian t x : ℂ) * wave x y) =
      𝓕 (fun x : Space n => Complex.exp (-↑(Real.pi * t) * ↑‖x‖ ^ 2)) y := by
    rw [Real.fourier_eq]
    congr 1
    funext x
    simp [gaussian, wave, Complex.ofReal_exp, Circle.smul_def, mul_comm]
  rw [hh]
  rw [h]
  unfold kernel gaussian
  rw [finrank_euclideanSpace_fin]
  have hbaseC : (↑Real.pi : ℂ) / ↑(Real.pi * t) = ↑(t⁻¹) := by exact_mod_cast hbase
  have hargC : -(↑Real.pi : ℂ) ^ 2 * ↑‖y‖ ^ 2 / ↑(Real.pi * t) =
      ↑(-(Real.pi * t⁻¹) * ‖y‖ ^ 2) := by exact_mod_cast harg y
  rw [hbaseC, hargC]
  conv_rhs =>
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (inv_nonneg.mpr ht.le)]
  push_cast
  rfl

private lemma gaussian_weighted {d n : ℕ} {μ : Measure (Space d × Space d)} [IsFiniteMeasure μ]
    {T : Space d × Space d → Space n} {g : Space d × Space d → ℂ}
    (hT : Measurable T) (hg : Measurable g) (hunit : ∀ z, ‖g z‖ ≤ 1)
    {c : ℝ≥0∞} (hmap : Measure.map T μ ≤ c • volume) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : Space n, ENNReal.ofReal (gaussian t x) *
      ‖∫ z, wave x (T z) * g z ∂μ‖ₑ ^ (2 : ℕ)) ≤ c * μ univ := by
  let L := fun (x : Space n) z => wave x (T z) * g z
  let F := fun x => ∫ z, L x z ∂μ
  let η := μ.prod μ
  let H := fun z : (Space d × Space d) × (Space d × Space d) => T z.1 - T z.2
  let b := fun z : (Space d × Space d) × (Space d × Space d) => g z.1 * star (g z.2)
  let J := fun (x : Space n) z => (gaussian t x : ℂ) * wave x (H z) * b z
  have hH : Measurable H := (hT.comp measurable_fst).sub (hT.comp measurable_snd)
  have hb : Measurable b := (hg.comp measurable_fst).mul
    (continuous_star.measurable.comp (hg.comp measurable_snd))
  have hbunit : ∀ z, ‖b z‖ ≤ 1 := fun z => by
    dsimp only [b]
    rw [norm_mul, norm_star]
    exact mul_le_one₀ (hunit _) (norm_nonneg _) (hunit _)
  have hL : Measurable (fun z : Space n × (Space d × Space d) => L z.1 z.2) :=
    (measurable_wave.comp (measurable_fst.prodMk (hT.comp measurable_snd))).mul
      (hg.comp measurable_snd)
  have hF : StronglyMeasurable F := hL.stronglyMeasurable.integral_prod_right'
  have hJm : Measurable (fun z : Space n × ((Space d × Space d) × (Space d × Space d)) => J z.1 z.2) :=
    (((continuous_gaussian t).measurable.comp measurable_fst).complex_ofReal.mul
      (measurable_wave.comp (measurable_fst.prodMk (hH.comp measurable_snd)))).mul
        (hb.comp measurable_snd)
  have hJ : Integrable (fun z => J z.1 z.2) (volume.prod η) := by
    refine ((gaussian_integrable ht).mul_prod (integrable_const (1 : ℝ))).mono'
      hJm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [J]
    rw [norm_mul, norm_mul, norm_wave, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (gaussian_pos _ _).le, mul_one]
    exact mul_le_of_le_one_right (gaussian_pos _ _).le (hbunit _)
  have hsquare : ∀ x, (∫ z, J x z ∂η) = (↑(gaussian t x * ‖F x‖ ^ 2) : ℂ) := by
    intro x
    have hform : (fun z => J x z) = fun z =>
        ((gaussian t x : ℂ) * L x z.1) * star (L x z.2) := by
      funext z
      simp only [J, H, sub_eq_add_neg, wave_add, ← wave_conj, b, L, star_mul]
      ring
    rw [hform]
    dsimp only [η]
    rw [integral_prod_mul (fun z => (gaussian t x : ℂ) * L x z) (fun z => star (L x z)),
      integral_const_mul, Complex.star_def, integral_conj]
    change (gaussian t x : ℂ) * F x * (starRingEnd ℂ) (F x) = _
    rw [mul_assoc, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  have hreal : Integrable (fun x => gaussian t x * ‖F x‖ ^ 2) volume := by
    have h := hJ.integral_prod_left
    have heq : (fun x => ∫ z, J x z ∂η) = fun x => (↑(gaussian t x * ‖F x‖ ^ 2) : ℂ) :=
      funext hsquare
    change Integrable (fun x => ∫ z, J x z ∂η) volume at h
    rw [heq] at h
    exact h.norm.congr (Filter.Eventually.of_forall fun x => by
      change ‖(↑(gaussian t x * ‖F x‖ ^ 2) : ℂ)‖ = gaussian t x * ‖F x‖ ^ 2
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (gaussian_pos _ _).le (sq_nonneg _))])
  have hidentity : (↑(∫ x, gaussian t x * ‖F x‖ ^ 2) : ℂ) =
      ∫ z, (kernel t (H z) : ℂ) * b z ∂η := by
    calc
      _ = ∫ x, ∫ z, J x z ∂η := by
        simp_rw [hsquare]
        exact (Complex.ofRealLI.integral_comp_comm _).symm
      _ = ∫ z, (∫ x, J x z) ∂η := integral_integral_swap hJ
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          simp only [J, integral_mul_const, gaussian_fourier ht]
  have hnorm : (∫⁻ x, ENNReal.ofReal (gaussian t x) * ‖F x‖ₑ ^ (2 : ℕ)) =
      ‖∫ z, (kernel t (H z) : ℂ) * b z ∂η‖ₑ := by
    rw [← hidentity]
    conv_rhs => rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun x => mul_nonneg (gaussian_pos _ _).le (sq_nonneg _)), ofReal_integral_eq_lintegral_ofReal hreal
      (Filter.Eventually.of_forall fun x => mul_nonneg (gaussian_pos _ _).le (sq_nonneg _))]
    congr 1
    funext x
    rw [ENNReal.ofReal_mul (gaussian_pos _ _).le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hkernel : Measurable (fun z => ENNReal.ofReal (kernel t (H z))) :=
    ((continuous_kernel t).measurable.comp hH).ennreal_ofReal
  have hsection : ∀ z : Space d × Space d,
      ∫⁻ w, ENNReal.ofReal (kernel t (T w - T z)) ∂μ ≤ c := by
    intro z
    let f := fun y : Space n => ENNReal.ofReal (kernel t (y - T z))
    have hfm : Measurable f := ((continuous_kernel t).measurable.comp
      (measurable_id.sub measurable_const)).ennreal_ofReal
    calc
      _ = ∫⁻ y, f y ∂Measure.map T μ := (lintegral_map hfm hT).symm
      _ ≤ ∫⁻ y, f y ∂(c • volume) := lintegral_mono' hmap le_rfl
      _ = c := by
        rw [lintegral_smul_measure, smul_eq_mul, show (∫⁻ y, f y) = 1 from ?_, mul_one]
        have htrans := (measurePreserving_add_right (volume : Measure (Space n)) (-T z)).lintegral_comp
          (f := fun y => ENNReal.ofReal (kernel t y)) (continuous_kernel t).measurable.ennreal_ofReal
        exact (by simpa only [f, sub_eq_add_neg] using htrans : (∫⁻ y, f y) = _).trans (kernel_mass ht)
  change (∫⁻ x, ENNReal.ofReal (gaussian t x) * ‖F x‖ₑ ^ (2 : ℕ)) ≤ _
  rw [hnorm]
  calc
    _ ≤ ∫⁻ z, ‖(kernel t (H z) : ℂ) * b z‖ₑ ∂η := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ENNReal.ofReal (kernel t (H z)) ∂η := by
      apply lintegral_mono
      intro z
      have hp : 0 ≤ kernel t (H z) :=
        mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _) (gaussian_pos _ _).le
      change ‖(kernel t (H z) : ℂ) * b z‖ₑ ≤ ENNReal.ofReal (kernel t (H z))
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hp (hbunit z))
    _ ≤ c * μ univ := by
      dsimp only [η]
      rw [lintegral_prod_symm _ hkernel.aemeasurable]
      exact (lintegral_mono hsection).trans_eq (by simp)

private theorem fourier_bound : H2 := by
  intro d n μ hμ T g c hT hg hunit hmap
  let _ := hμ
  let g' := fun z => if ‖g z‖ ≤ 1 then g z else 0
  have hg' : Measurable g' := Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const
  have hunit' : ∀ z, ‖g' z‖ ≤ 1 := fun z => by
    dsimp [g']
    split_ifs with hz
    · exact hz
    · simp
  let F := fun x => ∫ z, wave x (T z) * g' z ∂μ
  have hEq : (fun x => ∫ z, wave x (T z) * g z ∂μ) = F := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hunit] with z hz
    simp [g', hz]
  have hFm : Measurable F := ((measurable_wave.comp
    (measurable_fst.prodMk (hT.comp measurable_snd))).mul
    (hg'.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  let a := fun k : ℕ => ((k : ℝ) + 1)⁻¹
  let W := fun (k : ℕ) (x : Space n) => ENNReal.ofReal (gaussian (a k) x) * ‖F x‖ₑ ^ (2 : ℕ)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a, Function.comp_def, Nat.cast_add] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
        (tendsto_add_atTop_nat 1)
  have hlim : ∀ x, Tendsto (fun k => W k x) atTop (𝓝 (‖F x‖ₑ ^ (2 : ℕ))) := by
    intro x
    have hcont : Continuous (fun t => gaussian t x) := by
      unfold gaussian
      fun_prop
    have hg₀ : gaussian (0 : ℝ) x = 1 := by simp [gaussian]
    have hga := (hcont.continuousAt.tendsto.comp ha)
    rw [hg₀] at hga
    simpa [W] using ENNReal.Tendsto.mul_const (b := ‖F x‖ₑ ^ (2 : ℕ))
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hga) (Or.inl (by simp))
  have hWm : ∀ k, Measurable (W k) := fun k =>
    ((continuous_gaussian _).measurable.ennreal_ofReal).mul (hFm.enorm.pow_const _)
  have hW : ∀ k, ∫⁻ x, W k x ≤ c * μ univ := fun k =>
    gaussian_weighted hT hg' hunit' hmap (show 0 < a k by dsimp [a]; positivity)
  rw [hEq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  norm_num
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  calc
    (∫⁻ x, ‖F x‖ₑ ^ (2 : ℕ)) = ∫⁻ x, liminf (fun k => W k x) atTop :=
      lintegral_congr fun x => (hlim x).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, W k x) atTop := lintegral_liminf_le hWm
    _ ≤ c * μ univ := liminf_le_of_frequently_le' (Filter.Eventually.of_forall hW).frequently

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2.assemble OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2.geometric OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2.fourier_bound
