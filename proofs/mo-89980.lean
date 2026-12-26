import OMAStatements.S_mo_89980
import Mathlib

/-!
# A family of long smooth convex rods in four dimensions

Source: https://mathoverflow.net/questions/89980
Credit: @Cameron-Lyons

Use a fixed smooth convex cap function flat on the negative half-line.
Separate the caps by a cylindrical section. Relative to the constant
curvature of that section, the integrated squared error in the given
revolution coordinates is independent of its length. Dilation to unit
volume multiplies that error by the scale factor. Simultaneously every
slab of any prescribed width has arbitrarily small volume in the body.
-/

namespace OMA.S_mo_89980

open Filter Set MeasureTheory Metric
open scoped Topology ContDiff Real Pointwise

noncomputable section

/-! ## A convex cap flat to all orders -/

def primitive (x : ℝ) := ∫ t in (0:ℝ)..x, expNegInvGlue t

lemma primitive_deriv (x : ℝ) : HasDerivAt primitive (expNegInvGlue x) x :=
  ((expNegInvGlue.contDiff (n := 0)).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma primitive_smooth : ContDiff ℝ ∞ primitive :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (primitive_deriv x).differentiableAt, by
    rw [funext fun x => (primitive_deriv x).deriv]; exact expNegInvGlue.contDiff⟩

lemma primitive_pos : 0 < primitive 1 :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((expNegInvGlue.contDiff (n := 0)).continuous.intervalIntegrable _ _)
    (fun _ ht => expNegInvGlue.pos_of_pos ht.1) zero_lt_one

def cap (x : ℝ) := primitive x / primitive 1

lemma cap_smooth : ContDiff ℝ ∞ cap := primitive_smooth.div_const _

lemma cap_deriv (x : ℝ) : HasDerivAt cap (expNegInvGlue x / primitive 1) x :=
  (primitive_deriv x).div_const _

lemma cap_zero {x : ℝ} (hx : x ≤ 0) : cap x = 0 := by
  have : primitive x = ∫ _ in (0:ℝ)..x, 0 := intervalIntegral.integral_congr fun t ht =>
    expNegInvGlue.zero_of_nonpos (ht.2.trans (max_le le_rfl hx))
  simp [cap, this]

lemma cap_one : cap 1 = 1 := div_self primitive_pos.ne'

lemma cap_deriv_mono : Monotone (deriv cap) := by
  rw [funext fun x => (cap_deriv x).deriv]
  exact expNegInvGlue.monotone.div_const primitive_pos.le

lemma cap_convex : ConvexOn ℝ univ cap :=
  cap_deriv_mono.convexOn_univ_of_deriv fun x => (cap_deriv x).differentiableAt

lemma cap_mono : Monotone cap := monotone_of_deriv_nonneg (fun x => (cap_deriv x).differentiableAt)
  fun x => (cap_deriv x).deriv ▸ div_nonneg (expNegInvGlue.nonneg _) primitive_pos.le

lemma cap_nonneg (x : ℝ) : 0 ≤ cap x :=
  (cap_zero (min_le_right x 0)).symm.trans_le (cap_mono (min_le_left x 0))

lemma cap_strict : StrictMonoOn cap (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) cap_smooth.continuous.continuousOn fun x hx =>
    (cap_deriv x).deriv ▸ div_pos (expNegInvGlue.pos_of_pos (by simpa using hx)) primitive_pos

lemma cap_lt {x : ℝ} (h : x < 1) : cap x < 1 :=
  (cap_mono (le_max_left x 0)).trans_lt
    ((cap_strict (le_max_right x 0) (mem_Ici.2 zero_le_one) (max_lt h one_pos)).trans_eq cap_one)

lemma cap_gt {x : ℝ} (h : 1 < x) : 1 < cap x :=
  cap_one.symm.trans_lt (cap_strict (mem_Ici.2 zero_le_one) (mem_Ici.2 (by linarith)) h)

/-! ## Smooth defining functions with regular poles -/

section

variable {x L : ℝ}

def profile (L z : ℝ) := 1 - (cap (z-L) + cap (-z-L))

lemma profile_value (hL : 0 ≤ L) (z : ℝ) : profile L z = 1 - cap (|z|-L) := by
  unfold profile
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz,cap_zero (show -z-L ≤ 0 by linarith),add_zero]
  · rw [abs_of_nonpos hz,cap_zero (show z-L ≤ 0 by linarith),zero_add]

lemma profile_smooth (L : ℝ) : ContDiff ℝ ∞ (profile L) := by
  unfold profile
  have hc := cap_smooth
  fun_prop

lemma cap_deriv_zero (hx : x ≤ 0) : deriv cap x = 0 := by simp [(cap_deriv x).deriv, hx]

lemma cap_second_zero (hx : x ≤ 0) : deriv (deriv cap) x = 0 := by
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
  rw [cap_deriv_zero hx,(cap_deriv y).deriv]
  exact div_nonneg (expNegInvGlue.nonneg _) primitive_pos.le

lemma profile_first (L z : ℝ) :
    deriv (profile L) z = deriv cap (-z-L) - deriv cap (z-L) := by
  have h₁ := (cap_deriv (z-L)).comp z ((hasDerivAt_id' z).sub_const L)
  have h₂ := (cap_deriv (-z-L)).comp z ((hasDerivAt_id' z).neg.sub_const L)
  rw [show deriv (profile L) z = _ from ((h₁.add h₂).const_sub 1).deriv,
    (cap_deriv _).deriv,(cap_deriv _).deriv]
  ring

lemma profile_second (L z : ℝ) :
    deriv (deriv (profile L)) z = -deriv (deriv cap) (-z-L) - deriv (deriv cap) (z-L) := by
  have hc := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp cap_smooth).2).1
  have h₁ := (hc (z-L)).hasDerivAt.comp z ((hasDerivAt_id' z).sub_const L)
  have h₂ := (hc (-z-L)).hasDerivAt.comp z ((hasDerivAt_id' z).neg.sub_const L)
  rw [funext (profile_first L)]
  exact (h₂.sub h₁).deriv.trans (by ring)

lemma profile_ok (hL : 0 ≤ L) : smoothProfile (profile L) (L+1) := by
  refine ⟨by linarith,profile_smooth L,fun z => ?_,fun z => ?_,fun z hz => ?_⟩
  iterate 2
    rw [profile_value hL]
    rcases lt_trichotomy (|z|-L) 1 with h|h|h
    · have := cap_lt h
      constructor <;> intro <;> linarith
    · rw [h,cap_one]
      constructor <;> intro <;> linarith
    · have := cap_gt h
      constructor <;> intro <;> linarith
  have hp : 0 < deriv cap 1 :=
    (cap_deriv 1).deriv ▸ div_pos (expNegInvGlue.pos_of_pos one_pos) primitive_pos
  rcases (abs_eq (by linarith)).1 hz with rfl|rfl <;>
    rw [profile_first,cap_deriv_zero (by linarith : -(L+1)-L ≤ 0)] <;> simp [hp.ne']

end

/-! ## Compact convex bodies of revolution -/

section

variable {L : ℝ}

abbrev Cross := EuclideanSpace ℝ (Fin 3)

lemma transverse {p : Space} (hp : p ∈ solid (profile L)) : ‖p.2‖ ≤ 1 := by
  have h : ‖p.2‖^2 ≤ 1 - (cap (p.1-L) + cap (-p.1-L)) := hp
  nlinarith [cap_nonneg (p.1-L),cap_nonneg (-p.1-L)]

lemma solid_compact (hL : 0 ≤ L) : IsCompact (solid (profile L)) := by
  refine ((isCompact_Icc (a := -(L+1)) (b := L+1)).prod
    (isCompact_closedBall (0:Cross) 1)).of_isClosed_subset
    (isClosed_le (by fun_prop) ((profile_smooth L).continuous.comp continuous_fst))
    fun p hp => ⟨abs_le.1 ?_,by simpa using transverse hp⟩
  by_contra! hn
  have : ‖p.2‖^2 ≤ profile L p.1 := hp
  rw [profile_value hL] at this
  linarith [sq_nonneg ‖p.2‖,cap_gt (by linarith : 1 < |p.1|-L)]

lemma solid_convex (L : ℝ) : Convex ℝ (solid (profile L)) := by
  intro x hx y hy a b ha hb hab
  have hu (u v : ℝ) : cap (a*u+b*v-L) ≤ a*cap (u-L) + b*cap (v-L) := by
    rw [show a*u+b*v-L = a*(u-L)+b*(v-L) by linear_combination L * hab]
    exact cap_convex.2 trivial trivial ha hb hab
  change ‖a • x.2 + b • y.2‖^2 ≤ profile L (a*x.1+b*y.1)
  refine ((convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).2 trivial trivial ha hb hab).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans ?_)
  unfold profile
  rw [show -(a*x.1+b*y.1) = a*(-x.1)+b*(-y.1) by ring]
  linarith [hu x.1 y.1,hu (-x.1) (-y.1)]

lemma plateau (hL : 0 ≤ L) {z : ℝ} (hz : |z| ≤ L) : profile L z = 1 := by
  rw [profile_value hL,cap_zero (sub_nonpos.mpr hz),sub_zero]

lemma cylinder_subset (hL : 0 ≤ L) :
    closedBall (0:ℝ) L ×ˢ closedBall (0:Cross) 1 ⊆ solid (profile L) := fun p hp => by
  change ‖p.2‖^2 ≤ profile L p.1
  rw [plateau hL (z := p.1) (by simpa using hp.1)]
  exact pow_le_one₀ (norm_nonneg _) (by simpa using hp.2)

end

/-! ## Volume under dilation and a bound uniform in the center -/

section

variable {L s R : ℝ}

def baseVol := volume.real (closedBall (0:Cross) 1)

lemma base_pos : 0 < baseVol := ENNReal.toReal_pos
  (measure_closedBall_pos volume _ zero_lt_one).ne' (measure_closedBall_lt_top.ne)

lemma prod_vol (S : Set ℝ) (T : Set Cross) :
    volume.real (S ×ˢ T) = volume.real S * volume.real T :=
  measureReal_prod_prod S T

lemma rod_vol (hL : 0 ≤ L) : 2*L * baseVol ≤ volume.real (solid (profile L)) := by
  have hm := measureReal_mono (μ:=volume) (cylinder_subset hL)
    (solid_compact hL).measure_lt_top.ne
  rwa [prod_vol,Real.volume_real_closedBall hL] at hm

lemma dilate_vol (hs : 0 ≤ s) (D : Set Space) :
    volume.real (s • D) = s^4 * volume.real D := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Cross)
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),measureReal_def]
  norm_num [Space,Module.finrank_prod]

lemma slab_bound (L : ℝ) (hs : 0 < s) (hR : 0 < R) (c : ℝ) :
    volume.real (s • solid (profile L) ∩ {p | |p.1 - c| ≤ R}) ≤ 2*R * (s^3 * baseVol) := by
  refine (measureReal_mono (s₂ := closedBall c R ×ˢ closedBall (0:Cross) s) ?_
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).measure_lt_top.ne).trans_eq ?_
  · rintro _ ⟨⟨q,hq,rfl⟩,hy⟩
    exact ⟨hy,by simpa [norm_smul,abs_of_pos hs] using
      mul_le_of_le_one_right hs.le (transverse hq)⟩
  · rw [prod_vol,Real.volume_real_closedBall hR.le,Measure.addHaar_real_closedBall' _ _ hs.le,
      finrank_euclideanSpace_fin]
    rfl

end

/-! ## The surface mean minimizes the weighted squared error -/

section

variable {Q : ℝ → ℝ} {a z : ℝ}

lemma smoothProfile.w_pos (h : smoothProfile Q a) (hz : z ∈ Icc (-a) a) : 0 < W Q z := by
  apply Real.sqrt_pos.2
  rcases (abs_le.2 hz).lt_or_eq with hl|he
  · have := (h.2.2.1 z).2 hl
    positivity
  · rw [(h.2.2.2.1 z).2 he,mul_zero,zero_add]
    exact sq_pos_of_ne_zero (h.2.2.2.2 z he)

lemma smoothProfile.cont (h : smoothProfile Q a) :
    Continuous (density Q) ∧ ContinuousOn (curvature Q) (Icc (-a) a) := by
  have hq := (contDiff_infty_iff_deriv.1 h.2.1).2
  have := h.2.1.continuous
  have := hq.continuous
  have := (contDiff_infty_iff_deriv.1 hq).2.continuous
  have : Continuous (W Q) := by unfold W; fun_prop
  refine ⟨by unfold density; fun_prop,?_⟩
  unfold curvature
  fun_prop (disch := intro z hz; have := h.w_pos hz; positivity)

lemma smoothProfile.area_pos (h : smoothProfile Q a) : 0 < ∫ z in (-a)..a, density Q z :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (h.cont.1.intervalIntegrable _ _) (fun z hz => by
    have := (h.2.2.1 z).2 (abs_lt.2 hz)
    have := h.w_pos (Ioo_subset_Icc_self hz)
    unfold density
    positivity) (by linarith [h.1])

def error (Q : ℝ → ℝ) (z : ℝ) := (curvature Q z - 2)^2 * density Q z

lemma smoothProfile.error_cont (h : smoothProfile Q a) :
    ContinuousOn (error Q) (Icc (-a) a) :=
  ((h.cont.2.sub continuousOn_const).pow 2).mul h.cont.1.continuousOn

lemma compare_mean (h : smoothProfile Q a) :
    (∫ z in (-a)..a, (curvature Q z - mean Q a)^2 * density Q z)
      ≤ ∫ z in (-a)..a, error Q z := by
  have ha := h.area_pos
  have he : -a ≤ a := by linarith [h.1]
  have h₁ := (h.cont.2.fun_mul h.cont.1.continuousOn).intervalIntegrable_of_Icc (μ:=volume) he
  have h₂ := h.cont.1.intervalIntegrable (-a) a (μ:=volume)
  have h₃ := h.error_cont.intervalIntegrable_of_Icc (μ:=volume) he
  have hb : mean Q a * ∫ z in (-a)..a, density Q z =
      ∫ z in (-a)..a, curvature Q z * density Q z := div_mul_cancel₀ _ ha.ne'
  simp_rw [show ∀ z, (curvature Q z - mean Q a)^2 * density Q z = error Q z +
      (4-2*mean Q a) * (curvature Q z * density Q z) + (mean Q a^2-4) * density Q z from
    fun z => by unfold error; ring]
  rw [intervalIntegral.integral_add (h₃.add (h₁.const_mul _)) (h₂.const_mul _),
    intervalIntegral.integral_add h₃ (h₁.const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,← hb]
  nlinarith [mul_nonneg (sq_nonneg (mean Q a-2)) ha.le]

end

/-! ## Only the two ends contribute, independently of the length -/

section

variable {L z : ℝ}

lemma error_eq {P Q : ℝ → ℝ} {z w : ℝ}
    (h₁ : P z = Q w) (h₂ : (deriv P z)^2 = (deriv Q w)^2)
    (h₃ : deriv (deriv P) z = deriv (deriv Q) w) : error P z = error Q w := by
  simp only [error,curvature,density,W,h₁,h₂,h₃]

lemma error_even (L z : ℝ) : error (profile L) (-z) = error (profile L) z := by
  apply error_eq <;> simp [profile,profile_first,profile_second,add_comm] <;> ring

lemma flat_error (hL : 0 ≤ L) (hz : z ∈ uIcc 0 L) : error (profile L) z = 0 := by
  rw [uIcc_of_le hL] at hz
  have h₁ : z-L ≤ 0 := by linarith [hz.2]
  have h₂ : -z-L ≤ 0 := by linarith [hz.1]
  norm_num [error,curvature,W,profile,profile_first,profile_second,cap_zero h₁,cap_zero h₂,
    cap_deriv_zero h₁,cap_deriv_zero h₂,cap_second_zero h₁,cap_second_zero h₂]

lemma right_error (hL : 0 ≤ L) (hz : z ∈ uIcc L (L+1)) :
    error (profile L) z = error (profile 0) (z-L) := by
  rw [uIcc_of_le (lt_add_one L).le] at hz
  have h₁ : -z-L ≤ 0 := by linarith [hz.1]
  have h₂ : -(z-L) ≤ 0 := by linarith [hz.1]
  apply error_eq <;> simp only [profile,profile_first,profile_second,sub_zero,cap_zero h₁,
    cap_zero h₂,cap_deriv_zero h₁,cap_deriv_zero h₂,cap_second_zero h₁,cap_second_zero h₂]

def endCost := ∫ t in (0:ℝ)..1, error (profile 0) t

open intervalIntegral in
lemma cost_identity (hL : 0 ≤ L) :
    ∫ t in (-(L+1))..(L+1), error (profile L) t = 2 * endCost := by
  have hi {u v : ℝ} (h₁ : -(L+1) ≤ u) (h₂ : u ≤ v) (h₃ : v ≤ L+1) :
      IntervalIntegrable (error (profile L)) volume u v :=
    ((profile_ok hL).error_cont.mono (Icc_subset_Icc h₁ h₃)).intervalIntegrable_of_Icc h₂
  have h : ∫ t in (0:ℝ)..(L+1), error (profile L) t = endCost := by
    rw [← integral_add_adjacent_intervals (hi (by linarith) hL (by linarith))
      (hi (by linarith) (by linarith) le_rfl),integral_congr (g := 0) fun x => flat_error hL,
      integral_congr fun t => right_error hL,integral_comp_sub_right]
    simp [endCost]
  rw [← integral_add_adjacent_intervals (b := 0) (hi le_rfl (by linarith) (by linarith))
    (hi (by linarith) (by linarith) le_rfl),h,integral_congr fun t _ => (error_even L t).symm,
    integral_comp_neg,neg_zero,neg_neg,h,two_mul]

end

/-! ## Normalization and loss of concentration -/

lemma normalize {δ : ℝ} (hδ : 0 < δ) :
    ∃ L s : ℝ, 0 < L ∧ 0 < s ∧ s ≤ δ ∧ volume.real (s • solid (profile L)) = 1 := by
  have hb := base_pos
  have hL : 0 < (δ^4)⁻¹ / baseVol := by positivity
  have hl := rod_vol hL.le
  have hk : (δ^4)⁻¹ / baseVol * baseVol = (δ^4)⁻¹ := div_mul_cancel₀ _ hb.ne'
  have hd : 0 < (δ^4)⁻¹ := by positivity
  set v := volume.real (solid (profile ((δ^4)⁻¹ / baseVol)))
  have hv : 0 < v := by linarith
  obtain ⟨s,hs,hq⟩ : ∃ s : ℝ, 0 < s ∧ s^4 = v⁻¹ :=
    ⟨_,by positivity,Real.rpow_inv_natCast_pow (by positivity) four_ne_zero⟩
  refine ⟨_,s,hL,hs,(pow_le_pow_iff_left₀ hs.le hδ.le four_ne_zero).1
    (hq.trans_le (inv_le_of_inv_le₀ (by positivity) (by linarith))),?_⟩
  rw [dilate_vol hs.le,hq]
  exact inv_mul_cancel₀ hv.ne'

lemma rod_simple {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    SimplyConnectedSpace (s • solid (profile L) : Set Space) :=
  @SimplyConnectedSpace.ofContractible _ _ (((solid_convex L).smul s).contractibleSpace
    ⟨_,smul_mem_smul_set (cylinder_subset hL
      ⟨mem_closedBall_self hL,mem_closedBall_self zero_le_one⟩ : (0:Space) ∈ _)⟩)

end

end OMA.S_mo_89980

open OMA.S_mo_89980

theorem OMA.solution : type_of% @OMA.S_mo_89980.main := by
  intro R ε hR hε
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Filter.mem_map.1 <|
    (by fun_prop : Continuous fun s : ℝ => max (s*(2*endCost)) (2*R*(s^3*baseVol))
      ).continuousWithinAt (x := 0) (s := Set.Ioi 0) (Iio_mem_nhds (by simpa)))
  obtain ⟨L,s,hL,hs,hs',hvol⟩ := normalize (half_pos hδ)
  have := hh ⟨hs,hs'.trans_lt (half_lt_self hδ)⟩
  simp only [Set.mem_preimage,Set.mem_Iio,max_lt_iff,← cost_identity hL.le] at this
  have hp := profile_ok hL.le
  exact ⟨profile L,L+1,s,hp,hs,(solid_compact hL.le).smul s,(solid_convex L).smul s,
    rod_simple hL.le s,hvol,(mul_le_mul_of_nonneg_left (compare_mean hp) hs.le).trans_lt this.1,
    fun c => (slab_bound L hs hR c).trans_lt this.2⟩
