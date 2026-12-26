import OMAReductions.R_aist_ovals_problem_benguria_loss_R2
import Mathlib

-- Credit: @longvvy

/-!
We use the supporting line argument of Denzler (arXiv:1301.6322, Lemma 10 and
Theorem 8). For a reflected arc only the corner condition is needed. We derive
it by taking a triangular variation and allowing arbitrary translations.
-/

open MeasureTheory Set Filter Function Real Topology
open scoped RealInnerProductSpace

noncomputable section
namespace Oval

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {T : ℝ}

private lemma tube {E : Type} [TopologicalSpace E] {x : E} {p : ℝ × E → Prop}
    (h : ∀ t ∈ Icc 0 T, ∀ᶠ z in 𝓝 (t, x), p z) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 T, p (t, y) := by
  obtain ⟨u,v,_,hv,hu,hx,hs⟩ := generalized_tube_lemma (isCompact_Icc (a := (0:ℝ)) (b := T))
    (isCompact_singleton (x := x)) (isOpen_interior (s := {z | p z})) (by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      have heq : y = x := hy
      subst y
      exact mem_interior_iff_mem_nhds.mpr (h t ht))
  exact Filter.eventually_of_mem (hv.mem_nhds (hx (mem_singleton x))) fun y hy t ht =>
    interior_subset (hs (show (t,y) ∈ u ×ˢ v from ⟨hu ht,hy⟩))

private lemma strictInt {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (hT : 0 < T)
    (F : ℝ → E → W) (D : ℝ → E → E →L[ℝ] W)
    (hc : ∀ t ∈ Icc 0 T, ContinuousAt (uncurry D) (t,0))
    (hd : ∀ t ∈ Icc 0 T, ∀ᶠ p : ℝ × E in 𝓝 (t,0), HasFDerivAt (F p.1) (D p.1 p.2) p.2)
    (hi : ∀ᶠ x in 𝓝 (0:E), IntervalIntegrable (fun t => F t x) volume 0 T) :
    HasStrictFDerivAt (fun x => ∫ t in (0:ℝ)..T, F t x) (∫ t in (0:ℝ)..T, D t 0) 0 := by
  have dc : ∀ t ∈ Icc 0 T, ContinuousAt (fun t => D t 0) t :=
    fun t ht => (hc t ht).comp (f := fun s => (s,(0:E))) (by fun_prop)
  have di : IntervalIntegrable (fun t => D t 0) volume 0 T :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT.le]
      exact fun t ht => (dc t ht).continuousWithinAt)
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc'
  have he : 0 < c / T := div_pos hc' hT
  have hu : ∀ᶠ x in 𝓝 (0:E), ∀ t ∈ Icc 0 T, HasFDerivAt (F t) (D t x) x ∧
      ‖D t x - D t 0‖ ≤ c / T := by
    refine tube (p := fun p : ℝ × E => HasFDerivAt (F p.1) (D p.1 p.2) p.2 ∧
      ‖D p.1 p.2 - D p.1 0‖ ≤ c / T) ?_
    intro t ht
    have hh := ((hc t ht).sub ((dc t ht).comp (f := @Prod.fst ℝ E) continuousAt_fst)).norm
    exact (hd t ht).and ((hh.eventually (gt_mem_nhds (by simpa [uncurry] using he : ‖D t 0 - D t 0‖ < c / T))).mono fun _ hh' => le_of_lt hh')
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp hu
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually hi, tendsto_snd.eventually hi,
    tendsto_fst.eventually (Metric.ball_mem_nhds (0:E) hr),
    tendsto_snd.eventually (Metric.ball_mem_nhds (0:E) hr)] with p hp hq hp' hq'
  let ev := ContinuousLinearMap.apply ℝ W (p.1 - p.2)
  change ‖(∫ t in (0:ℝ)..T, F t p.1) - (∫ t in (0:ℝ)..T, F t p.2) -
    ev (∫ t in (0:ℝ)..T, D t 0)‖ ≤ c * ‖p.1 - p.2‖
  rw [← ev.intervalIntegral_comp_comm di, ← intervalIntegral.integral_sub hp hq,
    ← intervalIntegral.integral_sub (hp.sub hq) (show IntervalIntegrable (fun t => ev (D t 0)) volume 0 T from ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT.le]
      exact fun t ht => (ev.continuous.continuousAt.comp (dc t ht)).continuousWithinAt))]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := c / T * ‖p.1 - p.2‖) ?_).trans (by rw [sub_zero,abs_of_pos hT]; field_simp; exact le_rfl)
  intro t ht
  rw [uIoc_of_le hT.le] at ht
  have hv := fun x hx => hr' x hx t (Ioc_subset_Icc_self ht)
  have hh := (convex_ball (0:E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => F t x - D t 0 x) (f' := fun x => D t x - D t 0)
    (fun x hx => ((hv x hx).1.sub (D t 0).hasFDerivAt).hasFDerivWithinAt)
    (fun x hx => (hv x hx).2) hq' hp'
  change ‖F t p.1 - F t p.2 - D t 0 (p.1 - p.2)‖ ≤ _
  rw [map_sub, sub_sub_sub_comm]
  exact hh

def unitV (x : V) := ‖x‖⁻¹ • x

def projD (x : V) : V →L[ℝ] V :=
  ‖x‖⁻¹ • ContinuousLinearMap.id ℝ V +
    ((-(‖x‖ ^ 2)⁻¹) • ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x))).smulRight x

private lemma unitDeriv {x : V} (hx : x ≠ 0) : HasFDerivAt unitV (projD x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  have hi := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x hh
  exact hi.smul (hasFDerivAt_id x)

private lemma projCont {x : V} (hx : x ≠ 0) : ContinuousAt projD x := by
  have h := norm_ne_zero_iff.mpr hx
  unfold projD
  change ContinuousAt (fun y : V => ‖y‖⁻¹ • ContinuousLinearMap.id ℝ V +
    ContinuousLinearMap.smulRightL ℝ V V ((-(‖y‖ ^ 2)⁻¹) •
    ((1 / (2 * ‖y‖)) • (2 • innerSL ℝ y))) y) x
  fun_prop (disch := positivity)

private lemma unitCont {f : ℝ → V} (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    Continuous (fun t => unitV (f t)) :=
  continuous_iff_continuousAt.mpr fun t => (unitDeriv (hn t)).continuousAt.comp hf.continuousAt

private lemma meanZero {g : ℝ → ℝ} (hT : 0 < T) (hc : Continuous g)
    (hz : ∫ s in (0:ℝ)..T, g s = 0) : ∃ s ∈ Ioo 0 T, g s = 0 := by
  let G (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  have hd : ∀ s, HasDerivAt G (g s) s := fun s => (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  exact exists_hasDerivAt_eq_zero hT (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp [G,hz]) (fun t _ => hd t)

variable [FiniteDimensional ℝ V]

private lemma regularMean {f : ℝ → V} (hT : 0 < T) (hf : Continuous f)
    (hn : ∀ t, f t ≠ 0) (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0) :
    Surjective ⇑(∫ s in (0:ℝ)..T, projD (f s)) := by
  have hd : Continuous (fun s => projD (f s)) :=
    continuous_iff_continuousAt.mpr fun t => (projCont (hn t)).comp hf.continuousAt
  let A := ∫ s in (0:ℝ)..T, projD (f s)
  apply LinearMap.surjective_of_injective (f := A.toLinearMap)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change A v = 0 at hv
  by_contra hv0
  have hu := unitCont hf hn
  obtain ⟨s,hs,hvs⟩ := meanZero hT ((innerSL ℝ v).continuous.comp hu) (by
    rw [show (innerSL ℝ v) ∘ (fun t => unitV (f t)) = (fun t => innerSL ℝ v (unitV (f t))) from rfl,
      (innerSL ℝ v).intervalIntegral_comp_comm (hu.intervalIntegrable _ _),hz,map_zero])
  change ⟪v, unitV (f s)⟫ = 0 at hvs
  rw [unitV,real_inner_smul_right] at hvs
  have hvs' := (mul_eq_zero.mp hvs).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hn s)))
  have eval (x : V) (hx : x ≠ 0) :
      ⟪v, projD x v⟫ = (‖v‖^2 * ‖x‖^2 - ⟪v,x⟫^2) / ‖x‖^3 := by
    have h := norm_ne_zero_iff.mpr hx
    simp only [projD, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, inner_add_right, two_smul, real_inner_comm x v]
    field_simp
    ring_nf
    rw [inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 3 h),one_mul]
  have hc := hd.clm_apply (continuous_const (y := v))
  have hp : 0 < ∫ t in (0:ℝ)..T, innerSL ℝ v (projD (f t) v) := by
    refine intervalIntegral.integral_pos hT ((innerSL ℝ v).continuous.comp hc).continuousOn ?_
      ⟨s,Ioo_subset_Icc_self hs,?_⟩
    · intro t _
      rw [innerSL_apply_apply,eval _ (hn t)]
      apply div_nonneg _ (by positivity)
      rw [← mul_pow]
      exact sub_nonneg.mpr (sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm _ _))
    · rw [innerSL_apply_apply, eval _ (hn s),hvs',zero_pow (by decide : 2 ≠ 0),sub_zero]
      have := norm_pos_iff.mpr (hn s)
      positivity
  rw [(innerSL ℝ v).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    ← ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable _ _) v, show
    (∫ t in (0:ℝ)..T, projD (f t)) v = 0 from hv, map_zero] at hp
  exact lt_irrefl _ hp

omit [FiniteDimensional ℝ V] in
private lemma vary {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hT : 0 < T) {f : ℝ → V} (hf : Continuous f) (hn : ∀ t, f t ≠ 0)
    (A : ℝ → V × ℝ →L[ℝ] V) (ha : Continuous A)
    (Φ : V → W) (D : V → V →L[ℝ] W)
    (hd : ∀ x ≠ 0, HasFDerivAt Φ (D x) x) (hc : ∀ x ≠ 0, ContinuousAt D x) :
    HasStrictFDerivAt (fun z => ∫ t in (0:ℝ)..T, Φ (f t + A t z))
      (∫ t in (0:ℝ)..T, (D (f t)).comp (A t)) 0 := by
  let B (p : ℝ × (V × ℝ)) := f p.1 + A p.1 p.2
  have hb : Continuous B := by unfold B; fun_prop
  have he (t : ℝ) : ∀ᶠ p in 𝓝 (t,(0 : V × ℝ)), B p ≠ 0 :=
    hb.continuousAt.eventually_ne (by simp [B,hn])
  have hh := strictInt hT (fun t z => Φ (B (t,z)))
    (fun t z => (D (B (t,z))).comp (A t)) (by
      intro t _
      exact ((hc _ (show B (t,0) ≠ 0 by simp [B,hn])).comp
        (f := B) hb.continuousAt).clm_comp (ha.comp continuous_fst).continuousAt)
    (by
      intro t _
      filter_upwards [he t] with p hp
      exact (hd _ hp).comp p.2 ((A p.1).hasFDerivAt.const_add (f p.1)))
    (by
      filter_upwards [tube (T := T) (p := fun p => B p ≠ 0) (fun t _ => he t)] with z hz
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT.le]
      exact fun t ht => ((hd _ (hz t ht)).continuousAt.comp
        (f := fun t => B (t,z)) (by fun_prop)).continuousWithinAt)
  simpa only [B,map_zero,add_zero] using hh

private lemma graphLaw (A : V →L[ℝ] V) (ha : Surjective A) (B : V →L[ℝ] ℝ) :
    ∃ L : V →L[ℝ] ℝ, ∀ (C : V × ℝ →L[ℝ] V) (D : V × ℝ →L[ℝ] ℝ),
      (∀ x, C (x,0) = A x) → (∀ x, D (x,0) = B x) →
      LinearMap.range (C.prod D).toLinearMap ≠ ⊤ → ∀ z, D z = L (C z) := by
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective A.toLinearMap (LinearMap.range_eq_top.mpr ha)
  have hr : ∀ v, A (R v) = v := fun v => LinearMap.congr_fun hR v
  refine ⟨B.comp R.toContinuousLinearMap,?_⟩
  intro C D hC hD hne z
  let g (x : V) : V × ℝ := (R x,0)
  have hg (x : V) : C (g x) = x := (hC _).trans (hr x)
  by_contra h
  have hz : D (z - g (C z)) ≠ 0 := by
    unfold g
    rw [map_sub,sub_ne_zero,hD (R (C z))]
    exact h
  apply hne
  apply LinearMap.range_eq_top.mpr
  rintro ⟨x,y⟩
  refine ⟨g x + ((y - D (g x)) / D (z - g (C z))) • (z - g (C z)),Prod.ext ?_ ?_⟩
  · change C _ = x
    rw [map_add,map_smul,map_sub C,hg,hg,sub_self,smul_zero,add_zero]
  · change D _ = y
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hz,add_sub_cancel]

abbrev vol (T : ℝ) := volume.restrict (Ioc (0:ℝ) T)

def mass (T : ℝ) (f : ℝ → V) := ∫ s in (0:ℝ)..T, ‖f s‖ ^ 2

def Optimal (T l : ℝ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  ∀ f v : ℝ → V, Continuous f → MemLp v 2 (vol T) →
    (∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, v s) = f t - f 0) → f T = f 0 →
    (∫ t in (0:ℝ)..T, unitV (f t)) = 0 → l * mass T f ≤ mass T v

omit [FiniteDimensional ℝ V] in
private lemma kinetic {v k : ℝ → V} (hT : 0 < T) (hv : MemLp v 2 (vol T))
    (hk : MemLp k 2 (vol T)) :
    HasStrictFDerivAt (fun z : V × ℝ => mass T (fun t => v t + z.2 • k t))
      ((2 * ∫ t in (0:ℝ)..T, ⟪v t,k t⟫) • ContinuousLinearMap.snd ℝ V ℝ) 0 := by
  let a := ∫ t in (0:ℝ)..T, ⟪v t,k t⟫
  let S := ContinuousLinearMap.snd ℝ V ℝ
  have he (x : ℝ) : mass T (fun t => v t + x • k t) =
      mass T v + 2 * a * x + mass T k * (x * x) := by
    have h1 : Integrable (fun t => ‖v t‖ ^ 2) (vol T) :=
      hv.integrable_norm_pow (by decide : 2 ≠ 0)
    have h2 : Integrable (fun t => ‖k t‖ ^ 2) (vol T) :=
      hk.integrable_norm_pow (by decide : 2 ≠ 0)
    have h3 : Integrable (fun t => ⟪v t,k t⟫) (vol T) := by
      refine (MeasureTheory.L2.integrable_inner (hv.toLp v) (hk.toLp k)).congr ?_
      filter_upwards [hv.coeFn_toLp, hk.coeFn_toLp] with t ht ht' using congrArg₂ (inner ℝ) ht ht'
    have e (t : ℝ) : ‖v t + x • k t‖ ^ 2 =
        ‖v t‖^2 + 2 * ⟪v t,k t⟫ * x + ‖k t‖^2 * (x*x) := by
      rw [norm_add_sq_real, real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    simp only [mass,a,intervalIntegral.integral_of_le hT.le,e]
    unfold vol at h1 h2 h3
    have hj : Integrable (fun t => ‖v t‖^2 + 2 * ⟪v t,k t⟫ * x) (volume.restrict (Ioc (0:ℝ) T)) := h1.add ((h3.const_mul 2).mul_const x)
    rw [integral_add hj (h2.mul_const (x*x)),
      integral_add h1 ((h3.const_mul 2).mul_const x),integral_mul_const,integral_const_mul,
      integral_mul_const]
  simp_rw [he]
  have h : HasStrictFDerivAt S S 0 := S.hasStrictFDerivAt
  simpa [S,a,smul_eq_mul,Pi.add_def,Pi.smul_def,Pi.mul_def] using! (((h.const_smul (2*a)).const_add (mass T v)).add
    ((h.mul h).const_smul (mass T k)))

private lemma variation (hT : 0 < T) {l : ℝ} (ho : Optimal T l V) {f v : ℝ → V}
    (hf : Continuous f) (hn : ∀ t, f t ≠ 0) (hv : MemLp v 2 (vol T))
    (hp : ∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, v s) = f t - f 0)
    (hper : f T = f 0) (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0)
    (he : mass T v = l * mass T f) :
    ∃ B : ℝ → V →L[ℝ] ℝ, Continuous B ∧ ∀ w k : ℝ → V, Continuous w →
      MemLp k 2 (vol T) → (∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, k s) = w t - w 0) →
      w T = w 0 → 2 * (∫ t in (0:ℝ)..T, ⟪v t,k t⟫) = ∫ t in (0:ℝ)..T, B t (w t) := by
  let P := fun t => projD (f t)
  let Q := fun t => 2 • innerSL ℝ (f t)
  have pc : Continuous P := continuous_iff_continuousAt.mpr fun t =>
    (projCont (hn t)).comp (f := f) hf.continuousAt
  have qc : Continuous Q := by unfold Q; fun_prop
  obtain ⟨L,hL⟩ := graphLaw (∫ t in (0:ℝ)..T, P t) (regularMean hT hf hn hz)
    (-(l • (∫ t in (0:ℝ)..T, Q t)))
  refine ⟨fun t => L.comp (P t) + l • Q t, (continuous_const.clm_comp pc).add
    ((continuous_const (y := l)).smul qc),?_⟩
  intro w k hw hk hpr hwT
  let A (t : ℝ) := ContinuousLinearMap.fst ℝ V ℝ +
    (ContinuousLinearMap.snd ℝ V ℝ).smulRight (w t)
  have ac : Continuous A := by
    exact continuous_const.add (((ContinuousLinearMap.smulRightL ℝ (V × ℝ) V)
      (ContinuousLinearMap.snd ℝ V ℝ)).continuous.comp hw)
  let F (z : V × ℝ) (t : ℝ) := f t + A t z
  let K (z : V × ℝ) (t : ℝ) := v t + z.2 • k t
  have dC := vary hT hf hn A ac unitV projD (fun _ h => unitDeriv h) (fun _ h => projCont h)
  have dM := vary hT hf hn A ac (fun x => ‖x‖^2) (fun x => 2 • innerSL ℝ x)
    (fun x _ => (hasStrictFDerivAt_norm_sq x).hasFDerivAt) (by intros; fun_prop)
  have dD := (kinetic hT hv hk).sub (dM.const_smul l)
  have hex : IsLocalExtrOn (fun z => mass T (K z) - l * mass T (F z))
      {z | (∫ t in (0:ℝ)..T, unitV (F z t)) = ∫ t in (0:ℝ)..T, unitV (F 0 t)} 0 := by
    left
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have h0 : F 0 = f := by ext1; simp [F]
    have hk0 : K 0 = v := by ext1; simp [K]
    change mass T (K 0) - l * mass T (F 0) ≤ mass T (K z) - l * mass T (F z)
    rw [h0,hk0,he,sub_self,sub_nonneg]
    refine ho (F z) (K z) (hf.add (ac.clm_apply (continuous_const (y := z)))) (hv.add (hk.const_smul z.2)) ?_
      (by simp [F,A,hper,hwT]) ?_
    · intro t ht
      have hi (g : ℝ → V) (hg : MemLp g 2 (vol T)) : IntervalIntegrable g volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
          ((show IntegrableOn g (Ioc 0 T) volume from hg.integrable (by norm_num)).mono_set
            (Ioc_subset_Ioc_right ht.2))
      change (∫ s in (0:ℝ)..t, v s + z.2 • k s) = _
      rw [intervalIntegral.integral_add (hi _ hv) (hi (fun s => z.2 • k s) (hk.const_smul z.2)),
        intervalIntegral.integral_smul,hp t ht,hpr t ht]
      simp only [F,A,add_apply,        ContinuousLinearMap.smulRight_apply,smul_sub]
      abel
    · exact (show (∫ t in (0:ℝ)..T, unitV (F z t)) =
        ∫ t in (0:ℝ)..T, unitV (F 0 t) from hz').trans (by rw [h0,hz])
  have hi := hex.range_ne_top_of_hasStrictFDerivAt dC dD
  have hh := hL _ _ (fun x => by
    rw [ContinuousLinearMap.intervalIntegral_apply ((pc.clm_comp ac).intervalIntegrable _ _),
      ContinuousLinearMap.intervalIntegral_apply (pc.intervalIntegrable _ _)]
    simp [P,A]) (fun x => by
      simp only [sub_apply,smul_apply,neg_apply]
      rw [ContinuousLinearMap.intervalIntegral_apply ((qc.clm_comp ac).intervalIntegrable _ _),
        ContinuousLinearMap.intervalIntegral_apply (qc.intervalIntegrable _ _)]
      simp [Q,A]) hi (0,1)
  simp only [sub_apply,smul_apply,show ContinuousLinearMap.snd ℝ V ℝ (0,1) = 1 from rfl,smul_eq_mul,mul_one] at hh
  rw [ContinuousLinearMap.intervalIntegral_apply ((pc.clm_comp ac).intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply ((qc.clm_comp ac).intervalIntegrable _ _)] at hh
  simp only [ContinuousLinearMap.comp_apply,A,add_apply,show ContinuousLinearMap.fst ℝ V ℝ (0,1) = 0 from rfl,
    show ContinuousLinearMap.snd ℝ V ℝ (0,1) = 1 from rfl,ContinuousLinearMap.smulRight_apply,one_smul,zero_add] at hh
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  rw [intervalIntegral.integral_add ((show Continuous (fun t => L (P t (w t))) from L.continuous.comp (pc.clm_apply hw)).intervalIntegrable _ _)
    ((show Continuous (fun t => l * Q t (w t)) from continuous_const.mul (qc.clm_apply hw)).intervalIntegrable _ _),
    L.intervalIntegral_comp_comm ((pc.clm_apply hw).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  exact sub_eq_iff_eq_add.mp hh

private lemma boxInt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℝ → V) :
    (∫ t in (0:ℝ)..a, (Ioc 0 b).indicator g t) = ∫ t in (0:ℝ)..min a b, g t := by
  rw [intervalIntegral.integral_of_le ha, setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc,max_self,
    intervalIntegral.integral_of_le (le_min ha hb)]

private lemma corner (hT : 0 < T) {l : ℝ} (ho : Optimal T l V) {f v : ℝ → V}
    (hf : Continuous f) (hn : ∀ t, f t ≠ 0) (hv : MemLp v 2 (vol T))
    (hp : ∀ t ∈ Icc 0 T, (∫ s in (0:ℝ)..t, v s) = f t - f 0)
    (hper : f T = f 0) (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0)
    (he : mass T v = l * mass T f) (n : V) {a : ℝ} (ha : a ∈ Ioo 0 T) :
    DifferentiableAt ℝ (fun t => ⟪n,f t⟫) a := by
  obtain ⟨B,hB,hvar⟩ := variation hT ho hf hn hv hp hper hz he
  let g (t : ℝ) := B t n
  have gc : Continuous g := hB.clm_apply continuous_const
  have tc : Continuous (fun t => t * g t) := continuous_id.mul gc
  let G (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  let H (s : ℝ) := ∫ t in (0:ℝ)..s, t * g t
  have gd : DifferentiableAt ℝ G a := (gc.integral_hasStrictDerivAt 0 a).hasDerivAt.differentiableAt
  have td : DifferentiableAt ℝ H a := (tc.integral_hasStrictDerivAt 0 a).hasDerivAt.differentiableAt
  have d : DifferentiableAt ℝ
      (fun s => ⟪n,f 0⟫ + (H s + s * (G T - G s) - s / T * H T) / 2) a := by fun_prop
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with s hs
  let k := (Ioc 0 s).indicator (fun _ => n) - (fun _ => (s / T) • n)
  let w (t : ℝ) := (min t s - s / T * t) • n
  have h0 : w 0 = 0 := by simp [w,min_eq_left hs.1.le]
  have hk : MemLp k 2 (vol T) :=
    ((memLp_const n).indicator measurableSet_Ioc).sub (memLp_const _)
  have hc : Continuous w := by unfold w; fun_prop
  have hh := hvar w k hc hk (by
    intro t ht
    have hi : IntervalIntegrable ((Ioc 0 s).indicator (fun _ => n)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        ((integrableOn_const (measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc)
    rw [h0,sub_zero]
    unfold k
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, boxInt ht.1 hs.1.le,
      intervalIntegral.integral_const,intervalIntegral.integral_const,sub_zero,sub_zero,
      smul_smul,mul_comm t,← sub_smul]
    ) (by rw [h0]; simp [w,min_eq_right hs.2.le,div_mul_cancel₀ _ hT.ne'])
  have hl : (∫ t in (0:ℝ)..T, ⟪v t,k t⟫) = ⟪n,f s⟫ - ⟪n,f 0⟫ := by
    let u (t : ℝ) := innerSL ℝ n (v t)
    have vi : IntervalIntegrable v volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hv.integrable (by norm_num))
    have ui : IntegrableOn u (Ioc 0 T) :=
      (innerSL ℝ n).integrable_comp (hv.integrable (by norm_num))
    have ei : ∀ t ∈ Icc 0 T, (∫ x in (0:ℝ)..t, u x) = ⟪n,f t⟫ - ⟪n,f 0⟫ := by
      intro t ht
      unfold u
      rw [(innerSL ℝ n).intervalIntegral_comp_comm (vi.mono_set (by
        rw [uIcc_of_le hT.le,uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)),
        hp t ht,map_sub]
      rfl
    have ek (t : ℝ) : ⟪v t,k t⟫ = (Ioc 0 s).indicator u t - s / T * u t := by
      rw [real_inner_comm]
      by_cases ht : t ∈ Ioc 0 s <;>
        simp [k,u,ht,inner_sub_left,real_inner_smul_left]
    simp_rw [ek]
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (ui.indicator measurableSet_Ioc))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (ui.const_mul _)),
      boxInt hT.le hs.1.le, min_eq_right hs.2.le,intervalIntegral.integral_const_mul,
      ei s (Ioo_subset_Icc_self hs),ei T ⟨hT.le,le_rfl⟩,hper,sub_self,mul_zero,sub_zero]
  have hr : (∫ t in (0:ℝ)..T, B t (w t)) = H s + s * (G T - G s) - s / T * H T := by
    have em (t : ℝ) : B t (w t) = min t s * g t - s / T * (t * g t) := by
      simp [w,g,sub_mul,mul_assoc]
    have cm : Continuous (fun t => min t s * g t) := (continuous_id.min continuous_const).mul gc
    simp_rw [em]
    rw [intervalIntegral.integral_sub (cm.intervalIntegrable _ _)
      ((show Continuous (fun t => s / T * (t * g t)) from continuous_const.mul tc).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (cm.intervalIntegrable 0 s)
        (cm.intervalIntegrable s T)]
    have e1 : (∫ t in (0:ℝ)..s, min t s * g t) = H s :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hs.1.le]
        intro t ht
        simp [min_eq_left ht.2])
    have e2 : (∫ t in s..T, min t s * g t) = ∫ t in s..T, s * g t :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le hs.2.le]
        intro t ht
        simp [min_eq_right ht.1])
    rw [e1,e2,intervalIntegral.integral_const_mul,show (∫ t in s..T, g t) = G T - G s from
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (gc.intervalIntegrable 0 s) (gc.intervalIntegrable s T))]
  rw [hl,hr] at hh
  linarith

omit [FiniteDimensional ℝ V] in
private lemma unitScale (x : V) {c : ℝ} (hc : 0 < c) : unitV (c • x) = unitV x := by
  simp only [unitV,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]

private lemma opt (hT : 0 < T) (l : ℝ)
    (hm : ∀ (q : V) (h : ℝ → V), Periodic h T → MemLp h 2 (vol T) →
      (∫ t in (0:ℝ)..T, h t) = 0 →
      mass T (fun s => q + ∫ t in (0:ℝ)..s, h t) = 1 →
      (∃ u : ℝ → V, AEStronglyMeasurable u (vol T) ∧ (∀ᵐ s ∂vol T, ‖u s‖ ≤ 1) ∧
        (∀ᵐ s ∂vol T, (q + ∫ t in (0:ℝ)..s, h t) ≠ 0 →
          u s = unitV (q + ∫ t in (0:ℝ)..s, h t)) ∧ (∫ s in (0:ℝ)..T, u s) = 0) →
      l ≤ mass T h) : Optimal T l V := by
  intro f v hf hv hp he hz
  have hn (g : ℝ → V) : 0 ≤ mass T g :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  rcases (hn f).eq_or_lt with h0|h0
  · rw [← h0,mul_zero]; exact hn _
  let c := (√(mass T f))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsq : c^2 * mass T f = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt h0.le,inv_mul_cancel₀ h0.ne']
  let k (s : ℝ) := c • v (toIocMod hT 0 s)
  have hk (s : ℝ) (hs : s ∈ Ioc 0 T) : k s = c • v s := by
    rw [show k s = c • v (toIocMod hT 0 s) from rfl,toIocMod_eq_self hT |>.mpr (by simpa using hs)]
  have ha : c • v =ᵐ[vol T] k := (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hk t ht).symm
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) :
      c • f 0 + (∫ t in (0:ℝ)..s, k t) = c • f s := by
    rw [intervalIntegral.integral_congr_ae (g := fun t => c • v t) (Eventually.of_forall
      fun t ht => hk t (Ioc_subset_Ioc_right hs.2 (by rwa [uIoc_of_le hs.1] at ht))),
      intervalIntegral.integral_smul,hp s hs,smul_sub,add_sub_cancel]
  have hmass (g b : ℝ → V) (h : ∀ s ∈ Ioc 0 T, g s = c • b s) :
      mass T g = c^2 * mass T b := by
    unfold mass
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [uIoc_of_le hT.le] at hs
    rw [h s hs,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hb := hm (c • f 0) k (fun t => by simp [k,toIocMod_add_right]) ((hv.const_smul c).ae_eq ha)
    (by simpa [he] using hi T ⟨hT.le,le_rfl⟩)
    ((hmass _ f fun s hs => hi s (Ioc_subset_Icc_self hs)).trans hsq) (by
      refine ⟨fun s => unitV (f s), ?_, Eventually.of_forall ?_,?_,hz⟩
      · exact (hf.norm.measurable.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      · intro s
        by_cases h : f s = 0
        · simp [unitV,h]
        · simp [unitV,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs _
        rw [hi s (Ioc_subset_Icc_self hs),unitScale _ hc])
  rw [hmass k v hk] at hb
  calc
    _ ≤ c^2 * mass T v * mass T f := mul_le_mul_of_nonneg_right hb h0.le
    _ = _ := by rw [mul_right_comm,hsq,one_mul]

private lemma trimmed {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {g : ℝ → V} (hg : Continuous g)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ t in (0:ℝ)..x, (Ioc a b).indicator g t) =
      (∫ t in (0:ℝ)..min x b, g t) - ∫ t in (0:ℝ)..min x a, g t := by
  have h : (Ioc a b).indicator g = fun t => (Ioc 0 b).indicator g t - (Ioc 0 a).indicator g t := by
    ext1 t
    simp only [indicator,mem_Ioc]
    split_ifs <;> simp
    all_goals grind
  have hi (c : ℝ) : IntervalIntegrable ((Ioc 0 c).indicator g) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      ((hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc)
  rw [h,intervalIntegral.integral_sub (hi _) (hi _),boxInt hx (ha.trans hab),boxInt hx ha]

private lemma flipArc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
    {f v : ℝ → V} (hf : Continuous f) (hv : Continuous v)
    (hd : ∀ s, HasDerivAt f (v s) s) (hp : f T = f 0)
    (hn : ∀ s, f s ≠ 0) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {l : ℝ} (ho : Optimal T l V) (he : mass T v = l * mass T f)
    (n : V) (hu : ‖n‖ = 1) (ha' : ⟪n,f a⟫ = 0) (hb' : ⟪n,f b⟫ = 0)
    (hzero : ⟪n,∫ t in a..b, unitV (f t)⟫ = 0) : ⟪n,v b⟫ = 0 := by
  let C : V →L[ℝ] V := (innerSL ℝ n).smulRight ((2:ℝ) • n)
  have cn (z : V) : ‖z - C z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real]
    simp only [C,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,norm_smul,
      real_inner_smul_right,hu,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow,
      sq_abs,real_inner_comm z n]
    ring
  let R (g : ℝ → V) (t : ℝ) := g t - (Ioc a b).indicator (C ∘ g) t
  have rn (g : ℝ → V) (t : ℝ) : ‖R g t‖ = ‖g t‖ := by
    by_cases h : t ∈ Ioc a b <;> simp [R,h,cn]
  have mi (g : ℝ → V) (hg : Continuous g) (s : ℝ) :
      IntervalIntegrable ((Ioc a b).indicator (C ∘ g)) volume 0 s := by
    rw [intervalIntegrable_iff]
    exact ((C.continuous.comp hg).integrableOn_uIcc.mono_set uIoc_subset_uIcc).indicator
      measurableSet_Ioc
  have hT := (ha.trans_lt hab).trans hb
  have hca : C (f a) = 0 := by simp [C,ha']
  have hcb : C (f b) = 0 := by simp [C,hb']
  have hcf : Continuous (R f) := by
    have hc : Continuous (fun t => if t ≤ a then (0:V) else if t ≤ b then C (f t) else 0) :=
      continuous_const.if_le (((C.continuous.comp hf).if_le continuous_const continuous_id
        continuous_const (by intro t ht; change t = b at ht; subst t; exact hcb)))
        continuous_id continuous_const (by
          intro t ht
          change t = a at ht
          subst t
          simp [hab.le,hca])
    apply (hf.sub hc).congr
    intro t
    simp only [Pi.sub_apply,R,indicator,mem_Ioc,comp_apply]
    split_ifs <;> grind
  have hvp : MemLp v 2 (vol T) :=
    by
      obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hv.continuousOn
      exact MemLp.of_bound hv.aestronglyMeasurable M ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht => hM t (Ioc_subset_Icc_self ht))
  have hcv : MemLp (R v) 2 (vol T) :=
    hvp.congr_norm (hv.aestronglyMeasurable.sub
      ((C.continuous.comp hv).aestronglyMeasurable.indicator measurableSet_Ioc))
      (Eventually.of_forall fun t => (rn v t).symm)
  have hrf : R f 0 = f 0 := by simp [R,ha.not_gt]
  have hpr (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ t in (0:ℝ)..s, R v t) = R f s - R f 0 := by
    have eft (x : ℝ) : (∫ t in (0:ℝ)..x, v t) = f x - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hv.intervalIntegrable _ _)
    have ect (x : ℝ) : (∫ t in (0:ℝ)..x, (C ∘ v) t) = C (f x) - C (f 0) := by
      rw [show C ∘ v = (fun t => C (v t)) from rfl,
        C.intervalIntegral_comp_comm (hv.intervalIntegrable _ _),eft,map_sub]
    rw [hrf]
    unfold R
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (mi v hv s),eft,
      trimmed ha hab.le (C.continuous.comp hv) s hs.1,ect,ect]
    rcases le_or_gt s a with h|h
    · simp [min_eq_left h,min_eq_left (h.trans hab.le),h.not_gt]
    rcases le_or_gt s b with h'|h'
    · simp [min_eq_right h.le,hca,h,h']
      abel
    · simp [min_eq_right h'.le,min_eq_right h.le,hca,hcb,h'.not_ge]
  have hu' := unitCont hf hn
  have hrz : (∫ t in (0:ℝ)..T, unitV (R f t)) = 0 := by
    let u (t : ℝ) := unitV (f t)
    have huR (t : ℝ) : unitV (R f t) = R u t := by
      unfold unitV
      rw [rn]
      by_cases h : t ∈ Ioc a b <;> simp [R,u,h,unitV,smul_sub]
    simp_rw [huR]
    unfold R
    rw [intervalIntegral.integral_sub (hu'.intervalIntegrable _ _) (mi u hu' T),
      trimmed ha hab.le (C.continuous.comp hu') T hT.le,min_eq_right hb.le,
      min_eq_right (hab.trans hb).le,← eq_sub_of_add_eq'
      (intervalIntegral.integral_add_adjacent_intervals ((C.continuous.comp hu').intervalIntegrable 0 a)
        ((C.continuous.comp hu').intervalIntegrable a b))]
    change (∫ t in (0:ℝ)..T, unitV (f t)) - (∫ t in a..b, C (unitV (f t))) = 0
    rw [hz,C.intervalIntegral_comp_comm (hu'.intervalIntegrable _ _)]
    simp [C,hzero]
  have hreg := corner hT ho hcf (fun t => norm_ne_zero_iff.mp
    (by rw [rn]; exact norm_ne_zero_iff.mpr (hn t))) hcv hpr
    (by rw [hrf]; simp [R,hb.not_ge,hp]) hrz (by simpa only [mass,rn] using he)
    n (a := b) ⟨ha.trans_lt hab,hb⟩
  let g (t : ℝ) := ⟪n,f t⟫
  let j (t : ℝ) := ⟪n,R f t⟫
  have hdg : HasDerivAt g ⟪n,v b⟫ b := by
    simpa [g] using (hasDerivAt_const b n).inner ℝ (hd b)
  have hj : j b = g b := by simp [j,g,R,hab,hcb]
  have hr : HasDerivWithinAt j ⟪n,v b⟫ (Ici b) b := by
    refine hdg.hasDerivWithinAt.congr ?_ hj
    intro t ht
    rcases (show b ≤ t from ht).eq_or_lt with rfl|hlt
    · exact hj
    · simp [j,g,R,hlt.not_ge]
  have hl : HasDerivWithinAt j (-⟪n,v b⟫) (Icc a b) b := by
    refine hdg.neg.hasDerivWithinAt.congr ?_ (by simp [hj,g,hb'])
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t; simp [j,g,R,ha']
    · simp [j,g,R,h,ht.2,C,inner_sub_right,real_inner_smul_right,hu]
      ring
  have e := (hr.derivWithin (uniqueDiffWithinAt_Ici b)).symm.trans
    (hreg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici b))
  have e' := (hl.derivWithin (uniqueDiffOn_Icc hab b (right_mem_Icc.mpr hab.le))).symm.trans
    (hreg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab b (right_mem_Icc.mpr hab.le)))
  linarith

private lemma wrap (hT : 0 < T) (a t : ℝ) :
    ∃ s ∈ Ico a (a+T), ∃ m : ℤ, t = s + m • T :=
  ⟨toIcoMod hT a t, toIcoMod_mem_Ico hT _ _, toIcoDiv hT a t,
    (toIcoMod_add_toIcoDiv_zsmul hT a t).symm⟩

private lemma once {a s t : ℝ} (hs : s ∈ Ico a (a+T)) (ht : t ∈ Ico a (a+T))
    (hT : 0 < T) (m : ℤ) (hm : t = s + m • T) : s = t := by
  rw [← (toIcoMod_eq_self hT).mpr hs,← (toIcoMod_eq_self hT).mpr ht,hm,
    toIcoMod_add_zsmul]

private lemma support {H : ℝ → ℝ → ℝ} (hT : 0 < T) (hc : Continuous (uncurry H))
    (hp : ∀ x, Periodic (H x) T) (hn : ∀ x t, H (x+π) t = -H x t)
    (hu : ∀ x a b, a ∈ Ico 0 T → b ∈ Ico 0 T →
      (∀ t, H x t ≤ H x a) → (∀ t, H x t ≤ H x b) → a = b) (a : ℝ) :
    ∃ x, ∀ t, H x t ≤ H x a := by
  by_contra! hh
  have ex (x : ℝ) : ∃ s ∈ Ioo a (a+T), ∀ t, H x t ≤ H x s := by
    have cc : Continuous (H x) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
      (show a ≤ a+T by linarith)) cc.continuousOn
    have he (t : ℝ) : H x t ≤ H x s := by
      obtain ⟨u,hum,m,rfl⟩ := wrap hT a t
      rw [(hp x).zsmul m u]
      exact hmax (Ico_subset_Icc_self hum)
    obtain ⟨u,hu'⟩ := hh x
    refine ⟨s,⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩,he⟩
    · rintro rfl; exact hu'.not_ge (he u)
    · intro h
      exact hu'.not_ge (by simpa only [h,hp x a] using he u)
  choose s hs he using ex
  have huniq (x t : ℝ) (ht : t ∈ Icc a (a+T)) (hm : H x (s x) ≤ H x t) : t = s x := by
    obtain ⟨u,hu'⟩ := hh x
    have hlt : t < a+T := ht.2.lt_of_ne fun ht' => by
      rw [ht',hp x a] at hm; exact hu'.not_ge ((he x u).trans hm)
    obtain ⟨b,hb,m,em⟩ := wrap hT 0 t
    obtain ⟨c,hc',n,en⟩ := wrap hT 0 (s x)
    rw [zero_add] at hb hc'
    have e := hu x b c hb hc' (fun y => (he x y).trans (hm.trans (by
      rw [em,(hp x).zsmul m b]))) (fun y => (he x y).trans (by rw [en,(hp x).zsmul n c]))
    apply once ⟨ht.1,hlt⟩ (Ioo_subset_Ico_self (hs x)) hT (n-m)
    rw [en,em,e,sub_smul]
    abel
  have cs : Continuous s := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    let K := Icc a (a+T) ∩ {t | ε ≤ dist t (s x)}
    have hk : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
    let U := {p : ℝ × ℝ | H p.1 p.2 < H p.1 (s x)}
    have hU : IsOpen U := isOpen_lt hc (hc.comp (continuous_fst.prodMk continuous_const))
    obtain ⟨u,v,hou,_,hu',hv,hsub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := x)) hk hU (by
        rintro ⟨y,t⟩ ⟨hy,ht,ht'⟩
        have heq : y = x := hy
        subst y
        exact (he x t).lt_of_not_ge fun hm => hε.not_ge (by
          simpa [huniq x t ht hm] using (show ε ≤ dist t (s x) from ht')))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hou.mem_nhds (hu' (mem_singleton x)))
    refine ⟨δ,hδ,fun y hy => by
      by_contra! hy'
      exact (he y (s x)).not_gt (hsub (show (y,s y) ∈ u ×ˢ v from
        ⟨hball hy,hv ⟨Ioo_subset_Icc_self (hs y),hy'⟩⟩))⟩
  let g (x : ℝ) := s x - s (x+π)
  have cg : Continuous g := by unfold g; fun_prop
  have same (x : ℝ) : s (x+π+π) = s x :=
    huniq x _ (Ioo_subset_Icc_self (hs _)) (by simpa only [hn,neg_neg] using he (x+π+π) (s x))
  have ge : g (0+π) = -g 0 := by unfold g; rw [same]; ring
  obtain ⟨x,_,hx⟩ := intermediate_value_uIcc (a := 0) (b := 0+π) cg.continuousOn
    (show (0:ℝ) ∈ uIcc (g 0) (g (0+π)) by rw [ge,mem_uIcc]; rcases le_total 0 (g 0) with h|h <;> grind)
  have eq := sub_eq_zero.mp (show s x - s (x+π) = 0 from hx)
  obtain ⟨y,hy⟩ := hh x
  have hm := he (x+π) a
  rw [hn,hn,← eq] at hm
  linarith [he x y]

private lemma inflection {g w H r : ℝ → ℝ} {b c : ℝ} (hr : ∀ t, 0 < r t)
    (hh : ∀ t, HasDerivAt H (g t / r t) t) (hd : ∀ t, HasDerivAt g (w t) t)
    (hm : ∀ t, H t ≤ H b) (hz : g b = 0) (hw : w b = 0)
    (hc : HasDerivAt w c b) : c = 0 := by
  by_contra hn
  obtain ⟨δ,hδ,hne⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (hc.eventually_ne (c := 0) hn))
  have h2 : deriv (deriv g) b = c := by
    rw [show deriv g = w from funext fun t => (hd t).deriv,hc.deriv]
  have h1 : deriv g b = 0 := (hd b).deriv.trans hw
  have ht (t : ℝ) (h : |t-b| < δ) (hnt : t ≠ b) : g t ≠ 0 := by
    intro he
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
    rw [abs_lt] at h
    rcases lt_or_gt_of_ne hnt with hlt|hlt
    · obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_zero hlt hg.continuousOn
        (he.trans hz.symm) (fun x _ => hd x)
      exact hne u (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,h.1])
        hu.2.ne he'
    · obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_zero hlt hg.continuousOn
        (hz.trans he.symm) (fun x _ => hd x)
      exact hne u (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,h.2])
        hu.1.ne' he'
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  rcases lt_or_gt_of_ne hn with h|h
  · have hmax := isLocalMax_of_deriv_deriv_neg (h2.trans_lt h) h1 (hd b).continuousAt
    obtain ⟨d,hp,he⟩ := Metric.eventually_nhds_iff.mp hmax
    let a := b - min d δ / 2
    have hba : a < b := by unfold a; linarith [lt_min hp hδ]
    obtain ⟨t,hs,e⟩ := exists_hasDerivAt_eq_slope H _ hba hH.continuousOn (fun x _ => hh x)
    have hm' : |t-b| < min d δ := by
      rw [abs_lt]; unfold a at hs; constructor <;> linarith [hs.1,hs.2,lt_min hp hδ]
    have hle : g t ≤ g b := he (by rw [Real.dist_eq]; exact hm'.trans_le (min_le_left _ _))
    have hge : 0 ≤ g t / r t := e.symm ▸ div_nonneg (sub_nonneg.mpr (hm a)) (sub_nonneg.mpr hba.le)
    have hv := (le_div_iff₀ (hr t)).mp hge
    exact ht t (hm'.trans_le (min_le_right _ _)) hs.2.ne (by linarith)
  · have hmin := isLocalMin_of_deriv_deriv_pos (h.trans_eq h2.symm) h1 (hd b).continuousAt
    obtain ⟨d,hp,he⟩ := Metric.eventually_nhds_iff.mp hmin
    let a := b + min d δ / 2
    have hba : b < a := by unfold a; linarith [lt_min hp hδ]
    obtain ⟨t,hs,e⟩ := exists_hasDerivAt_eq_slope H _ hba hH.continuousOn (fun x _ => hh x)
    have hm' : |t-b| < min d δ := by
      rw [abs_lt]; unfold a at hs; constructor <;> linarith [hs.1,hs.2,lt_min hp hδ]
    have hle : g b ≤ g t := he (by rw [Real.dist_eq]; exact hm'.trans_le (min_le_left _ _))
    have hge : g t / r t ≤ 0 := e.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm a)) (sub_nonneg.mpr hba.le))
    have hv := (div_le_iff₀ (hr t)).mp hge
    exact ht t (hm'.trans_le (min_le_right _ _)) hs.1.ne' (by linarith)

private lemma linear_zero {y z k : ℝ → ℝ} (hk : Continuous k) (hy : ∀ t, HasDerivAt y (z t) t)
    (hz : ∀ t, HasDerivAt z (k t * y t) t) {b : ℝ} (h1 : y b = 0) (h2 : z b = 0) :
    ∀ t, y t = 0 := by
  let E (t : ℝ) := y t ^ 2 + z t ^ 2
  let B (t : ℝ) := ∫ s in (0:ℝ)..t, |1 + k s|
  have hb : E b = 0 := by simp [E,h1,h2]
  have hd (t : ℝ) : HasDerivAt E (2*(1+k t)*y t*z t) t := by
    apply (((hy t).pow 2).add ((hz t).pow 2)).congr_deriv
    norm_num; ring
  have db (t : ℝ) : HasDerivAt B |1+k t| t :=
    (((continuous_const.add hk).abs).integral_hasStrictDerivAt 0 t).hasDerivAt
  have bd (t : ℝ) : |2*(1+k t)*y t*z t| ≤ |1+k t| * E t := by
    rw [show 2*(1+k t)*y t*z t = (1+k t)*(2*y t*z t) by ring,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold E
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (y t+z t)],by nlinarith [sq_nonneg (y t-z t)]⟩
  intro t
  suffices E t ≤ 0 by unfold E at this; nlinarith [sq_nonneg (z t)]
  rcases le_total t b with h|h
  · have m : Monotone (fun s => exp (B s) * E s) := by
      apply monotone_of_deriv_nonneg
      · exact fun s => ((db s).exp.mul (hd s)).differentiableAt
      intro s
      rw [((db s).exp.fun_mul (hd s)).deriv,mul_assoc,← mul_add]
      exact mul_nonneg (exp_pos _).le (by linarith [(abs_le.mp (bd s)).1])
    have e := m h
    simp only [hb,mul_zero] at e
    exact nonpos_of_mul_nonpos_right e (exp_pos _)
  · have m : Antitone (fun s => exp (-B s) * E s) := by
      apply antitone_of_deriv_nonpos
      · exact fun s => ((db s).neg.exp.mul (hd s)).differentiableAt
      intro s
      have hneg : HasDerivAt (fun x => -B x) (-|1+k s|) s := (db s).neg
      rw [(hneg.exp.fun_mul (hd s)).deriv,mul_assoc,← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [(abs_le.mp (bd s)).2])
    have e := m h
    simp only [hb,mul_zero] at e
    exact nonpos_of_mul_nonpos_right e (exp_pos _)

omit [FiniteDimensional ℝ V] in
private lemma projDeriv {f : ℝ → V} {v : V} {s : ℝ} (n : V) (h : HasDerivAt f v s) :
    HasDerivAt (fun t => ⟪n,f t⟫) ⟪n,v⟫ s := by
  simpa using (hasDerivAt_const s n).inner ℝ h

private lemma notFlat {f v G : ℝ → V} {k : ℝ → ℝ} (hk : Continuous k)
    (hf : Continuous f) (hn : ∀ s, f s ≠ 0) (hd : ∀ s, HasDerivAt f (v s) s)
    (hg : ∀ s, HasDerivAt G (unitV (f s)) s)
    (hT : 0 < T) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {e d : V} (hsq : ∀ t, ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2)
    (n : V) (hpl : ∃ A B : ℝ, A^2+B^2=1 ∧ n = A • e + B • d)
    (q : ℝ) (hdd : ∀ t, HasDerivAt (fun u => ⟪n,v u⟫)
      (k t * ⟪n,f t⟫ - q / ‖f t‖) t) (b : ℝ) (hm : ∀ t, ⟪n,G t⟫ ≤ ⟪n,G b⟫) :
    ⟪n,f b⟫ = 0 ∧ ⟪n,v b⟫ ≠ 0 := by
  have hr (t : ℝ) := norm_pos_iff.mpr (hn t)
  have hh (t : ℝ) : HasDerivAt (fun u => ⟪n,G u⟫) (⟪n,f t⟫ / ‖f t‖) t := by
    simpa [unitV,real_inner_smul_right,div_eq_inv_mul] using projDeriv n (hg t)
  have h0 := (show IsLocalMax (fun t => ⟪n,G t⟫) b from Eventually.of_forall hm).hasDerivAt_eq_zero (hh b)
  have h1 := (div_eq_zero_iff.mp h0).resolve_right (hr b).ne'
  refine ⟨h1,fun hw => ?_⟩
  have h2 := inflection hr hh (fun t => projDeriv n (hd t)) hm h1 hw (hdd b)
  rw [h1,mul_zero,zero_sub,neg_eq_zero,div_eq_zero_iff] at h2
  have he := h2.resolve_right (hr b).ne'
  subst q
  have hl := linear_zero hk (fun t => projDeriv n (hd t)) (fun t => by
    simpa using hdd t) h1 hw
  obtain ⟨A,B,hAB,rfl⟩ := hpl
  let m := (-B) • e + A • d
  have hu := unitCont hf hn
  obtain ⟨t,_,ht⟩ := meanZero hT ((innerSL ℝ m).continuous.comp hu) (by
    change (∫ t in (0:ℝ)..T, innerSL ℝ m (unitV (f t))) = 0
    rw [(innerSL ℝ m).intervalIntegral_comp_comm (hu.intervalIntegrable _ _),hz,map_zero])
  change ⟪m,unitV (f t)⟫ = 0 at ht
  rw [unitV,real_inner_smul_right] at ht
  have ht' := (mul_eq_zero.mp ht).resolve_left (inv_ne_zero (hr t).ne')
  specialize hl t
  simp only [m,inner_add_left,real_inner_smul_left] at ht' hl
  have hx : ⟪e,f t⟫ = 0 := by linear_combination A*hl - B*ht' - ⟪e,f t⟫*hAB
  have hy : ⟪d,f t⟫ = 0 := by linear_combination B*hl + A*ht' - ⟪d,f t⟫*hAB
  have h := hsq t
  rw [hx,hy] at h
  nlinarith [hr t]

def normal (e d : V) (x : ℝ) := cos x • e + sin x • d

private lemma supporting {f v : ℝ → V} {k : ℝ → ℝ} (hk : Continuous k)
    (hf : Continuous f) (hv : Continuous v) (hn : ∀ s, f s ≠ 0)
    (hd : ∀ s, HasDerivAt f (v s) s)
    (hT : 0 < T) (hp : Periodic f T) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {e d : V} (hee : ‖e‖ = 1) (hdd : ‖d‖ = 1) (hed : ⟪e,d⟫ = 0)
    (hsq : ∀ t, ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2)
    (q : V → ℝ) (hacc : ∀ n t, HasDerivAt (fun u => ⟪n,v u⟫)
      (k t * ⟪n,f t⟫ - q n / ‖f t‖) t)
    {l : ℝ} (ho : Optimal T l V) (he : mass T v = l * mass T f) :
    ∃ H : ℝ → ℝ → ℝ, (∀ x t, HasDerivAt (H x)
      (⟪normal e d x,f t⟫ / ‖f t‖) t) ∧
      (∀ a, ∃ x, (∀ t, H x t ≤ H x a) ∧ ⟪normal e d x,f a⟫ = 0 ∧
        ⟪normal e d x,v a⟫ ≠ 0) ∧
      (∀ x a b, a < b → b < a + T → (∀ t, H x t ≤ H x a) → (∀ t, H x t ≤ H x b) → False) := by
  let u (s : ℝ) := unitV (f s)
  let G (s : ℝ) := ∫ t in (0:ℝ)..s, u t
  let H (x s : ℝ) := ⟪normal e d x,G s⟫
  have hu : Continuous u := unitCont hf hn
  have hg (s : ℝ) : HasDerivAt G (unitV (f s)) s := (hu.integral_hasStrictDerivAt 0 s).hasDerivAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have pg : Periodic G T := by
    intro t
    have h := (hp.comp unitV).intervalIntegral_add_eq t 0
    change (∫ s in t..t+T, u s) = (∫ s in (0:ℝ)..0+T, u s) at h
    rw [zero_add,show (∫ s in (0:ℝ)..T, u s) = 0 from hz] at h
    unfold G
    rw [← intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 0 t)
      (hu.intervalIntegrable t (t+T)),h,add_zero]
  have ph (x : ℝ) : Periodic (H x) T := fun t => by unfold H; rw [pg t]
  have nf (x b : ℝ) (hm : ∀ t, H x t ≤ H x b) :=
    notFlat hk hf hn hd hg hT hz hsq (normal e d x)
      ⟨cos x,sin x,Real.cos_sq_add_sin_sq x,rfl⟩ _ (hacc _) b hm
  have nod (x a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
      (hma : ∀ t, H x t ≤ H x a) (hmb : ∀ t, H x t ≤ H x b) : False := by
    have huN : ‖normal e d x‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      simp [normal,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
        hed,norm_smul,hee,hdd,Real.norm_eq_abs,sq_abs]
    apply (nf x b hmb).2
    refine flipArc ha hab hb hf hv hd (by simpa using hp 0) hn hz ho he _
      huN (nf x a hma).1 (nf x b hmb).1 ?_
    have eab : (∫ t in a..b, unitV (f t)) = G b - G a :=
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable 0 a)
        (hu.intervalIntegrable a b))
    rw [eab,inner_sub_right,sub_eq_zero]
    exact le_antisymm (hma b) (hmb a)
  have uniq (x a b : ℝ) (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T)
      (h1 : ∀ t, H x t ≤ H x a) (h2 : ∀ t, H x t ≤ H x b) : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · exact (nod x a b ha.1 h hb.2 h1 h2).elim
    · exact h
    · exact (nod x b a hb.1 h ha.2 h2 h1).elim
  refine ⟨H,fun x t => ?_,fun a => ?_,?_⟩
  · simpa [H,unitV,div_eq_inv_mul,real_inner_smul_right] using projDeriv (normal e d x) (hg t)
  · obtain ⟨x,hx⟩ := support (H := H) hT (by unfold H uncurry normal; fun_prop)
      ph (by intro x t; simp [H,normal,cos_add_pi,sin_add_pi,inner_add_left,
        real_inner_smul_left]; ring) uniq a
    exact ⟨x,hx,nf x a hx⟩
  intro x a b hab hb hma hmb
  obtain ⟨s,hs,m,em⟩ := wrap hT 0 a
  obtain ⟨t,ht,n,en⟩ := wrap hT 0 b
  rw [zero_add] at hs ht
  have est := uniq x s t hs ht (fun y => (hma y).trans (by rw [em,(ph x).zsmul m s]))
    (fun y => (hmb y).trans (by rw [en,(ph x).zsmul n t]))
  exact hab.ne (once (left_mem_Ico.mpr (by linarith)) ⟨hab.le,hb⟩ hT (n-m)
    (by rw [em,en,est,sub_smul]; abel))

private lemma polar {x y u v r : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (u t) t)
    (hy : ∀ t, HasDerivAt y (v t) t) (hu : Continuous u) (hv : Continuous v)
    (hr : ∀ t, 0 < r t) (hs : ∀ t, r t ^ 2 = x t ^ 2 + y t ^ 2) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ ((x t * v t - y t * u t) / r t ^ 2) t) ∧
      (∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t)) := by
  have rd (t : ℝ) : HasDerivAt r ((x t * u t + y t * v t) / r t) t := by
    have hd := (((hx t).pow 2).add ((hy t).pow 2)).sqrt
      (show x t^2+y t^2 ≠ 0 by rw [← hs t]; exact pow_ne_zero 2 (hr t).ne')
    have sqr (s : ℝ) : √(x s^2 + y s^2) = r s := by rw [← hs,Real.sqrt_sq (hr s).le]
    simp only [Pi.add_apply,Pi.pow_apply,sqr] at hd
    apply hd.congr_deriv
    push_cast
    have := hr t
    field_simp
  have cx := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have cy := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have cr := continuous_iff_continuousAt.mpr fun t => (rd t).continuousAt
  let w (t : ℝ) := (x t * v t - y t * u t) / r t ^ 2
  have cw : Continuous w := ((cx.mul hv).sub (cy.mul hu)).div (cr.pow 2)
    fun t => pow_ne_zero 2 (hr t).ne'
  let z : ℂ := ⟨x 0,y 0⟩
  have hnr : ‖z‖ = r 0 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change √(x 0*x 0 + y 0*y 0) = r 0
    rw [← sq,← sq,← hs,Real.sqrt_sq (hr _).le]
  let θ (t : ℝ) := (∫ s in (0:ℝ)..t, w s) + z.arg
  have hd (t : ℝ) : HasDerivAt θ (w t) t :=
    (cw.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const _
  refine ⟨θ,hd,?_⟩
  let D (t : ℝ) := (x t * cos (θ t) + y t * sin (θ t)) / r t
  have dd (t : ℝ) : HasDerivAt D 0 t := by
    refine ((((hx t).mul (hd t).cos).add ((hy t).mul (hd t).sin)).fun_div
      (rd t) (hr t).ne').congr_deriv ?_
    dsimp only [w,Pi.add_apply,Pi.mul_apply]
    have := hr t
    field_simp
    rw [hs t]
    ring
  have h0 : D 0 = 1 := by
    have hc := Complex.norm_mul_cos_arg z
    have hsi := Complex.norm_mul_sin_arg z
    rw [hnr] at hc hsi
    change r 0 * cos z.arg = x 0 at hc
    change r 0 * sin z.arg = y 0 at hsi
    unfold D
    rw [show θ 0 = z.arg by simp [θ],div_eq_iff (hr _).ne']
    rw [← hc,← hsi]
    nlinarith [congrArg (fun a => r 0 * a) (cos_sq_add_sin_sq z.arg)]
  intro t
  have ht : D t = 1 := (is_const_of_deriv_eq_zero
    (fun s => (dd s).differentiableAt) (fun s => (dd s).deriv) t 0).trans h0
  unfold D at ht
  rw [div_eq_iff (hr t).ne',one_mul] at ht
  have hh : (x t - r t * cos (θ t))^2 + (y t - r t * sin (θ t))^2 = 0 := by
    linear_combination -hs t - 2*r t*ht + r t^2 * cos_sq_add_sin_sq (θ t)
  exact ⟨sub_eq_zero.mp (by nlinarith [sq_nonneg (y t-r t*sin (θ t))]),
    sub_eq_zero.mp (by nlinarith [sq_nonneg (x t-r t*cos (θ t))])⟩

private lemma oneTurn {θ r w : ℝ → ℝ} {H : ℝ → ℝ → ℝ} (hT : 0 < T)
    (_hr : ∀ t, 0 < r t) (rd : Differentiable ℝ r)
    (hd : ∀ t, HasDerivAt θ (w t) t) (hw : Continuous w) (h0 : 0 ≤ w 0)
    (hp : ∀ t, cos (θ (t+T)) = cos (θ t) ∧ sin (θ (t+T)) = sin (θ t))
    (hH : ∀ x t, HasDerivAt (H x) (cos (θ t - x)) t)
    (hs : ∀ t, ∃ x, (∀ s, H x s ≤ H x t) ∧ cos (θ t - x) = 0 ∧
      ∃ z ≠ (0:ℝ), HasDerivAt (fun s => r s * cos (θ s - x)) z t)
    (hu : ∀ x a b, a < b → b < a + T → (∀ t, H x t ≤ H x a) → (∀ t, H x t ≤ H x b) → False) :
    (∀ t, 0 < w t) ∧ (∀ t, θ (t+T) = θ t + 2 * π) := by
  have hn (t : ℝ) : w t ≠ 0 := by
    obtain ⟨x,_,hc,z,hz,hg⟩ := hs t
    intro h
    have eq := hg.unique ((rd t).hasDerivAt.fun_mul ((hd t).sub_const x).cos)
    exact hz (by simpa [hc,h] using eq)
  have hw' (t : ℝ) : 0 < w t := by
    by_contra! h
    obtain ⟨s,_,he⟩ := intermediate_value_uIcc (a := 0) (b := t) hw.continuousOn
      (show (0:ℝ) ∈ uIcc (w 0) (w t) from mem_uIcc.mpr (.inr ⟨h,h0⟩))
    exact hn s he
  have hs' (t : ℝ) : ∃ x, (∀ s, H x s ≤ H x t) ∧ cos (θ t - x) = 0 ∧
      sin (θ t - x) = 1 := by
    obtain ⟨x,hm,hc,_⟩ := hs t
    refine ⟨x,hm,hc,?_⟩
    have hsq := sin_sq_add_cos_sq (θ t-x)
    rw [hc] at hsq
    suffices 0 ≤ sin (θ t-x) by nlinarith
    by_contra! h
    have dg : deriv (H x) = fun s => cos (θ s-x) := funext fun s => (hH x s).deriv
    have hd2 : 0 < deriv (deriv (H x)) t := by
      rw [dg,((hd t).sub_const x).cos.deriv]
      exact mul_pos (neg_pos.mpr h) (hw' t)
    have hmin := isLocalMin_of_deriv_deriv_pos hd2 (by rw [dg];exact hc) (hH x t).continuousAt
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hmin
    let u := t + min δ T / 2
    have ht : t < u := by unfold u; linarith [lt_min hδ hT]
    have hu' : u < t + T := by unfold u; linarith [min_le_right δ T]
    have hle : H x t ≤ H x u := hb (by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr ht)]
      unfold u
      linarith [min_le_left δ T])
    exact hu x t u ht hu' hm (fun s => (hm s).trans hle)
  have inc : StrictMono θ := strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; exact hw' t
  refine ⟨hw',fun t => ?_⟩
  have hc : cos (θ (t+T)-θ t) = 1 := by
    rw [cos_sub,(hp t).1,(hp t).2,← sq,← sq,cos_sq_add_sin_sq]
  obtain ⟨m,hm⟩ := (cos_eq_one_iff _).mp hc
  have hm0 : (0:ℝ) < (m:ℝ) := pos_of_mul_pos_left ((sub_pos.mpr (inc
    (show t < t+T by linarith))).trans_eq hm.symm) (by positivity)
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by
    have : (0:ℤ) < m := by exact_mod_cast hm0
    exact_mod_cast (show (1:ℤ) ≤ m by omega)
  have hle : θ t + 2*π ≤ θ (t+T) := by nlinarith [pi_pos]
  apply le_antisymm _ hle
  by_contra! h
  have ct : Continuous θ := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨b,hb,hθ⟩ := intermediate_value_Icc (show t ≤ t+T by linarith) ct.continuousOn
    (show θ t + 2*π ∈ Icc (θ t) (θ (t+T)) from ⟨by linarith [pi_pos],h.le⟩)
  obtain ⟨x,hx,xc,xs⟩ := hs' t
  obtain ⟨y,hy,yc,ys⟩ := hs' b
  have hxy (s : ℝ) : cos (θ s-x) = cos (θ s-y) := by
    rw [hθ,add_sub_right_comm,cos_add_two_pi] at yc
    rw [hθ,add_sub_right_comm,sin_add_two_pi] at ys
    rw [show θ s - x = (θ s-θ t) + (θ t-x) by ring,
      show θ s - y = (θ s-θ t) + (θ t-y) by ring,cos_add,cos_add,xc,yc,xs,ys]
  have hdif (s : ℝ) : HasDerivAt (fun s => H x s - H y s) 0 s :=
    ((hH x s).sub (hH y s)).congr_deriv (sub_eq_zero.mpr (hxy s))
  have ht : t < b := hb.1.lt_of_ne fun e => by rw [← e] at hθ; linarith [pi_pos]
  have hbt : b < t+T := hb.2.lt_of_ne fun e => by rw [e] at hθ; linarith
  refine hu x t b ht hbt hx fun s => ?_
  have eq := is_const_of_deriv_eq_zero (fun u => (hdif u).differentiableAt)
    (fun u => (hdif u).deriv) s b
  change H x s - H y s = H x b - H y b at eq
  linarith [hy s]

private def Orbit : Prop :=
    ∃ (c P : ℝ) (Y₁ Y₂ θ : ℝ → ℝ), c ≠ 0 ∧ 0 < P ∧
      (∀ t, HasDerivAt Y₁ (deriv Y₁ t) t ∧ HasDerivAt Y₂ (deriv Y₂ t) t ∧
        HasDerivAt (deriv Y₁) (-Y₁ t - c * Y₂ t ^ 2 / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t ∧
        HasDerivAt (deriv Y₂) (-Y₂ t + c * (Y₁ t * Y₂ t) / √(Y₁ t ^ 2 + Y₂ t ^ 2) ^ 3) t) ∧
      Periodic Y₁ P ∧ Periodic Y₂ P ∧ (∀ t, 0 < Y₁ t ^ 2 + Y₂ t ^ 2) ∧
      (∀ t, HasDerivAt θ (deriv θ t) t) ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + P) = θ t + 2 * π) ∧
      (∀ t, Y₁ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * cos (θ t) ∧
            Y₂ t = √(Y₁ t ^ 2 + Y₂ t ^ 2) * sin (θ t)) ∧
      ∫ t in (0 : ℝ)..P, Y₁ t / √(Y₁ t ^ 2 + Y₂ t ^ 2) = 0

private lemma rescale (hT : 0 < T) {l ν : ℝ} (hl : 0 < l) (hn : 0 < ν)
    {x y r u v θ w : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : ∀ t, HasDerivAt u (-l * x t - ν * y t^2 / r t^3) t)
    (hv : ∀ t, HasDerivAt v (-l * y t + ν * (x t * y t) / r t^3) t)
    (px : Periodic x T) (py : Periodic y T)
    (hr : ∀ t, 0 < r t) (hs : ∀ t, r t^2 = x t^2 + y t^2)
    (hd : ∀ t, HasDerivAt θ (w t) t) (hw : ∀ t, 0 < w t)
    (hp : ∀ t, θ (t+T) = θ t + 2*π)
    (hc : ∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t))
    (hz : ∫ t in (0:ℝ)..T, x t / r t = 0) : Orbit := by
  let a := √l
  have ha : 0 < a := Real.sqrt_pos_of_pos hl
  have h2 : a^2 = l := Real.sq_sqrt hl.le
  let S (f : ℝ → ℝ) (t : ℝ) := f (t/a)
  have d (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t) (t : ℝ) :
      HasDerivAt (S f) (g (t/a) / a) t := by
    apply ((h (t/a)).comp t ((hasDerivAt_id' t).div_const a)).congr_deriv
    ring
  have de (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t) :
      deriv (S f) = fun t => g (t/a)/a := funext fun t => (d _ _ h t).deriv
  have per (t : ℝ) : (t + T*a)/a = t/a + T := by rw [add_div,mul_div_cancel_right₀ _ ha.ne']
  have rad (t : ℝ) : √(S x t ^ 2 + S y t ^ 2) = r (t/a) := by
    unfold S
    rw [← hs,Real.sqrt_sq (hr _).le]
  refine ⟨ν/l,T*a,S x,S y,S θ,(div_pos hn hl).ne',mul_pos hT ha,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    refine ⟨(d _ _ hx t).differentiableAt.hasDerivAt,(d _ _ hy t).differentiableAt.hasDerivAt,?_,?_⟩
    · rw [de _ _ hx,rad]
      apply ((d _ _ hu t).div_const a).congr_deriv
      unfold S
      have := hr (t/a)
      rw [← h2]
      field_simp
    · rw [de _ _ hy,rad]
      apply ((d _ _ hv t).div_const a).congr_deriv
      unfold S
      have := hr (t/a)
      rw [← h2]
      field_simp
  · intro t; unfold S; rw [per,px _]
  · intro t; unfold S; rw [per,py _]
  · intro t; unfold S; rw [← hs]; exact pow_pos (hr _) _
  · exact fun t => (d _ _ hd t).differentiableAt.hasDerivAt
  · intro t; rw [de _ _ hd]; exact div_pos (hw _) ha
  · intro t; unfold S; rw [per,hp]
  · intro t; rw [rad]; exact hc _
  · simp_rw [rad]
    change (∫ t in (0:ℝ)..T*a, x (t/a) / r (t/a)) = 0
    rw [intervalIntegral.integral_comp_div (fun s => x s / r s) ha.ne',
      zero_div,mul_div_cancel_right₀ _ ha.ne',hz,smul_zero]

private lemma fromPlanar {f v : ℝ → V} (hf : Continuous f) (hv : Continuous v)
    (hn : ∀ s, f s ≠ 0) (hd : ∀ s, HasDerivAt f (v s) s)
    (hT : 0 < T) (hp : Periodic f T) (hz : ∫ t in (0:ℝ)..T, unitV (f t) = 0)
    {e d : V} (hee : ‖e‖ = 1) (hdd : ‖d‖ = 1) (hed : ⟪e,d⟫ = 0)
    (hsq : ∀ t, ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2)
    (hdir : 0 ≤ ⟪e,f 0⟫ * ⟪d,v 0⟫ - ⟪d,f 0⟫ * ⟪e,v 0⟫)
    {l ν : ℝ} (hl : 0 < l) (hν : 0 < ν)
    (ho : Optimal T l V) (he : mass T v = l * mass T f)
    (hacc : ∀ n t, HasDerivAt (fun u => ⟪n,v u⟫)
      ((-l + ν * ⟪e,f t⟫ / ‖f t‖^3) * ⟪n,f t⟫ - ν * ⟪n,e⟫ / ‖f t‖) t) :
    Orbit := by
  let x (t : ℝ) := ⟪e,f t⟫
  let y (t : ℝ) := ⟪d,f t⟫
  let u (t : ℝ) := ⟪e,v t⟫
  let z (t : ℝ) := ⟪d,v t⟫
  let r (t : ℝ) := ‖f t‖
  have hr (t : ℝ) : 0 < r t := norm_pos_iff.mpr (hn t)
  have hx (t : ℝ) : HasDerivAt x (u t) t := projDeriv e (hd t)
  have hy (t : ℝ) : HasDerivAt y (z t) t := projDeriv d (hd t)
  have cu : Continuous u := (innerSL ℝ e).continuous.comp hv
  have cz : Continuous z := (innerSL ℝ d).continuous.comp hv
  have rc : Continuous r := hf.norm
  have rsq (t : ℝ) : r t ^ 2 = x t ^ 2 + y t ^ 2 := hsq t
  obtain ⟨θ,ht,hpol⟩ := polar hx hy cu cz hr rsq
  let w (t : ℝ) := (x t * z t - y t * u t) / r t ^ 2
  have wc : Continuous w := by
    have cx : Continuous x := (innerSL ℝ e).continuous.comp hf
    have cy : Continuous y := (innerSL ℝ d).continuous.comp hf
    exact ((cx.mul cz).sub (cy.mul cu)).div (rc.pow 2) fun t => pow_ne_zero _ (hr t).ne'
  have hk : Continuous (fun t => -l + ν * ⟪e,f t⟫ / ‖f t‖^3) := by
    have cx : Continuous (fun t => ⟪e,f t⟫) := (innerSL ℝ e).continuous.comp hf
    have cν : Continuous (fun t => ν * ⟪e,f t⟫) := continuous_const.mul cx
    have cr : Continuous (fun t => ‖f t‖ ^ 3) := hf.norm.pow 3
    exact (continuous_const (y := -l)).add (cν.div cr fun t =>
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (hn t)))
  obtain ⟨H,hH,hs,hu⟩ := supporting hk hf hv hn hd hT hp hz hee hdd hed hsq
    (fun n => ν * ⟪n,e⟫) hacc ho he
  have rr : Differentiable ℝ r := (show Differentiable ℝ f from
    fun t => (hd t).differentiableAt).norm ℝ hn
  have hnrm (a t : ℝ) : ⟪normal e d a,f t⟫ = r t * cos (θ t - a) := by
    rw [normal,inner_add_left,real_inner_smul_left,real_inner_smul_left,cos_sub]
    change cos a * x t + sin a * y t = _
    rw [(hpol t).1,(hpol t).2]
    ring
  have ph (t : ℝ) : cos (θ (t+T)) = cos (θ t) ∧ sin (θ (t+T)) = sin (θ t) := by
    have pr : r (t+T) = r t := by unfold r; rw [hp t]
    have px : x (t+T) = x t := by unfold x; rw [hp t]
    have py : y (t+T) = y t := by unfold y; rw [hp t]
    rw [(hpol _).1,(hpol t).1,pr] at px
    rw [(hpol _).2,(hpol t).2,pr] at py
    exact ⟨mul_left_cancel₀ (hr t).ne' px,mul_left_cancel₀ (hr t).ne' py⟩
  have ht' := oneTurn (H := H) hT hr rr ht wc (div_nonneg hdir (sq_nonneg _)) ph
    (fun a t => (hH a t).congr_deriv (by rw [hnrm,mul_div_cancel_left₀ _ (hr t).ne'])) (by
      intro t
      obtain ⟨a,hm,hg,hv'⟩ := hs t
      rw [hnrm] at hg
      refine ⟨a,hm,(mul_eq_zero.mp hg).resolve_left (hr t).ne',_,hv',?_⟩
      exact (projDeriv (normal e d a) (hd t)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => (hnrm a s).symm)) hu
  refine rescale hT hl hν hx hy ?_ ?_ (hp.comp (innerSL ℝ e)) (hp.comp (innerSL ℝ d))
    hr rsq ht ht'.1 ht'.2 hpol ?_
  · intro t
    apply (hacc e t).congr_deriv
    rw [real_inner_self_eq_norm_sq,hee]
    change (-l + ν * x t / r t ^ 3) * x t - ν * 1 ^ 2 / r t = _
    have := hr t
    field_simp
    linear_combination -ν * rsq t
  · intro t
    apply (hacc d t).congr_deriv
    rw [real_inner_comm e d,hed]
    unfold r x y
    ring
  · have hh := (innerSL ℝ e).intervalIntegral_comp_comm ((unitCont hf hn).intervalIntegrable
      (μ := volume) 0 T)
    rw [hz,map_zero] at hh
    simpa [unitV,x,r,real_inner_smul_right,div_eq_inv_mul] using hh

private lemma finish {f v : ℝ → V} {e d : V} {l ν : ℝ}
    (hT : 0 < T) (hl : 0 < l) (hν : 0 < ν)
    (hee : ‖e‖ = 1) (hdd : ‖d‖ = 1) (hed : ⟪e,d⟫ = 0)
    (ho : Optimal T l V)
    (hfT : f T = f 0) (hvT : Periodic v T)
    (hn : ∀ s, f s ≠ 0) (hd : ∀ s, HasDerivAt f (v s) s)
    (ha : ∀ s, HasDerivAt v (-(l • f s) - ‖f s‖⁻¹ •
      (ν • e - ⟪unitV (f s),ν • e⟫ • unitV (f s))) s)
    (hz : ∫ s in (0:ℝ)..T, unitV (f s) = 0)
    (hpl : ∀ t ∈ Ioo 0 T, f t = ⟪e,f t⟫ • e + ⟪d,f t⟫ • d) : Orbit := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hv : Continuous v := continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt
  have hp : Periodic f T := by
    have dh (t : ℝ) : HasDerivAt (fun s => f (s+T) - f s) 0 t := by
      have h := (hd (t+T)).scomp t ((hasDerivAt_id' t).add_const T)
      exact (h.sub (hd t)).congr_deriv (by simp [hvT t])
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (dh s).differentiableAt)
      (fun s => (dh s).deriv) t 0
    simpa [hfT,sub_eq_zero] using h
  have hacc (n : V) (t : ℝ) : HasDerivAt (fun u => ⟪n,v u⟫)
      ((-l + ν * ⟪e,f t⟫ / ‖f t‖^3) * ⟪n,f t⟫ - ν * ⟪n,e⟫ / ‖f t‖) t := by
    apply (projDeriv n (ha t)).congr_deriv
    simp only [unitV,inner_sub_right,inner_neg_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (f t) e]
    have := norm_pos_iff.mpr (hn t)
    field_simp
    ring
  have en : mass T v = l * mass T f := by
    have dg (t : ℝ) : HasDerivAt (fun s => ⟪f s,v s⟫)
        (‖v t‖^2 - l * ‖f t‖^2) t := by
      apply ((hd t).inner ℝ (ha t)).congr_deriv
      simp only [unitV,inner_sub_right,inner_neg_right,real_inner_smul_left,
        real_inner_smul_right,real_inner_self_eq_norm_sq]
      have := norm_pos_iff.mpr (hn t)
      field_simp
      ring
    have hc : Continuous (fun t => l * ‖f t‖^2) := continuous_const.mul (hf.norm.pow 2)
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
      (fun t _ => dg t) (((hv.norm.pow 2).sub hc).intervalIntegrable _ _)
    rw [hfT,show v T = v 0 by simpa using hvT 0,sub_self,
      intervalIntegral.integral_sub ((show Continuous (fun t => ‖v t‖ ^ 2) from
        hv.norm.pow 2).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hi
    exact sub_eq_zero.mp hi
  have hs (t : ℝ) : ‖f t‖^2 = ⟪e,f t⟫^2 + ⟪d,f t⟫^2 := by
    obtain ⟨s,hs,m,rfl⟩ := wrap hT 0 t
    rw [hp.zsmul m s]
    have hp' : EqOn f (fun u => ⟪e,f u⟫ • e + ⟪d,f u⟫ • d) (Ioo 0 T) :=
      fun t ht => hpl t ht
    have heq := hp'.closure hf (by fun_prop)
    rw [closure_Ioo hT.ne] at heq
    rw [zero_add] at hs
    conv_lhs => rw [heq (Ico_subset_Icc_self hs)]
    simp [norm_add_sq_real,norm_smul,hee,hdd,real_inner_smul_left,real_inner_smul_right,
      hed,Real.norm_eq_abs,sq_abs]
  rcases le_total 0 (⟪e,f 0⟫ * ⟪d,v 0⟫ - ⟪d,f 0⟫ * ⟪e,v 0⟫) with h|h
  · exact fromPlanar hf hv hn hd hT hp hz hee hdd hed hs h hl hν ho en hacc
  · exact fromPlanar hf hv hn hd hT hp hz hee (d := -d) (by simpa using hdd)
      (by simp [hed]) (fun t => by simpa using hs t)
      (by simp only [inner_neg_left]; linarith) hl hν ho en hacc

end Oval
end

open Oval

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R2.H3 := by
  intro m _ V p2 mu ev en sg adm fc q h v e d ν hadm hl _ hmin he hd hed hν hpl hn hp ha hz
  have hT : 0 < p2 := mul_pos (show (0:ℝ) < 2 by norm_num) Real.pi_pos
  have ho : Optimal p2 (en h) V := by
    refine opt hT (en h) ?_
    intro q' k hk hk' hk0 hm hu
    exact hmin q' k ⟨hk,hk',hk0,hm,hu⟩
  exact finish (f := ev q h) (v := v) hT hl hν he hd hed ho
    (by simp only [ev,hadm.2.2.1,intervalIntegral.integral_same]) hp hn
    (fun s => (ha s).1) (fun s => (ha s).2) hz (fun t ht => (hpl t ht).1)
