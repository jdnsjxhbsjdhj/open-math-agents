import OMAReductions.R_mo_373510_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Smooth local ODE flow proof adapted from Evan Smith (@evnsnclr), mo-301200.lean.

namespace OMA.P_mo_373510_R1_H2_R1_H1_R1_H2

open scoped BigOperators ContDiff Topology
open Set Filter ContinuousLinearMap

variable {K E G : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def postcomp (F : E → G) (hF : Continuous F) (u : C(K, E)) : C(K, G) :=
  (⟨F, hF⟩ : C(E, G)).comp u

private noncomputable def pointwiseApp :
    C(K, E →L[ℝ] G) →L[ℝ] C(K, E) →L[ℝ] C(K, G) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : C(K, E →L[ℝ] G)) (u : C(K, E)) =>
      (⟨fun k => a k (u k), a.continuous.clm_apply u.continuous⟩ : C(K, G)))
      (by intros; ext; simp [add_apply])
      (by intros; ext; simp)
      (by intros; ext; simp)
      (by intros; ext; simp))
    1 (by
      intro a u
      rw [one_mul]
      change ‖(⟨fun k => a k (u k), _⟩ : C(K, G))‖ ≤ ‖a‖ * ‖u‖
      refine (ContinuousMap.norm_le (⟨fun k => a k (u k),
        a.continuous.clm_apply u.continuous⟩ : C(K, G))
        (mul_nonneg (norm_nonneg a) (norm_nonneg u))).2 fun k => ?_
      exact ((a k).le_opNorm (u k)).trans
        (mul_le_mul (a.norm_coe_le_norm k) (u.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _)))

private theorem postcomp_hasFDerivAt {F : E → G}
    (hF : ContDiff ℝ ∞ F) (u : C(K, E)) :
    HasFDerivAt (postcomp F hF.continuous)
      (pointwiseApp (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := hF.continuous_fderiv (by simp)
  have hcompact : IsCompact (Metric.closedBall (0 : E) (‖u‖ + 1)) :=
    isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hcont.continuousOn) c hc
  refine Filter.mem_of_superset (Metric.ball_mem_nhds u (lt_min hδ zero_lt_one)) ?_
  intro v hv
  have hv' : ‖v - u‖ < min δ 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro k
  have hk : ‖v k - u k‖ ≤ ‖v - u‖ := (v - u).norm_coe_le_norm k
  have hu : u k ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [u.norm_coe_le_norm k]
  have hmem : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      z ∈ Metric.closedBall (0 : E) (‖u‖ + 1) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z (u k) 0).trans (by
      linarith [show dist (u k) 0 ≤ ‖u‖ by simpa using u.norm_coe_le_norm k,
        hv'.trans_le (min_le_right δ 1)])
  have hdiff : ∀ z : E, HasFDerivAt (fun y => F y - fderiv ℝ F (u k) y)
      (fderiv ℝ F z - fderiv ℝ F (u k)) z := fun z =>
    ((hF.differentiable (by simp) z).hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)
  have hbound : ∀ z ∈ Metric.closedBall (u k) ‖v - u‖,
      ‖fderiv ℝ F z - fderiv ℝ F (u k)‖ ≤ c := by
    intro z hz
    rw [← dist_eq_norm]
    exact (hδbound z (hmem z hz) (u k) hu
      ((Metric.mem_closedBall.mp hz).trans_lt (hv'.trans_le (min_le_left δ 1)))).le
  have hm := (convex_closedBall (u k) ‖v - u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hdiff z).hasFDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg (v - u)))
    (show v k ∈ Metric.closedBall (u k) ‖v - u‖ by simpa [Metric.mem_closedBall, dist_eq_norm] using hk)
  change ‖F (v k) - F (u k) - fderiv ℝ F (u k) (v k - u k)‖ ≤ c * ‖v - u‖
  rw [map_sub]
  calc
    _ = ‖(F (v k) - fderiv ℝ F (u k) (v k)) -
          (F (u k) - fderiv ℝ F (u k) (u k))‖ := congrArg norm (by abel)
    _ ≤ c * ‖v k - u k‖ := hm
    _ ≤ c * ‖v - u‖ := mul_le_mul_of_nonneg_left hk hc.le

private theorem postcomp_contDiff_nat (n : ℕ) {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ n (postcomp (K := K) F hF.continuous) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u =>
      (postcomp_hasFDerivAt hF u).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hd := fun u : C(K, E) => postcomp_hasFDerivAt hF u
    refine ⟨fun u => (hd u).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (postcomp F hF.continuous) =
        fun u : C(K, E) => pointwiseApp
          (postcomp (fderiv ℝ F) (hF.continuous_fderiv (by simp)) u) :=
      funext fun u => (hd u).fderiv
    rw [he]
    exact (pointwiseApp (K := K) (E := E) (G := G)).contDiff.comp
      (ih ((contDiff_infty_iff_fderiv.mp hF).2))

private theorem postcomp_contDiff {F : E → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (postcomp (K := K) F hF.continuous) :=
  contDiff_infty.mpr fun n => postcomp_contDiff_nat n hF

open MeasureTheory intervalIntegral

private abbrev FlowInterval := Icc (-1 : ℝ) 1

private theorem zero_mem_flowInterval : (0 : ℝ) ∈ FlowInterval := by norm_num [FlowInterval]

private def flowOne : FlowInterval := ⟨1, right_mem_Icc.mpr (by norm_num)⟩

private noncomputable def clampTime : ℝ → FlowInterval := projIcc (-1) 1 (by norm_num)

private theorem clampTime_continuous : Continuous clampTime := continuous_projIcc

private theorem clampTime_apply (s : FlowInterval) : clampTime s = s :=
  projIcc_of_mem (by norm_num) s.property

private theorem uIcc_subset_flowInterval (s : FlowInterval) : uIcc (0 : ℝ) (s : ℝ) ⊆ FlowInterval := by
  apply uIcc_subset_Icc zero_mem_flowInterval s.property

variable [CompleteSpace E]

private noncomputable def pathIntegral :
    C(FlowInterval, E) →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r),
        (differentiable_integral_of_continuous
          (u.continuous.comp clampTime_continuous)).continuous.comp continuous_subtype_val⟩
      map_add' := by
        intro u v
        ext s
        exact integral_add ((u.continuous.comp clampTime_continuous).intervalIntegrable _ _)
          ((v.continuous.comp clampTime_continuous).intervalIntegrable _ _)
      map_smul' := by
        intro a u
        ext s
        exact intervalIntegral.integral_smul a (fun r => u (clampTime r)) }
    1 (by
      intro u
      change ‖(⟨fun s => ∫ r in 0..(s : ℝ), u (clampTime r), _⟩ : C(FlowInterval, E))‖ ≤ 1 * ‖u‖
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ?_
      change ‖∫ r in 0..(s : ℝ), u (clampTime r)‖ ≤ ‖u‖
      refine (norm_integral_le_of_norm_le_const fun r _ => u.norm_coe_le_norm (clampTime r)).trans ?_
      simp only [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))

private noncomputable def constPath : E →L[ℝ] C(FlowInterval, E) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const _
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (by
      intro x
      change ‖ContinuousMap.const FlowInterval x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl)

private theorem smoothInverseOn {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A → B} {a : A} {L : A ≃L[ℝ] B}
    (_hf : ContDiffAt ℝ ∞ f a) (hL : HasFDerivAt f (L : A →L[ℝ] B) a)
    (W : Set A) (hW : IsOpen W) (haW : a ∈ W)
    (hsm : ContDiffOn ℝ ∞ f W)
    (e : OpenPartialHomeomorph A B) (he : (e : A → B) = f) (ha : a ∈ e.source) :
    ∃ T : Set B, IsOpen T ∧ f a ∈ T ∧ T ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm T := by
  let R : Set (A →L[ℝ] B) := Set.range ((↑) : (A ≃L[ℝ] B) → A →L[ℝ] B)
  let S := W ∩ (fderiv ℝ f) ⁻¹' R
  have hS : IsOpen S := (hsm.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage
    hW ContinuousLinearEquiv.isOpen
  have haS : a ∈ S := ⟨haW, ⟨L, hL.fderiv.symm⟩⟩
  let T := e.target ∩ e.symm ⁻¹' S
  have hT : IsOpen T := e.continuousOn_symm.isOpen_inter_preimage e.open_target hS
  have haT : f a ∈ T := by
    rw [← he]
    exact ⟨e.map_source ha, by simpa only [mem_preimage, e.left_inv ha] using haS⟩
  refine ⟨T, hT, haT, inter_subset_left, fun y hy => ?_⟩
  have hyW : e.symm y ∈ W := hy.2.1
  obtain ⟨M, hM⟩ := hy.2.2
  have hyS := hsm.contDiffAt (hW.mem_nhds hyW)
  have hyM := (hyS.differentiableAt (by simp)).hasFDerivAt
  rw [← hM] at hyM
  rw [← he] at hyM hyS
  exact (e.contDiffAt_symm hy.1 hyM hyS).contDiffWithinAt

private noncomputable def rescaledPath (u : C(FlowInterval, E)) (r : ℝ) : C(FlowInterval, E) :=
  ⟨fun s => u (clampTime (r * s)), u.continuous.comp
    (clampTime_continuous.comp (continuous_const.mul continuous_subtype_val))⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem norm_rescaledPath_sub_const_le (u : C(FlowInterval, E)) (r : ℝ) (p : E) :
    ‖rescaledPath u r - constPath p‖ ≤ ‖u - constPath p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s =>
    (u - constPath p).norm_coe_le_norm (clampTime (r * s))

private theorem scaledTime_mem {r : ℝ} (hr : |r| ≤ 1) (s : FlowInterval) :
    r * (s : ℝ) ∈ FlowInterval := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul hr (abs_le.mpr s.property) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [FiniteDimensional ℝ E] in
private theorem rescaledPath_eq {F : E → E} (hF : Continuous F) {q : E} {T r : ℝ}
    (u : C(FlowInterval, E)) (hr : |r| ≤ 1)
    (hu : u = constPath q + T • pathIntegral (postcomp F hF u)) :
    rescaledPath u r =
      constPath q + (T * r) • pathIntegral (postcomp F hF (rescaledPath u r)) := by
  ext s
  let s' : FlowInterval := ⟨r * (s : ℝ), scaledTime_mem hr s⟩
  have hcl : clampTime (r * (s : ℝ)) = s' := clampTime_apply s'
  have hEq := congrArg (fun f : C(FlowInterval, E) => f s') hu
  change u s' = q + T • ∫ z in 0..(s' : ℝ), F (u (clampTime z)) at hEq
  change u (clampTime (r * (s : ℝ))) =
    q + (T * r) • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  rw [hcl, hEq, mul_smul]
  congr 2
  change (∫ z in 0..r * (s : ℝ), F (u (clampTime z))) =
    r • ∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))
  have hsub :
      (∫ z in 0..(s : ℝ), F (u (clampTime (r * (clampTime z : ℝ))))) =
      ∫ z in 0..(s : ℝ), F (u (clampTime (r * z))) := by
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' := uIcc_subset_flowInterval s hz
    change F (u (clampTime (r * (clampTime z : ℝ)))) = F (u (clampTime (r * z)))
    rw [show clampTime z = ⟨z, hz'⟩ from projIcc_of_mem (by norm_num) hz']
  rw [hsub]
  symm
  simpa only [mul_zero] using
    (smul_integral_comp_mul_left (fun z => F (u (clampTime z))) (a := 0) (b := s) r)

private theorem smoothFlowGlobal (F : E → E) (hF : ContDiff ℝ ∞ F) (p : E) :
    ∃ (P : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen P ∧ p ∈ P ∧ 0 < ε ∧ ContDiffOn ℝ ∞ Φ (P ×ˢ Ioo (-ε) ε) ∧
      ∀ q ∈ P, Φ (q, 0) = q ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun t' => Φ (q, t')) (F (Φ (q, t))) t := by
  let B := C(FlowInterval, E)
  let J : B → B := fun u => pathIntegral (postcomp F hF.continuous u)
  have hJ : ContDiff ℝ ∞ J := (pathIntegral (E := E)).contDiff.comp (postcomp_contDiff hF)
  let f : (E × ℝ) × B → (E × ℝ) × B := fun z =>
    (z.1, z.2 - constPath z.1.1 - z.1.2 • J z.2)
  let b : (E × ℝ) × B := ((p, 0), constPath p)
  let D : E × ℝ →L[ℝ] B := -(constPath.comp (fst ℝ E ℝ) +
    (snd ℝ E ℝ).smulRight (J (constPath p)))
  let L : ((E × ℝ) × B) ≃L[ℝ] ((E × ℝ) × B) :=
    (ContinuousLinearEquiv.refl ℝ _).skewProd (ContinuousLinearEquiv.refl ℝ _) D
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    fun_prop
  have hL : HasFDerivAt f (L : ((E × ℝ) × B) →L[ℝ] ((E × ℝ) × B)) b := by
    have h₁ := (fst ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have h₂ := (snd ℝ (E × ℝ) B).hasFDerivAt (x := b)
    have hq := (constPath.comp ((fst ℝ E ℝ).comp (fst ℝ (E × ℝ) B))).hasFDerivAt (x := b)
    have ht := ((snd ℝ E ℝ).comp (fst ℝ (E × ℝ) B)).hasFDerivAt (x := b)
    have hJu := ((hJ.differentiable (by simp) (constPath p)).hasFDerivAt).comp b h₂
    have h := h₁.prodMk ((h₂.sub hq).sub (ht.smul hJu))
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · rfl
    · symm
      change y.2 + D y.1 =
        y.2 - constPath y.1.1 -
          ((0 : ℝ) • (fderiv ℝ J (constPath p) y.2) + y.1.2 • J (constPath p))
      simp only [D, neg_apply, add_apply, comp_apply, smulRight_apply,
        zero_smul, zero_add]
      abel
  have hfb : f b = ((p, 0), 0) := by simp [f, b]
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hL (by simp)
  have he : (e : (E × ℝ) × B → (E × ℝ) × B) = f := rfl
  have hb : b ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hL (by simp)
  obtain ⟨T, hT, hfbT, hTt, heSmooth⟩ :=
    smoothInverseOn hf.contDiffAt hL univ isOpen_univ (mem_univ _) hf.contDiffOn e he hb
  let S := (fun z : E × ℝ => (z, (0 : B))) ⁻¹' T
  let Y : E × ℝ → B := fun z => (e.symm (z, 0)).2
  have hS : IsOpen S := hT.preimage (continuous_id.prodMk continuous_const)
  have hbase : (p, (0 : ℝ)) ∈ S := by simpa only [S, mem_preimage, ← hfb] using hfbT
  have hY : ContDiffOn ℝ ∞ Y S := (contDiff_snd.contDiffOn.comp
    (heSmooth.comp (by fun_prop) fun _ hz => hz) (mapsTo_univ _ _))
  have hYbase : Y (p, 0) = constPath p := by
    change (e.symm ((p, 0), 0)).2 = _
    rw [← hfb, ← he, e.left_inv hb]
  have hgraph : ∀ z ∈ S, (z, Y z) ∈ e.source ∧ f (z, Y z) = (z, (0 : B)) := by
    intro z hz
    have hzT := hTt hz
    have h := e.right_inv hzT
    have hfst : (e.symm (z, 0)).1 = z := congrArg Prod.fst h
    have heq : (z, Y z) = e.symm (z, 0) := Prod.ext hfst.symm rfl
    rw [heq]
    exact ⟨e.map_target hzT, h⟩
  have heqn : ∀ z ∈ S, Y z = constPath z.1 + z.2 • J (Y z) := by
    intro z hz
    have hz' : Y z - constPath z.1 - z.2 • J (Y z) = 0 := congrArg Prod.snd (hgraph z hz).2
    exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub, hz'])
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hb)
  have hclose : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), z ∈ S ∧ dist (Y z) (constPath p) < δ := by
    have hcy := hY.continuousOn.continuousAt (hS.mem_nhds hbase)
    have ht := hcy (Metric.ball_mem_nhds (Y (p, 0)) hδ)
    rw [hYbase] at ht
    filter_upwards [hS.mem_nhds hbase, ht] with z hz1 hz2 using ⟨hz1, hz2⟩
  obtain ⟨ρ, hρ, hρb⟩ := Metric.mem_nhds_iff.mp hclose
  let R := min ρ δ
  let ε := R / 2
  let P := Metric.ball p R
  have hR : 0 < R := lt_min hρ hδ
  have hε : 0 < ε := half_pos hR
  have hεR : ε < R := half_lt_self hR
  have hparams : ∀ q ∈ P, ∀ t ∈ Metric.ball (0 : ℝ) R,
      (q, t) ∈ S ∧ ‖Y (q, t) - constPath p‖ < δ := by
    intro q hq t ht
    have hball : (q, t) ∈ Metric.ball (p, (0 : ℝ)) R := by
      rw [← ball_prod_same]
      exact ⟨hq, ht⟩
    have hh := hρb (Metric.ball_subset_ball (min_le_left ρ δ) hball)
    exact ⟨hh.1, (dist_eq_norm (Y (q, t)) (constPath p)) ▸ hh.2⟩
  have hts : ∀ t ∈ Ioo (-ε) ε, t ∈ Metric.ball (0 : ℝ) R := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans hεR
  have hεball : ε ∈ Metric.ball (0 : ℝ) R := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hεR
  let Φ : E × ℝ → E := fun z => Y z flowOne
  refine ⟨P, ε, Φ, Metric.isOpen_ball, Metric.mem_ball_self hR, hε, ?_, ?_⟩
  · exact ((ContinuousMap.evalCLM ℝ flowOne (M := E)).contDiff.comp_contDiffOn hY).mono
      (fun z hz => (hparams z.1 hz.1 z.2 (hts z.2 hz.2)).1)
  intro q hq
  have hq0 := heqn (q, 0) (hparams q hq 0 (Metric.mem_ball_self hR)).1
  have hzero : Φ (q, 0) = q := by
    change Y (q, 0) flowOne = q
    have hh : Y (q, 0) = constPath q := hq0.trans (by rw [zero_smul, add_zero])
    exact congrArg (fun v : B => v flowOne) hh
  refine ⟨hzero, fun t ht => ?_⟩
  let u := Y (q, ε)
  have hu := heqn (q, ε) (hparams q hq ε hεball).1
  have heval : ∀ t' ∈ Ioo (-ε) ε, Φ (q, t') = u (clampTime (t' / ε)) := by
    intro t' ht'
    let r := t' / ε
    have hr : |r| ≤ 1 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hrε : ε * r = t' := by
      dsimp [r]
      field_simp
    have hres := rescaledPath_eq hF.continuous u hr hu
    rw [hrε] at hres
    have hz : (q, t') ∈ S := (hparams q hq t' (hts t' ht')).1
    have hsrc : ((q, t'), rescaledPath u r) ∈ e.source := by
      apply hδb
      change ((q, t'), rescaledPath u r) ∈ Metric.ball ((p, (0 : ℝ)), constPath p) δ
      rw [← ball_prod_same]
      refine ⟨?_, ?_⟩
      · apply Metric.ball_subset_ball (min_le_right ρ δ)
        rw [← ball_prod_same]
        exact ⟨hq, hts t' ht'⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        exact (norm_rescaledPath_sub_const_le u r p).trans_lt (hparams q hq ε hεball).2
    have hy : f ((q, t'), rescaledPath u r) = ((q, t'), 0) := by
      change ((q, t'), rescaledPath u r - constPath q - t' • J (rescaledPath u r)) = _
      rw [← sub_add_eq_sub_sub, sub_eq_zero.mpr hres]
    have hsame := e.injOn (hgraph (q, t') hz).1 hsrc
      ((hgraph (q, t') hz).2.trans hy.symm)
    change Y (q, t') flowOne = _
    have hss : Y (q, t') = rescaledPath u r := congrArg Prod.snd hsame
    rw [hss]
    change u (clampTime (r * 1)) = u (clampTime r)
    rw [mul_one]
  have hre : ∀ t' ∈ Ioo (-ε) ε,
      Φ (q, t') = q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)) := by
    intro t' ht'
    rw [heval t' ht']
    have hr : t' / ε ∈ FlowInterval := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
      exact (abs_lt.mpr ht').le
    have hv := congrArg (fun U : B => U (clampTime (t' / ε))) hu
    change u (clampTime (t' / ε)) =
      q + ε • ∫ z in 0..(clampTime (t' / ε) : ℝ), F (u (clampTime z)) at hv
    have hcoe : ((clampTime (t' / ε) : FlowInterval) : ℝ) = t' / ε :=
      congrArg Subtype.val (projIcc_of_mem (by norm_num) hr)
    simpa only [hcoe] using hv
  have hc : Continuous (fun z => F (u (clampTime z))) :=
    hF.continuous.comp (u.continuous.comp clampTime_continuous)
  have hder := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (t / ε))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have htdiv : HasDerivAt (fun z : ℝ => z / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
  have hd : HasDerivAt (fun t' => q + ε • ∫ z in 0..(t' / ε), F (u (clampTime z)))
      (ε • ((1 / ε) • F (u (clampTime (t / ε))))) t := by
    exact ((hder.scomp t htdiv).const_smul ε).const_add q
  rw [← heval t ht] at hd
  have hcoef : ε • ((1 / ε) • F (Φ (q, t))) = F (Φ (q, t)) := by
    rw [smul_smul, mul_one_div_cancel hε.ne', one_smul]
  rw [hcoef] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Ioo (-ε) ε, isOpen_Ioo.mem_nhds ht, fun z hz => hre z hz⟩)

theorem smoothFlow {W : Set E} (hW : IsOpen W) {F : E → E}
    (hF : ContDiffOn ℝ ∞ F W) {p : E} (hp : p ∈ W) :
    ∃ (P : Set E) (ε : ℝ) (Φ : E × ℝ → E),
      IsOpen P ∧ p ∈ P ∧ P ⊆ W ∧ 0 < ε ∧
      ContDiffOn ℝ ∞ Φ (P ×ˢ Ioo (-ε) ε) ∧
      ∀ q ∈ P, Φ (q, 0) = q ∧ ∀ t ∈ Ioo (-ε) ε,
        Φ (q, t) ∈ W ∧ HasDerivAt (fun t' => Φ (q, t')) (F (Φ (q, t))) t := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let φ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let G : E → E := fun x => φ x • F x
  have hg : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · exact φ.contDiffAt.smul (hF.contDiffAt (hW.mem_nhds hx))
    · have ht : x ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro h
        apply hx
        apply hrW
        have hh := Metric.mem_closedBall.mp h
        exact lt_of_le_of_lt hh (by change r / 2 < r; linarith)
      exact contDiffAt_const.congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp ht).mono fun y hy => by
          change G y = (0 : E)
          change φ y = 0 at hy
          simp [G, hy])
  obtain ⟨P₀, ε₀, Φ, hP, hpP, hε, hΦ, hflow⟩ := smoothFlowGlobal G hg p
  have hI : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_neg_of_pos hε, hε⟩
  let O := P₀ ×ˢ Ioo (-ε₀) ε₀
  have hO : IsOpen O := hP.prod isOpen_Ioo
  have hpO : (p, (0 : ℝ)) ∈ O := ⟨hpP, hI⟩
  have hcont := hΦ.continuousOn.continuousAt (hO.mem_nhds hpO)
  have hφ : ∀ᶠ q in 𝓝 p, q ∈ W ∧ G q = F q := by
    filter_upwards [hW.mem_nhds hp, φ.eventuallyEq_one] with q hq h
    exact ⟨hq, by change φ q = 1 at h; simp [G, h]⟩
  have hgood : ∀ᶠ z : E × ℝ in 𝓝 (p, (0 : ℝ)),
      z ∈ O ∧ z.1 ∈ W ∧ Φ z ∈ W ∧ G (Φ z) = F (Φ z) := by
    have hφ' : ∀ᶠ y in 𝓝 (Φ (p, 0)), y ∈ W ∧ G y = F y := by
      simpa only [(hflow p hpP).1] using hφ
    filter_upwards [hO.mem_nhds hpO, continuous_fst.continuousAt (hW.mem_nhds hp),
      hcont hφ'] with z hz hzw hy using ⟨hz, hzw, hy⟩
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hgood
  let P := Metric.ball p δ
  have hz : ∀ q ∈ P, ∀ t ∈ Ioo (-δ) δ,
      (q, t) ∈ O ∧ q ∈ W ∧ Φ (q, t) ∈ W ∧ G (Φ (q, t)) = F (Φ (q, t)) := by
    intro q hq t ht
    apply hδb
    rw [← ball_prod_same]
    exact ⟨hq, by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  refine ⟨P, δ, Φ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
    fun q hq => (hz q hq 0 h0).2.1, hδ,
    hΦ.mono (fun z hz' => (hz z.1 hz'.1 z.2 hz'.2).1), ?_⟩
  intro q hq
  refine ⟨(hflow q (hz q hq 0 h0).1.1).1, fun t ht => ?_⟩
  obtain ⟨⟨hqP, htI⟩, -, hΦW, hGF⟩ := hz q hq t ht
  exact ⟨hΦW, hGF ▸ (hflow q hqP).2 t htI⟩

end OMA.P_mo_373510_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H1_R1.H2 := by
  intro f U x₀ hU hx₀ hf
  obtain ⟨W, ε, Φ', hW, hx₀W, hWU, hε, hΦ', hflow⟩ :=
    OMA.P_mo_373510_R1_H2_R1_H1_R1_H2.smoothFlow hU hf hx₀
  refine ⟨W, ε, fun t x => Φ' (x, t), hW, hx₀W, hWU, hε, ?_, ?_, ?_⟩
  · exact hΦ'.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun z hz => ⟨hz.2, hz.1⟩)
  · exact fun x hx => (hflow x hx).1
  · exact fun x hx t ht => (hflow x hx).2 t ht
