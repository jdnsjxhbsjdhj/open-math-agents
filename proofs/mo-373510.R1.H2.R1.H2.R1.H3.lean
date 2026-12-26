import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_mo_373510_R1_H2_R1_H2_R1.H3:
Every compact connected complex 1-manifold with a nowhere-vanishing global holomorphic 1-form
is homeomorphic to Circle x Circle.

Proof strategy:
1. Locally integrate the nowhere-vanishing holomorphic 1-form on disks in each chart using
   DifferentiableOn.isExactOn_ball and the holomorphic inverse function theorem to obtain local
   translation charts into C whose transition maps have derivative 1, hence are locally
   translations.
2. By compactness of F, obtain a uniform ball radius delta > 0 such that every point p has a
   translation chart centered at p with target Metric.ball 0 delta.
3. Iterate small translation steps to construct a global continuous transitive additive action
   act : C -> F -> F that agrees locally with the inverse translation charts.
4. The orbit map z |-> act z x0 descends to a homeomorphism (C / Lambda) -> F where Lambda is a
   discrete cocompact additive subgroup of C.
5. By Mathlib ZLattice theory, Lambda has a Z-basis of size 2 which is an R-basis of C,
   yielding (C / Lambda) homeomorphic to AddCircle 1 x AddCircle 1 homeomorphic to Circle x Circle.
-/

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H3

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology Classical
noncomputable section

private abbrev C1 := ComplexCoordinates 1
private def u1 : C1 := fun _ => 1

private def toC1 : ℂ ≃L[ℂ] C1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

private def ofC1 : C1 ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ

private structure TransChart (F : ClosedComplexManifold.{0} 1)
    (α : ComplexChart F → C1 → C1 →L[ℂ] ℂ) where
  base : ComplexChart F
  prim : OpenPartialHomeomorph ℂ ℂ
  rad : ℝ
  rad_pos : 0 < rad
  target_eq : prim.target = Metric.ball (0 : ℂ) rad
  source_sub : ∀ z ∈ prim.source, toC1 z ∈ base.val.target
  hasDeriv : ∀ z ∈ prim.source, HasDerivAt prim (α base (toC1 z) u1) z

private def TransChart.chart {F : ClosedComplexManifold.{0} 1}
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ} (a : TransChart F α) :
    OpenPartialHomeomorph F.carrier ℂ :=
  a.base.val.trans (ofC1.toHomeomorph.toOpenPartialHomeomorph.trans a.prim)

private lemma TransChart.chart_target {F : ClosedComplexManifold.{0} 1}
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ} (a : TransChart F α) :
    a.chart.target = Metric.ball (0 : ℂ) a.rad := by
  ext w
  simp only [TransChart.chart, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff,
    Set.mem_preimage]
  constructor
  · intro h
    rw [← a.target_eq]
    exact h.1.1
  · intro hw
    have hwt : w ∈ a.prim.target := by rwa [a.target_eq]
    have hps : a.prim.symm w ∈ a.prim.source := a.prim.map_target hwt
    refine ⟨⟨hwt, trivial⟩, ?_⟩
    simpa [ofC1, toC1] using a.source_sub (a.prim.symm w) hps

private def TransChart.shift {F : ClosedComplexManifold.{0} 1}
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ}
    (a : TransChart F α) {c : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ w ∈ Metric.ball (0 : ℂ) δ, w + c ∈ Metric.ball (0 : ℂ) a.rad) :
    TransChart F α := by
  let shiftHomeo : ℂ ≃ₜ ℂ := Homeomorph.addRight (-c)
  let prim1 : OpenPartialHomeomorph ℂ ℂ := a.prim.trans shiftHomeo.toOpenPartialHomeomorph
  have hprim1_tgt : prim1.target = {w : ℂ | w + c ∈ Metric.ball (0 : ℂ) a.rad} := by
    ext w
    have hs : shiftHomeo.symm w = w + c := by
      change w + -(-c) = w + c
      rw [neg_neg]
    simp [prim1, a.target_eq, hs]
  let B : Set ℂ := Metric.ball (0 : ℂ) δ
  let prim2 : OpenPartialHomeomorph ℂ ℂ := prim1.restr (prim1.source ∩ prim1 ⁻¹' B)
  have hsrc_open : IsOpen (prim1.source ∩ prim1 ⁻¹' B) :=
    prim1.continuousOn.isOpen_inter_preimage prim1.open_source Metric.isOpen_ball
  have hprim2_src : prim2.source = prim1.source ∩ prim1 ⁻¹' B := by
    rw [OpenPartialHomeomorph.restr_source, hsrc_open.interior_eq, ← Set.inter_assoc, Set.inter_self]
  have hprim2_tgt : prim2.target = B := by
    ext w
    simp only [prim2, OpenPartialHomeomorph.restr_target, hsrc_open.interior_eq,
      Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro h
      have := h.2.2
      rwa [prim1.right_inv h.1] at this
    · intro hw
      have hwt : w ∈ prim1.target := by
        rw [hprim1_tgt]
        exact hball w hw
      refine ⟨hwt, prim1.map_target hwt, ?_⟩
      rwa [prim1.right_inv hwt]
  refine {
    base := a.base
    prim := prim2
    rad := δ
    rad_pos := hδ
    target_eq := hprim2_tgt
    source_sub := fun z hz => by
      rw [hprim2_src] at hz
      exact a.source_sub z hz.1.1
    hasDeriv := fun z hz => by
      rw [hprim2_src] at hz
      exact (a.hasDeriv z hz.1.1).add_const (-c)
  }

private lemma exists_transChart_at
    {F : ClosedComplexManifold.{0} 1}
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ}
    (hα_an : ∀ e, AnalyticOnNhd ℂ (α e) e.val.target)
    (hα_nz : ∀ e z, z ∈ e.val.target → α e z ≠ 0)
    (x : F.carrier) :
    ∃ a : TransChart F α, x ∈ a.chart.source ∧ a.chart x = 0 := by
  let e : ComplexChart F := ⟨chartAt C1 x, chart_mem_atlas C1 x⟩
  let z₀ : ℂ := (e.val x) 0
  let g : ℂ → ℂ := fun z => α e (toC1 z) u1
  have hU₀_open : IsOpen (toC1 ⁻¹' e.val.target) := e.val.open_target.preimage toC1.continuous
  have hz₀_U₀ : z₀ ∈ toC1 ⁻¹' e.val.target := by
    have h1 : toC1 z₀ = e.val x := by ext i; fin_cases i; rfl
    simpa [Set.mem_preimage, h1] using e.val.map_source (mem_chart_source _ x)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU₀_open z₀ hz₀_U₀
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball z₀ r₀) := by
    intro z hz
    have h1 : AnalyticAt ℂ (α e) (toC1 z) := hα_an e (toC1 z) (hball₀ hz)
    have h2 : AnalyticAt ℂ (fun w => α e (toC1 w)) z := h1.comp (toC1.analyticAt z)
    exact ((ContinuousLinearMap.apply ℂ ℂ u1).analyticAt _).comp h2
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ r₀) :=
    fun z hz => (hg_an z hz).differentiableAt.differentiableWithinAt
  obtain ⟨G, hG⟩ := hg_diff.isExactOn_ball
  let H : ℂ → ℂ := fun z => G z - G z₀
  have hH_deriv : ∀ z ∈ Metric.ball z₀ r₀, HasDerivAt H (g z) z :=
    fun z hz => (hG z hz).sub_const (G z₀)
  have hH_cd : ContDiffAt ℂ ω H z₀ := by
    have hH_an : AnalyticAt ℂ H z₀ := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with z hz
      exact (hH_deriv z hz).differentiableAt
    exact hH_an.contDiffAt
  have hgz₀_ne : g z₀ ≠ 0 := by
    intro hzero
    apply hα_nz e (toC1 z₀) hz₀_U₀
    ext v
    have hv : v = v 0 • u1 := by ext i; fin_cases i; simp [u1]
    rw [hv, map_smul, smul_eq_mul]
    simp [g, hzero]
  let A : ℂ ≃L[ℂ] ℂ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => g z₀ * v
      invFun := fun v => (g z₀)⁻¹ * v
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun c v => by simp [smul_eq_mul]; ring
      left_inv := fun v => by simp [hgz₀_ne]
      right_inv := fun v => by simp [hgz₀_ne] }
  have hH_fderiv : HasFDerivAt H (A : ℂ →L[ℂ] ℂ) z₀ := by
    have h1 := (hH_deriv z₀ (Metric.mem_ball_self hr₀)).hasFDerivAt
    have heq : (A : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g z₀) := by
      ext
      simp [A]
    rw [heq]
    exact h1
  let ψ₀ := hH_cd.toOpenPartialHomeomorph H hH_fderiv (by simp)
  have hz₀_src : z₀ ∈ ψ₀.source := hH_cd.mem_toOpenPartialHomeomorph_source hH_fderiv (by simp)
  have h0_tgt : (0 : ℂ) ∈ ψ₀.target := by
    have := hH_cd.image_mem_toOpenPartialHomeomorph_target hH_fderiv (by simp)
    simpa [H] using this
  have hV_open : IsOpen (ψ₀.target ∩ ψ₀.symm ⁻¹' Metric.ball z₀ r₀) :=
    ψ₀.continuousOn_symm.isOpen_inter_preimage ψ₀.open_target Metric.isOpen_ball
  have h0_V : (0 : ℂ) ∈ ψ₀.target ∩ ψ₀.symm ⁻¹' Metric.ball z₀ r₀ := by
    refine ⟨h0_tgt, ?_⟩
    have hinv : ψ₀.symm 0 = z₀ := by
      have h1 : ψ₀ z₀ = 0 := by simp [ψ₀, H]
      rw [← h1]
      exact ψ₀.left_inv hz₀_src
    simpa [Set.mem_preimage, hinv] using Metric.mem_ball_self (x := z₀) hr₀
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hV_open (0 : ℂ) h0_V
  let B : Set ℂ := Metric.ball (0 : ℂ) r
  let prim := ψ₀.restr (ψ₀.source ∩ ψ₀ ⁻¹' B)
  have hsrc_open : IsOpen (ψ₀.source ∩ ψ₀ ⁻¹' B) :=
    ψ₀.continuousOn.isOpen_inter_preimage ψ₀.open_source Metric.isOpen_ball
  have hprim_src : prim.source = ψ₀.source ∩ ψ₀ ⁻¹' B := by
    rw [OpenPartialHomeomorph.restr_source, hsrc_open.interior_eq, ← Set.inter_assoc, Set.inter_self]
  have hprim_tgt : prim.target = B := by
    ext w
    simp only [prim, OpenPartialHomeomorph.restr_target, hsrc_open.interior_eq,
      Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro h
      have := h.2.2
      rwa [ψ₀.right_inv h.1] at this
    · intro hw
      have hwt : w ∈ ψ₀.target := (hballV hw).1
      refine ⟨hwt, ψ₀.map_target hwt, ?_⟩
      rwa [ψ₀.right_inv hwt]
  have hprim_sub : prim.source ⊆ Metric.ball z₀ r₀ := by
    intro z hz
    rw [hprim_src] at hz
    have h1 : ψ₀.symm (ψ₀ z) ∈ Metric.ball z₀ r₀ := (hballV hz.2).2
    rwa [ψ₀.left_inv hz.1] at h1
  let a : TransChart F α :=
    { base := e
      prim := prim
      rad := r
      rad_pos := hr
      target_eq := hprim_tgt
      source_sub := fun z hz => hball₀ (hprim_sub hz)
      hasDeriv := fun z hz => hH_deriv z (hprim_sub hz) }
  refine ⟨a, ?_, ?_⟩
  · refine ⟨mem_chart_source _ x, trivial, ?_⟩
    rw [hprim_src]
    refine ⟨hz₀_src, ?_⟩
    change H z₀ ∈ B
    simp [H, B, Metric.mem_ball_self hr]
  · change H z₀ = 0
    simp [H]

private lemma transChart_transition_hasDerivAt
    {F : ClosedComplexManifold.{0} 1}
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ}
    (hα_nz : ∀ e z, z ∈ e.val.target → α e z ≠ 0)
    (hα_compat : ∀ (e e' : ComplexChart F) (z : C1),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      let transition := fun w : C1 => e'.val (e.val.symm w)
      (α e' (transition z)).comp (fderiv ℂ transition z) = α e z)
    (a b : TransChart F α) {w : ℂ}
    (hwa : w ∈ a.chart.target) (hwb : a.chart.symm w ∈ b.chart.source) :
    HasDerivAt (fun z => b.chart (a.chart.symm z)) 1 w := by
  have hwt : w ∈ a.prim.target := hwa.1.1
  let z₁ : ℂ := a.prim.symm w
  have hz₁_src : z₁ ∈ a.prim.source := a.prim.map_target hwt
  have hza : toC1 z₁ ∈ a.base.val.target := a.source_sub z₁ hz₁_src
  have hzb : a.base.val.symm (toC1 z₁) ∈ b.base.val.source := hwb.1
  have hg1_ne : α a.base (toC1 z₁) u1 ≠ 0 := by
    intro h0
    apply hα_nz a.base (toC1 z₁) hza
    ext v
    have hv : v = v 0 • u1 := by ext i; fin_cases i; simp [u1]
    rw [hv, map_smul, smul_eq_mul, h0, mul_zero]; rfl
  have hd_inv : HasDerivAt a.prim.symm (α a.base (toC1 z₁) u1)⁻¹ w :=
    a.prim.hasDerivAt_symm hwt hg1_ne (a.hasDeriv z₁ hz₁_src)
  let trans : C1 → C1 := fun v => b.base.val (a.base.val.symm v)
  have hcomp_man :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, C1)) a.base.2 b.base.2).1
  have hcd_trans : ContDiffOn ℂ ω (a.base.val.symm ≫ₕ b.base.val)
      (a.base.val.symm ≫ₕ b.base.val).source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp_man
  have htrans_diff : DifferentiableAt ℂ trans (toC1 z₁) :=
    (hcd_trans.contDiffAt ((a.base.val.symm ≫ₕ b.base.val).open_source.mem_nhds
      ⟨hza, hzb⟩)).differentiableAt (by simp)
  let trans1D : ℂ → ℂ := fun z => ofC1 (trans (toC1 z))
  have hd_trans1D : HasDerivAt trans1D (ofC1 (fderiv ℂ trans (toC1 z₁) u1)) z₁ := by
    have h1 := ofC1.hasFDerivAt.comp z₁ (htrans_diff.hasFDerivAt.comp z₁ toC1.hasFDerivAt)
    have h2 := h1.hasDerivAt
    have heq : ofC1 (fderiv ℂ trans (toC1 z₁) u1) =
        ((ofC1 : C1 →L[ℂ] ℂ).comp ((fderiv ℂ trans (toC1 z₁)).comp (toC1 : ℂ →L[ℂ] C1))) 1 := by
      have h1u : toC1 (1 : ℂ) = u1 := by ext i; fin_cases i; rfl
      simp [h1u]
    rw [heq]
    exact h2
  have hTb_src : trans1D z₁ ∈ b.prim.source := hwb.2.2
  have hd_b : HasDerivAt b.prim (α b.base (toC1 (trans1D z₁)) u1) (trans1D z₁) :=
    b.hasDeriv _ hTb_src
  have hchain := (hd_b.comp z₁ hd_trans1D).comp w hd_inv
  have hcompat := hα_compat a.base b.base (toC1 z₁) hza hzb
  have heval := congr_arg (fun L : C1 →L[ℂ] ℂ => L u1) hcompat
  have hT_eq : toC1 (trans1D z₁) = trans (toC1 z₁) := by ext i; fin_cases i; rfl
  have hderiv_val : fderiv ℂ trans (toC1 z₁) u1 = (ofC1 (fderiv ℂ trans (toC1 z₁) u1)) • u1 := by
    ext i; fin_cases i; simp [ofC1, u1]
  have hprod : α b.base (toC1 (trans1D z₁)) u1 * ofC1 (fderiv ℂ trans (toC1 z₁) u1) =
      α a.base (toC1 z₁) u1 := by
    rw [hT_eq, ← heval]
    simp only [ContinuousLinearMap.comp_apply]
    conv_rhs => rw [hderiv_val, map_smul, smul_eq_mul]
    ring
  have hmul : α b.base (toC1 (trans1D z₁)) u1 * ofC1 (fderiv ℂ trans (toC1 z₁) u1) *
      (α a.base (toC1 z₁) u1)⁻¹ = 1 := by
    rw [hprod, mul_inv_cancel₀ hg1_ne]
  rw [← hmul]
  exact hchain

private lemma transChart_local_translation
    {F : ClosedComplexManifold.{0} 1}
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ}
    (hα_nz : ∀ e z, z ∈ e.val.target → α e z ≠ 0)
    (hα_compat : ∀ (e e' : ComplexChart F) (z : C1),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      let transition := fun w : C1 => e'.val (e.val.symm w)
      (α e' (transition z)).comp (fderiv ℂ transition z) = α e z)
    (a b : TransChart F α) {p : F.carrier}
    (hpa : p ∈ a.chart.source) (hpb : p ∈ b.chart.source) :
    ∃ U : Set F.carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ a.chart.source ∩ b.chart.source ∧
      ∀ q ∈ U, b.chart q - b.chart p = a.chart q - a.chart p := by
  let W : Set ℂ := a.chart.target ∩ a.chart.symm ⁻¹' b.chart.source
  have hW_open : IsOpen W :=
    a.chart.continuousOn_symm.isOpen_inter_preimage a.chart.open_target b.chart.open_source
  have hap_W : a.chart p ∈ W := by
    refine ⟨a.chart.map_source hpa, ?_⟩
    simpa [Set.mem_preimage, a.chart.left_inv hpa] using hpb
  obtain ⟨ρ, hρ, hballW⟩ := Metric.isOpen_iff.mp hW_open (a.chart p) hap_W
  let τ : ℂ → ℂ := fun z => b.chart (a.chart.symm z) - z
  have hτ_deriv : ∀ z ∈ Metric.ball (a.chart p) ρ, HasDerivAt τ 0 z := by
    intro z hz
    have h1 := transChart_transition_hasDerivAt hα_nz hα_compat a b (hballW hz).1 (hballW hz).2
    have h2 := h1.sub (hasDerivAt_id z)
    rw [sub_self] at h2
    exact h2
  have hτ_const : ∀ z ∈ Metric.ball (a.chart p) ρ, τ z = τ (a.chart p) := by
    intro z hz
    refine (convex_ball (a.chart p) ρ).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hτ_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_) hz (Metric.mem_ball_self hρ)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, (hτ_deriv y hy).hasFDerivAt.fderiv]
    ext
    simp
  let U : Set F.carrier := a.chart.source ∩ a.chart ⁻¹' Metric.ball (a.chart p) ρ
  refine ⟨U, a.chart.continuousOn.isOpen_inter_preimage a.chart.open_source Metric.isOpen_ball,
    ⟨hpa, Metric.mem_ball_self hρ⟩, ?_, ?_⟩
  · rintro q ⟨hqa, hqb⟩
    refine ⟨hqa, ?_⟩
    have h1 := (hballW hqb).2
    simpa [Set.mem_preimage, a.chart.left_inv hqa] using h1
  · rintro q ⟨hqa, hqb⟩
    have h1 := hτ_const (a.chart q) hqb
    simp only [τ, a.chart.left_inv hqa, a.chart.left_inv hpa] at h1
    linear_combination h1

private lemma uniform_transChart_family
    {F : ClosedComplexManifold.{0} 1} [ConnectedSpace F.carrier]
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ}
    (hα_an : ∀ e, AnalyticOnNhd ℂ (α e) e.val.target)
    (hα_nz : ∀ e z, z ∈ e.val.target → α e z ≠ 0) :
    ∃ (δ : ℝ) (ψ : F.carrier → TransChart F α),
      0 < δ ∧ ∀ p : F.carrier, (ψ p).rad = δ ∧ p ∈ (ψ p).chart.source ∧ (ψ p).chart p = 0 := by
  choose a ha_src ha_zero using fun x : F.carrier => exists_transChart_at hα_an hα_nz x
  let U : F.carrier → Set F.carrier := fun x =>
    (a x).chart.source ∩ (a x).chart ⁻¹' Metric.ball (0 : ℂ) ((a x).rad / 2)
  have hU_open : ∀ x, IsOpen (U x) := fun x =>
    (a x).chart.continuousOn.isOpen_inter_preimage (a x).chart.open_source Metric.isOpen_ball
  have hU_cov : (Set.univ : Set F.carrier) ⊆ ⋃ x, U x := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ha_src x, ?_⟩
    simp [ha_zero x, Metric.mem_ball_self (half_pos (a x).rad_pos)]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty F.carrier)
    have hx₀ : x₀ ∈ ⋃ x ∈ s, U x := hs trivial
    rcases Set.mem_iUnion₂.mp hx₀ with ⟨x, hxs, _⟩
    exact ⟨x, hxs⟩
  let δ : ℝ := (s.image (fun x => (a x).rad / 2)).min' (hs_ne.image _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
    exact half_pos (a x).rad_pos
  have hδ_le : ∀ x ∈ s, δ ≤ (a x).rad / 2 := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  have hex : ∀ p : F.carrier, ∃ x ∈ s, p ∈ U x := fun p => by
    have := hs (Set.mem_univ p)
    simpa [Set.mem_iUnion] using this
  choose pick hpick_s hpick_U using hex
  let ψ : F.carrier → TransChart F α := fun p =>
    (a (pick p)).shift (c := (a (pick p)).chart p) hδ_pos fun w hw => by
      have hp_ball : ‖(a (pick p)).chart p‖ < (a (pick p)).rad / 2 := by
        simpa [Metric.mem_ball, dist_zero_right] using (hpick_U p).2
      have hw_ball : ‖w‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hle : δ ≤ (a (pick p)).rad / 2 := hδ_le (pick p) (hpick_s p)
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖w + (a (pick p)).chart p‖ ≤ ‖w‖ + ‖(a (pick p)).chart p‖ := norm_add_le _ _
        _ < δ + (a (pick p)).rad / 2 := add_lt_add hw_ball hp_ball
        _ ≤ (a (pick p)).rad / 2 + (a (pick p)).rad / 2 := by linarith
        _ = (a (pick p)).rad := add_halves _
  refine ⟨δ, ψ, hδ_pos, fun p => ⟨rfl, ?_⟩⟩
  have h0_tgt : (0 : ℂ) ∈ (ψ p).chart.target := by
    rw [(ψ p).chart_target]
    exact Metric.mem_ball_self hδ_pos
  have hsymm0 : (ψ p).chart.symm 0 = p := by
    change (a (pick p)).chart.symm (0 + -(-(a (pick p)).chart p)) = p
    rw [neg_neg, zero_add]
    exact (a (pick p)).chart.left_inv (hpick_U p).1
  have hp_src : p ∈ (ψ p).chart.source := by
    have h := (ψ p).chart.map_target h0_tgt
    rwa [hsymm0] at h
  have hp_val : (ψ p).chart p = 0 := by
    have h := (ψ p).chart.right_inv h0_tgt
    rwa [hsymm0] at h
  exact ⟨hp_src, hp_val⟩

private lemma step_eq_of_chart
    {F : ClosedComplexManifold.{0} 1}
    {α : ComplexChart F → C1 → C1 →L[ℂ] ℂ}
    (hα_nz : ∀ e z, z ∈ e.val.target → α e z ≠ 0)
    (hα_compat : ∀ (e e' : ComplexChart F) (z : C1),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      let transition := fun w : C1 => e'.val (e.val.symm w)
      (α e' (transition z)).comp (fderiv ℂ transition z) = α e z)
    {δ : ℝ} {ψ : F.carrier → TransChart F α}
    (hψ : ∀ p : F.carrier, (ψ p).rad = δ ∧ p ∈ (ψ p).chart.source ∧ (ψ p).chart p = 0)
    (a : TransChart F α) {p : F.carrier} (hpa : p ∈ a.chart.source) {v : ℂ}
    (hv : ‖v‖ < δ)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.chart p + (t : ℂ) * v ∈ Metric.ball (0 : ℂ) a.rad) :
    (ψ p).chart.symm v = a.chart.symm (a.chart p + v) := by
  let γ₁ : ℝ → F.carrier := fun t => (ψ p).chart.symm ((t : ℂ) * v)
  let γ₂ : ℝ → F.carrier := fun t => a.chart.symm (a.chart p + (t : ℂ) * v)
  have hγ₁_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * v ∈ (ψ p).chart.target := by
    intro t ht
    rw [(ψ p).chart_target, (hψ p).1, Metric.mem_ball, dist_zero_right, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
      _ = ‖v‖ := one_mul _
      _ < δ := hv
  have hγ₂_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.chart p + (t : ℂ) * v ∈ a.chart.target := by
    intro t ht
    rw [a.chart_target]
    exact hseg t ht
  have hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 1) :=
    (ψ p).chart.continuousOn_symm.comp (by fun_prop) hγ₁_mem
  have hγ₂_cont : ContinuousOn γ₂ (Set.Icc 0 1) :=
    a.chart.continuousOn_symm.comp (by fun_prop) hγ₂_mem
  let I : Type := Set.Icc (0 : ℝ) 1
  let g₁ : I → F.carrier := fun t => γ₁ t.1
  let g₂ : I → F.carrier := fun t => γ₂ t.1
  have hg₁_cont : Continuous g₁ := continuousOn_iff_continuous_domRestrict.mp hγ₁_cont
  have hg₂_cont : Continuous g₂ := continuousOn_iff_continuous_domRestrict.mp hγ₂_cont
  let S : Set I := {t | g₁ t = g₂ t}
  have hS_closed : IsClosed S := isClosed_eq hg₁_cont hg₂_cont
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    let q : F.carrier := g₁ t₀
    have hq1 : q ∈ (ψ p).chart.source := (ψ p).chart.map_target (hγ₁_mem t₀.1 t₀.2)
    have hq2 : q ∈ a.chart.source := by
      have : g₂ t₀ ∈ a.chart.source := a.chart.map_target (hγ₂_mem t₀.1 t₀.2)
      rwa [← ht₀] at this
    obtain ⟨U, hU_open, hqU, hU_sub, hU_eq⟩ :=
      transChart_local_translation hα_nz hα_compat (ψ p) a hq1 hq2
    have hpre : g₂ ⁻¹' U ∈ 𝓝 t₀ :=
      (hU_open.preimage hg₂_cont).mem_nhds (show g₂ t₀ ∈ U by rw [show g₂ t₀ = q from ht₀.symm]; exact hqU)
    filter_upwards [hpre] with t ht
    have h1 := hU_eq (g₂ t) ht
    have hq_c1 : (ψ p).chart q = (t₀.1 : ℂ) * v := (ψ p).chart.right_inv (hγ₁_mem t₀.1 t₀.2)
    have hq_c2 : a.chart q = a.chart p + (t₀.1 : ℂ) * v := by
      rw [show q = g₂ t₀ from ht₀]
      exact a.chart.right_inv (hγ₂_mem t₀.1 t₀.2)
    have ht_c2 : a.chart (g₂ t) = a.chart p + (t.1 : ℂ) * v :=
      a.chart.right_inv (hγ₂_mem t.1 t.2)
    have ht_c1 : (ψ p).chart (g₂ t) = (t.1 : ℂ) * v := by
      rw [hq_c1, hq_c2, ht_c2] at h1
      linear_combination -h1
    have h2 : g₂ t ∈ (ψ p).chart.source := (hU_sub ht).1
    have h3 := congr_arg (ψ p).chart.symm ht_c1
    rw [(ψ p).chart.left_inv h2] at h3
    exact h3.symm
  have h0_mem : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) ∈ S := by
    change (ψ p).chart.symm (((0 : ℝ) : ℂ) * v) = a.chart.symm (a.chart p + ((0 : ℝ) : ℂ) * v)
    rw [Complex.ofReal_zero, zero_mul, add_zero, a.chart.left_inv hpa,
        ← (hψ p).2.2, (ψ p).chart.left_inv (hψ p).2.1]
  have hI_conn : ConnectedSpace I :=
    Subtype.connectedSpace (isConnected_Icc (zero_le_one (α := ℝ)))
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, h0_mem⟩
  have h1_mem : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : I) ∈ S := by rw [hS_univ]; trivial
  have h1_eq : (ψ p).chart.symm (((1 : ℝ) : ℂ) * v) =
      a.chart.symm (a.chart p + ((1 : ℝ) : ℂ) * v) := h1_mem
  simpa using h1_eq

private lemma quotient_homeomorph_torus
    (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [CompactSpace (ℂ ⧸ Λ)] :
    Nonempty ((ℂ ⧸ Λ) ≃ₜ (Circle × Circle)) := by
  let L : Submodule ℤ ℂ := Λ.toIntSubmodule
  have : DiscreteTopology L := inferInstanceAs (DiscreteTopology Λ)
  have hspan : Submodule.span ℝ (L : Set ℂ) = ⊤ := by
    by_contra hne
    let W : Submodule ℝ ℂ := Submodule.span ℝ (L : Set ℂ)
    have : Nontrivial (ℂ ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨x, hx⟩ := exists_ne (0 : ℂ ⧸ W)
    let bW := Module.Basis.ofVectorSpace ℝ (ℂ ⧸ W)
    have hex_i : ∃ i, bW.repr x i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      apply bW.repr.injective
      ext i
      simpa using hall i
    obtain ⟨i, hi⟩ := hex_i
    let φ : ℂ →ₗ[ℝ] ℝ := (bW.coord i).comp W.mkQ
    let φc : ℂ →L[ℝ] ℝ := φ.toContinuousLinearMap
    have hφ_ker : ∀ z ∈ Λ, φc z = 0 := fun z hz => by
      change (bW.coord i) (W.mkQ z) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span hz), map_zero]
    let ψ : (ℂ ⧸ Λ) → ℝ := QuotientAddGroup.lift Λ φc.toAddMonoidHom hφ_ker
    have hψ_cont : Continuous ψ := continuous_quot_lift _ φc.continuous
    have hψ_surj : Function.Surjective ψ := by
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective W x
      have hφv : φc v ≠ 0 := by
        change bW.repr (W.mkQ v) i ≠ 0
        rw [Submodule.mkQ_apply, hv]
        exact hi
      intro r
      refine ⟨QuotientAddGroup.mk ((r / φc v) • v), ?_⟩
      change φc ((r / φc v) • v) = r
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφv]
    have hcomp_R : IsCompact (Set.univ : Set ℝ) := by
      rw [← hψ_surj.range_eq]
      exact isCompact_range hψ_cont
    obtain ⟨C, hC⟩ := hcomp_R.isBounded.subset_closedBall (0 : ℝ)
    have h1 : |C| + 1 ∈ Metric.closedBall (0 : ℝ) C := hC trivial
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self C]
  have : IsZLattice ℝ L := ⟨hspan⟩
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hrank : Module.finrank ℤ L = 2 := by
    rw [ZLattice.rank ℝ L, Complex.finrank_real_complex]
  let b0 := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let b : Module.Basis (Fin 2) ℤ L := b0.reindex (Fintype.equivFinOfCardEq hcard)
  let bR : Module.Basis (Fin 2) ℝ ℂ := b.ofZLatticeBasis ℝ L
  let eR : ℂ ≃L[ℝ] (Fin 2 → ℝ) := bR.equivFun.toContinuousLinearEquiv
  let q : ℂ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun z => ((eR z 0 : AddCircle (1 : ℝ)), (eR z 1 : AddCircle (1 : ℝ)))
  have hq_hom : ∀ z w, q (z + w) = q z + q w := fun z w => by
    ext <;> simp [q, map_add, QuotientAddGroup.mk_add]
  let qHom : ℂ →+ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    { toFun := q
      map_zero' := by simp [q]
      map_add' := hq_hom }
  have hq_cont : Continuous qHom := by
    change Continuous fun z => (((eR z 0 : ℝ) : AddCircle (1 : ℝ)), ((eR z 1 : ℝ) : AddCircle (1 : ℝ)))
    exact (QuotientAddGroup.continuous_mk.comp ((continuous_apply 0).comp eR.continuous)).prodMk
      (QuotientAddGroup.continuous_mk.comp ((continuous_apply 1).comp eR.continuous))
  have hq_surj : Function.Surjective qHom := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨eR.symm ![x, y], ?_⟩
    simp [qHom, q]
  have hq_ker : qHom.ker = Λ := by
    ext z
    simp only [AddMonoidHom.mem_ker, qHom, q, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨⟨n0, hn0⟩, ⟨n1, hn1⟩⟩
      have he0 : bR.equivFun z 0 = (n0 : ℝ) := by
        change eR z 0 = (n0 : ℝ)
        simpa [zsmul_eq_mul] using hn0.symm
      have he1 : bR.equivFun z 1 = (n1 : ℝ) := by
        change eR z 1 = (n1 : ℝ)
        simpa [zsmul_eq_mul] using hn1.symm
      have hz : z = (n0 : ℝ) • bR 0 + (n1 : ℝ) • bR 1 := by
        have hsum := bR.sum_equivFun z
        rw [Fin.sum_univ_two, he0, he1] at hsum
        exact hsum.symm
      rw [hz]
      have h0 : (n0 : ℝ) • bR 0 = (n0 • (b 0 : ℂ)) := by
        simp [bR, Module.Basis.ofZLatticeBasis_apply, zsmul_eq_mul]
      have h1 : (n1 : ℝ) • bR 1 = (n1 • (b 1 : ℂ)) := by
        simp [bR, Module.Basis.ofZLatticeBasis_apply, zsmul_eq_mul]
      rw [h0, h1]
      exact Λ.add_mem (Λ.zsmul_mem (b 0).2 n0) (Λ.zsmul_mem (b 1).2 n1)
    · intro hz
      let y : L := ⟨z, hz⟩
      let c0 : ℤ := b.repr y 0
      let c1 : ℤ := b.repr y 1
      have hy : y = c0 • b 0 + c1 • b 1 := by
        have hsum := b.sum_repr y
        rw [Fin.sum_univ_two] at hsum
        exact hsum.symm
      have hz_eq : z = (c0 : ℝ) • bR 0 + (c1 : ℝ) • bR 1 := by
        have hcoe := congr_arg Subtype.val hy
        simpa [y, bR, Module.Basis.ofZLatticeBasis_apply, zsmul_eq_mul] using hcoe
      have hval : eR z = ![(c0 : ℝ), (c1 : ℝ)] := by
        rw [hz_eq, map_add, map_smul, map_smul]
        ext i; fin_cases i <;> simp [eR]
      refine ⟨⟨c0, ?_⟩, ⟨c1, ?_⟩⟩
      · simpa [zsmul_eq_mul] using (congr_fun hval 0).symm
      · simpa [zsmul_eq_mul] using (congr_fun hval 1).symm
  let eqv := QuotientAddGroup.liftEquiv Λ hq_surj hq_ker.symm
  have heqv_cont : Continuous eqv :=
    continuous_quot_lift _ hq_cont
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hhomeo1 : (ℂ ⧸ Λ) ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    heqv_cont.homeoOfEquivCompactToT2 (f := eqv.toEquiv)
  let hc : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  exact ⟨hhomeo1.trans (hc.prodCongr hc)⟩

end

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1.H3 := by
  open scoped Topology in
  open OMA.P_mo_373510_R1_H2_R1_H2_R1_H3 in
  intro F hconn ⟨α, hα_an, hα_nz, hα_compat⟩
  obtain ⟨δ, ψ, hδ_pos, hψ⟩ := uniform_transChart_family hα_an hα_nz
  let step : ℂ → F.carrier → F.carrier := fun v p => (ψ p).chart.symm v
  have hstep_zero : ∀ p, step 0 p = p := fun p => by
    dsimp [step]
    rw [← (hψ p).2.2, (ψ p).chart.left_inv (hψ p).2.1]
  have hstep_add : ∀ {u v : ℂ} (p : F.carrier), ‖u‖ < δ / 2 → ‖v‖ < δ / 2 →
      step u (step v p) = step (u + v) p := by
    intro u v p hu hv
    have hv_tgt : v ∈ (ψ p).chart.target := by
      rw [(ψ p).chart_target, (hψ p).1, Metric.mem_ball, dist_zero_right]
      linarith
    have hq_src : step v p ∈ (ψ p).chart.source := (ψ p).chart.map_target hv_tgt
    have hq_val : (ψ p).chart (step v p) = v := (ψ p).chart.right_inv hv_tgt
    have h1 := step_eq_of_chart hα_nz hα_compat hψ (ψ p) hq_src (v := u) (by linarith) fun t ht => by
      rw [hq_val, (hψ p).1, Metric.mem_ball, dist_zero_right]
      calc ‖v + (t : ℂ) * u‖ ≤ ‖v‖ + ‖(t : ℂ) * u‖ := norm_add_le _ _
        _ = ‖v‖ + t * ‖u‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        _ ≤ ‖v‖ + 1 * ‖u‖ := by gcongr; exact ht.2
        _ < δ / 2 + δ / 2 := by linarith
        _ = δ := add_halves δ
    simpa [step, hq_val, add_comm] using h1
  have hstep_iter : ∀ (m : ℕ) (hm : 0 < m) {w : ℂ} (hw : ‖w‖ < δ / 2) (p : F.carrier),
      (step (w / (m : ℂ)))^[m] p = step w p := by
    intro m hm w hw p
    have haux : ∀ k ≤ m, (step (w / (m : ℂ)))^[k] p = step (((k : ℂ) / (m : ℂ)) * w) p := by
      intro k hk
      induction k with
      | zero => simp [hstep_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
        have h1 : ‖w / (m : ℂ)‖ < δ / 2 := by
          rw [norm_div, Complex.norm_natCast]
          have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
          calc ‖w‖ / (m : ℝ) ≤ ‖w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg w) zero_lt_one hm1
            _ = ‖w‖ := div_one _
            _ < δ / 2 := hw
        have h2 : ‖((k : ℂ) / (m : ℂ)) * w‖ < δ / 2 := by
          rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
          have hkm : (k : ℝ) / (m : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hm)]
            exact Nat.cast_le.mpr (Nat.le_of_succ_le hk)
          calc ((k : ℝ) / (m : ℝ)) * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hkm (norm_nonneg w)
            _ = ‖w‖ := one_mul _
            _ < δ / 2 := hw
        rw [hstep_add p h1 h2]
        congr 1
        push_cast
        ring
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simpa [div_self hm0] using haux m le_rfl
  let nOf : ℂ → ℕ := fun z => Nat.floor (2 * ‖z‖ / δ) + 1
  have hnOf_pos : ∀ z, 0 < nOf z := fun z => Nat.succ_pos _
  have hnOf_small : ∀ z, ‖z / (nOf z : ℂ)‖ < δ / 2 := by
    intro z
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ (Nat.cast_pos.mpr (hnOf_pos z))]
    have hfl : 2 * ‖z‖ / δ < (nOf z : ℝ) := by
      simpa [nOf] using Nat.lt_floor_add_one (2 * ‖z‖ / δ)
    have := (div_lt_iff₀ hδ_pos).mp hfl
    linarith
  let act : ℂ → F.carrier → F.carrier := fun z p => (step (z / (nOf z : ℂ)))^[nOf z] p
  have hact_eq_iter : ∀ (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : ‖z / (N : ℂ)‖ < δ / 2) (p : F.carrier),
      act z p = (step (z / (N : ℂ)))^[N] p := by
    intro N hN z hz p
    let M : ℕ := nOf z
    have hM : 0 < M := hnOf_pos z
    have hzM : ‖z / (M : ℂ)‖ < δ / 2 := hnOf_small z
    have hM_ref : (step (z / (M : ℂ)))^[M] p = (step (z / ((M * N : ℕ) : ℂ)))^[M * N] p := by
      have hfn : step (z / (M : ℂ)) = (step (z / ((M * N : ℕ) : ℂ)))^[N] := by
        funext q
        have hdiv : z / ((M * N : ℕ) : ℂ) = (z / (M : ℂ)) / (N : ℂ) := by
          push_cast; rw [div_div]
        rw [hdiv, hstep_iter N hN hzM q]
      rw [hfn, ← Function.iterate_mul, mul_comm]
    have hN_ref : (step (z / (N : ℂ)))^[N] p = (step (z / ((M * N : ℕ) : ℂ)))^[M * N] p := by
      have hfn : step (z / (N : ℂ)) = (step (z / ((M * N : ℕ) : ℂ)))^[M] := by
        funext q
        have hdiv : z / ((M * N : ℕ) : ℂ) = (z / (N : ℂ)) / (M : ℂ) := by
          push_cast; rw [div_div, mul_comm (N : ℂ)]
        rw [hdiv, hstep_iter M hM hz q]
      rw [hfn, ← Function.iterate_mul]
    exact hM_ref.trans hN_ref.symm
  have hact_small : ∀ {z : ℂ} (hz : ‖z‖ < δ / 2) (p : F.carrier), act z p = step z p := by
    intro z hz p
    have h1 := hact_eq_iter 1 zero_lt_one z (by simpa using hz) p
    simpa using h1
  have hact_zero : ∀ p, act 0 p = p := fun p => by
    rw [hact_small (by simp [hδ_pos]) p, hstep_zero]
  have hact_add : ∀ z w p, act (z + w) p = act z (act w p) := by
    intro z w p
    let N : ℕ := max (max (nOf z) (nOf w)) (nOf (z + w))
    have hN_pos : 0 < N := lt_of_lt_of_le (hnOf_pos z) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hsmall : ∀ u : ℂ, nOf u ≤ N → ‖u / (N : ℂ)‖ < δ / 2 := fun u hu => by
      have h1 := hnOf_small u
      rw [norm_div, Complex.norm_natCast] at h1 ⊢
      have hle : (nOf u : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hu
      exact lt_of_le_of_lt (div_le_div_of_nonneg_left (norm_nonneg u) (Nat.cast_pos.mpr (hnOf_pos u)) hle) h1
    have hzN : ‖z / (N : ℂ)‖ < δ / 2 := hsmall z (le_trans (le_max_left _ _) (le_max_left _ _))
    have hwN : ‖w / (N : ℂ)‖ < δ / 2 := hsmall w (le_trans (le_max_right _ _) (le_max_left _ _))
    have hzwN : ‖(z + w) / (N : ℂ)‖ < δ / 2 := hsmall (z + w) (le_max_right _ _)
    rw [hact_eq_iter N hN_pos (z + w) hzwN p,
        hact_eq_iter N hN_pos w hwN p,
        hact_eq_iter N hN_pos z hzN]
    have hcomm : Function.Commute (step (z / (N : ℂ))) (step (w / (N : ℂ))) := fun q => by
      rw [hstep_add q hzN hwN, hstep_add q hwN hzN, add_comm]
    have hcomp : step ((z + w) / (N : ℂ)) = step (z / (N : ℂ)) ∘ step (w / (N : ℂ)) := by
      funext q
      simp only [Function.comp_apply]
      rw [add_div, hstep_add q hzN hwN]
    rw [hcomp]
    exact congr_fun (Function.Commute.comp_iterate hcomm N) p
  have hact_cont : ∀ p : F.carrier, Continuous (fun z => act z p) := by
    intro p
    rw [continuous_iff_continuousAt]
    intro z₀
    have hev : (fun z => act z p) =ᶠ[𝓝 z₀] (fun z => (ψ (act z₀ p)).chart.symm (z - z₀)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ_pos))] with z hz
      have hdist : ‖z - z₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 : act z p = act (z - z₀) (act z₀ p) := by
        rw [← hact_add, sub_add_cancel]
      rw [h1, hact_small hdist]
    have hc : ContinuousAt (fun z => (ψ (act z₀ p)).chart.symm (z - z₀)) z₀ := by
      have h0_tgt : (0 : ℂ) ∈ (ψ (act z₀ p)).chart.target := by
        rw [(ψ (act z₀ p)).chart_target, (hψ (act z₀ p)).1]
        exact Metric.mem_ball_self hδ_pos
      have hc1 : ContinuousAt (ψ (act z₀ p)).chart.symm ((fun z => z - z₀) z₀) := by
        simpa using (ψ (act z₀ p)).chart.continuousOn_symm.continuousAt
          ((ψ (act z₀ p)).chart.open_target.mem_nhds h0_tgt)
      have hsub_cont : ContinuousAt (fun z : ℂ => z - z₀) z₀ :=
        (continuous_id.sub continuous_const).continuousAt
      exact ContinuousAt.comp (f := fun z : ℂ => z - z₀) hc1 hsub_cont
    exact hc.congr hev.symm
  have hact_open : ∀ p : F.carrier, IsOpenMap (fun z => act z p) := by
    intro p U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z₀, hz₀U, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀U
    let r' : ℝ := min r (δ / 2)
    have hr' : 0 < r' := lt_min hr (half_pos hδ_pos)
    let q : F.carrier := act z₀ p
    let V : Set F.carrier := (ψ q).chart.source ∩ (ψ q).chart ⁻¹' Metric.ball (0 : ℂ) r'
    have hV_open : IsOpen V :=
      (ψ q).chart.continuousOn.isOpen_inter_preimage (ψ q).chart.open_source Metric.isOpen_ball
    have hqV : q ∈ V := ⟨(hψ q).2.1, by simp [(hψ q).2.2, Metric.mem_ball_self hr']⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hqV) ?_
    rintro y ⟨hy_src, hy_ball⟩
    let w : ℂ := (ψ q).chart y
    have hw_lt : ‖w‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
    have hw_r : z₀ + w ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_lt_of_le hw_lt (min_le_left _ _))
    refine ⟨z₀ + w, hw_r, ?_⟩
    dsimp only
    rw [add_comm, hact_add, hact_small (lt_of_lt_of_le hw_lt (min_le_right _ _))]
    exact (ψ q).chart.left_inv hy_src
  obtain ⟨x₀⟩ := (inferInstance : Nonempty F.carrier)
  let E : ℂ → F.carrier := fun z => act z x₀
  have hE_surj : Function.Surjective E := by
    have hopen : IsOpen (Set.range E) := by
      simpa [Set.image_univ] using hact_open x₀ Set.univ isOpen_univ
    have hclosed : IsClosed (Set.range E) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      have hOy : IsOpen (Set.range (fun z => act z y)) := by
        simpa [Set.image_univ] using hact_open y Set.univ isOpen_univ
      have hy_mem : y ∈ Set.range (fun z => act z y) := ⟨0, hact_zero y⟩
      refine Filter.mem_of_superset (hOy.mem_nhds hy_mem) ?_
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      apply hy
      refine ⟨w - z, ?_⟩
      have h1 : act (-z) (act z y) = y := by rw [← hact_add, neg_add_cancel, hact_zero]
      have h2 : act (w - z) x₀ = act (-z) (act w x₀) := by rw [sub_eq_add_neg, add_comm, hact_add]
      change act (w - z) x₀ = y
      have hw' : act w x₀ = act z y := hw
      rw [h2, hw', h1]
    have hne : (Set.range E).Nonempty := ⟨x₀, 0, hact_zero x₀⟩
    have huniv : Set.range E = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
    intro y
    rw [← Set.mem_range, huniv]
    trivial
  let Λ : AddSubgroup ℂ :=
    { carrier := {z : ℂ | act z x₀ = x₀}
      add_mem' := fun {a b} ha hb => by
        change act (a + b) x₀ = x₀
        rw [hact_add, hb, ha]
      zero_mem' := hact_zero x₀
      neg_mem' := fun {a} ha => by
        change act (-a) x₀ = x₀
        have h1 : act (-a) (act a x₀) = x₀ := by rw [← hact_add, neg_add_cancel, hact_zero]
        rwa [ha] at h1 }
  have hE_eq : ∀ z w : ℂ, E z = E w ↔ QuotientAddGroup.mk (s := Λ) z = QuotientAddGroup.mk (s := Λ) w := by
    intro z w
    rw [QuotientAddGroup.eq]
    change act z x₀ = act w x₀ ↔ act (-z + w) x₀ = x₀
    constructor
    · intro h
      rw [hact_add, ← h, ← hact_add, neg_add_cancel, hact_zero]
    · intro h
      have h1 : act z (act (-z + w) x₀) = act z x₀ := congr_arg (act z) h
      rw [← hact_add, add_neg_cancel_left] at h1
      exact h1.symm
  let desc : (ℂ ⧸ Λ) → F.carrier := Quotient.lift E fun z w h => by
    have h1 : QuotientAddGroup.mk (s := Λ) z = QuotientAddGroup.mk (s := Λ) w := Quotient.sound h
    exact (hE_eq z w).mpr h1
  have hdesc_bij : Function.Bijective desc := by
    constructor
    · intro a b hab
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective b
      exact (hE_eq z w).mp hab
    · intro y
      obtain ⟨z, rfl⟩ := hE_surj y
      exact ⟨QuotientAddGroup.mk z, rfl⟩
  have hdesc_cont : Continuous desc := continuous_quot_lift _ (hact_cont x₀)
  have hdesc_open : IsOpenMap desc := by
    intro U hU
    have hpre : IsOpen (QuotientAddGroup.mk ⁻¹' U) := hU.preimage QuotientAddGroup.continuous_mk
    have himg : desc '' U = E '' (QuotientAddGroup.mk ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨a, haU, rfl⟩
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective a
        exact ⟨z, haU, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨QuotientAddGroup.mk z, hz, rfl⟩
    rw [himg]
    exact hact_open x₀ _ hpre
  let eF : (ℂ ⧸ Λ) ≃ₜ F.carrier :=
    { toEquiv := Equiv.ofBijective desc hdesc_bij
      continuous_toFun := hdesc_cont
      continuous_invFun := continuous_def.mpr fun U hU => by
        have himg : (Equiv.ofBijective desc hdesc_bij).symm ⁻¹' U = desc '' U := by
          ext y
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hy
            exact ⟨(Equiv.ofBijective desc hdesc_bij).symm y, hy,
              (Equiv.ofBijective desc hdesc_bij).apply_symm_apply y⟩
          · rintro ⟨a, haU, rfl⟩
            change (Equiv.ofBijective desc hdesc_bij).symm (Equiv.ofBijective desc hdesc_bij a) ∈ U
            rwa [(Equiv.ofBijective desc hdesc_bij).symm_apply_apply]
        change IsOpen ((Equiv.ofBijective desc hdesc_bij).symm ⁻¹' U)
        rw [himg]
        exact hdesc_open U hU }
  have : CompactSpace (ℂ ⧸ Λ) := eF.symm.compactSpace
  have : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have hsing : ({0} : Set Λ) = Subtype.val ⁻¹' Metric.ball (0 : ℂ) (δ / 2) := by
      ext ⟨z, hz⟩
      simp only [Set.mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero, Set.mem_preimage,
        Metric.mem_ball, dist_zero_right]
      constructor
      · intro h; simp [h, half_pos hδ_pos]
      · intro hlt
        have hz' : act z x₀ = x₀ := hz
        have h1 : (ψ x₀).chart.symm z = x₀ := (hact_small hlt x₀).symm.trans hz'
        have hzt : z ∈ (ψ x₀).chart.target := by
          rw [(ψ x₀).chart_target, (hψ x₀).1, Metric.mem_ball, dist_zero_right]
          linarith
        have h2 := congr_arg (ψ x₀).chart h1
        rw [(ψ x₀).chart.right_inv hzt, (hψ x₀).2.2] at h2
        exact h2
    rw [hsing]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  obtain ⟨eT⟩ := quotient_homeomorph_torus Λ
  exact ⟨eF.symm.trans eT⟩
