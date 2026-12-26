import OMAReductions.R_mo_373510_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of Ehresmann Fibration Theorem (`mo-373510.R1.H2.R1.H1`)

This file reduces `OMA.R_mo_373510_R1_H2_R1.H1` (a smooth proper 1-parameter submersion
over `ℝ` induces a smooth diffeomorphism between its fibers over `0` and `1`) to two
clean, independent lemmas:

1. `H1` (Smooth compactly-supported horizontal lift): Every proper smooth submersion
   `π : E → ℝ` admits a smooth compactly-supported vector field `w` on `E` satisfying
   `mfderiv π p (w p) = 1` on `π ⁻¹' (-1, 2)`.
2. `H2` (Smooth local ODE flows in Euclidean space): Every `C^∞` vector field on an open
   subset of `ℝ × ComplexCoordinates 2` admits a `C^∞` local flow solving the autonomous
   ODE with respect to time and initial condition.

Inside `main`, we prove the full manifold gluing part of Ehresmann's theorem from `H1`
and `H2`: global completeness of the compactly-supported vector field via Mathlib's
uniform-time theorem, semigroup property and `C^∞` smoothness of the time-`±1` flows,
exact fiber transport `π (flow 1 p) = 1` and `π (flow (-1) q) = 0` via connectedness,
and smoothness of the induced fiber diffeomorphism via the slice chart assumptions.
-/

namespace OMA.R_mo_373510_R1_H2_R1_H1_R1

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology

/-- `H1` (Smooth compactly-supported horizontal lift): Every proper smooth submersion
`π : E → ℝ` admits a smooth vector field `w` vanishing outside a compact set `K` such
that `mfderiv π p (w p) = 1` whenever `π p ∈ (-1, 2)`. -/
def H1 : Prop :=
  let C2 := ComplexCoordinates 2
  let IE := 𝓘(ℝ, ℝ × C2)
  ∀ (E : Type 0) [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [ChartedSpace (ℝ × C2) E] [IsManifold IE ∞ E] (π : E → ℝ),
    IsProperMap π →
    (∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas IE ∞ E,
      p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) →
    ∃ (w : (p : E) → TangentSpace IE p) (K : Set E),
      ContMDiff IE IE.tangent ∞ (fun p => (⟨p, w p⟩ : TangentBundle IE E)) ∧
      IsCompact K ∧
      (∀ p ∉ K, w p = 0) ∧
      (∀ p : E, π p ∈ Set.Ioo (-1 : ℝ) 2 → mfderiv IE 𝓘(ℝ, ℝ) π p (w p) = 1)

/-- `H2` (Smooth local ODE flow in Euclidean space): Every smooth autonomous vector field
on an open subset of `ℝ × ComplexCoordinates 2` admits a smooth local flow. -/
def H2 : Prop :=
  let V := ℝ × ComplexCoordinates 2
  ∀ (f : V → V) (U : Set V) (x₀ : V),
    IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U →
    ∃ (W : Set V) (ε : ℝ) (Φ : ℝ → V → V),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ 0 < ε ∧
      ContDiffOn ℝ ∞ (Function.uncurry Φ) (Set.Ioo (-ε) ε ×ˢ W) ∧
      (∀ x ∈ W, Φ 0 x = x) ∧
      (∀ x ∈ W, ∀ t ∈ Set.Ioo (-ε) ε,
        Φ t x ∈ U ∧ HasDerivAt (fun s => Φ s x) (f (Φ t x)) t)

section Helpers

private abbrev V := ℝ × ComplexCoordinates 2

private lemma closedComplexManifold_isManifoldReal {n : ℕ} (X : ClosedComplexManifold.{0} n) :
    IsManifold 𝓘(ℝ, ComplexCoordinates n) ∞ X.carrier := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ComplexCoordinates n) ∞ X.carrier fun e e' he he' => ?_
  have hcomp :=
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ComplexCoordinates n)) he he').1
  have hcont : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hcomp
  have hreal : ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source :=
    (hcont.restrict_scalars ℝ).of_le le_top
  simpa using hreal

private lemma contMDiff_proj_of_submersion
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ}
    (hsub : ∀ p : E, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E,
      p ∈ φ.source ∧ ∀ q ∈ φ.source, (φ q).1 = π q) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π := by
  intro p
  obtain ⟨φ, hφ_mem, hp_src, hφ_eq⟩ := hsub p
  have hφ_cmd : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ p :=
    contMDiffAt_of_mem_maximalAtlas hφ_mem hp_src
  have hfst : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun q => (φ q).1) p :=
    contDiffAt_fst.contMDiffAt.comp p hφ_cmd
  refine hfst.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hp_src] with q hq
  exact (hφ_eq q hq).symm

private lemma local_smooth_flow_of_H2
    (h2 : H2)
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {w : (p : E) → TangentSpace 𝓘(ℝ, V) p}
    (hw : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ (fun p => (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, V) E)))
    (p₀ : E) :
    ∃ (U : Set E) (ε : ℝ) (Ψ : ℝ → E → E),
      IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧
      (∀ p ∈ U, Ψ 0 p = p ∧ IsMIntegralCurveOn (fun t => Ψ t p) w (Set.Ioo (-ε) ε)) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Ψ t) U) := by
  let IE := 𝓘(ℝ, V)
  let e := extChartAt IE p₀
  let s : E → TangentBundle IE E := fun p => ⟨p, w p⟩
  let f : V → V := fun z =>
    tangentCoordChange IE (e.symm z) p₀ (e.symm z) (w (e.symm z))
  have he_open : IsOpen e.target := isOpen_extChartAt_target p₀
  have hp₀_tgt : e p₀ ∈ e.target := mem_extChartAt_target p₀
  have hf_smooth : ContDiffOn ℝ ∞ f e.target := by
    intro z hz
    have hq_src : e.symm z ∈ (chartAt V p₀).source := by
      rw [← extChartAt_source IE p₀]
      exact e.map_target hz
    have hsq_src : s (e.symm z) ∈ (chartAt (ModelProd V V) (s p₀)).source := by
      simpa [s, TangentBundle.chartAt, FiberBundle.chartedSpace_chartAt] using hq_src
    have hcmd : ContMDiffAt IE IE.tangent ∞ s (e.symm z) := hw (e.symm z)
    rw [contMDiffAt_iff_of_mem_source hq_src hsq_src] at hcmd
    have hcd : ContDiffAt ℝ ∞
        (extChartAt IE.tangent (s p₀) ∘ s ∘ e.symm) z := by
      have h1 := hcmd.2
      rw [e.right_inv hz] at h1
      have hrange : Set.range IE = Set.univ := Set.range_id
      rw [hrange, contDiffWithinAt_univ] at h1
      exact h1
    have hcd2 : ContDiffAt ℝ ∞ (fun y => (extChartAt IE.tangent (s p₀) (s (e.symm y))).2) z :=
      contDiffAt_snd.comp z hcd
    refine (hcd2.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [he_open.mem_nhds hz] with y hy
    rfl
  obtain ⟨W, ε, Φ, hW_open, hp₀W, hWU, hε, hΦ_smooth, hΦ0, hΦ_ode⟩ :=
    h2 f e.target (e p₀) he_open hp₀_tgt hf_smooth
  let U : Set E := e.source ∩ e ⁻¹' W
  let Ψ : ℝ → E → E := fun t p => e.symm (Φ t (e p))
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀) hW_open
  have hp₀U : p₀ ∈ U := ⟨mem_extChartAt_source p₀, hp₀W⟩
  refine ⟨U, ε, Ψ, hU_open, hp₀U, hε, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · simp only [Ψ, hΦ0 (e p) hp.2, e.left_inv hp.1]
    · intro t ht
      have hode := hΦ_ode (e p) hp.2 t ht
      have hmem_tgt : Φ t (e p) ∈ e.target := hode.1
      have hdrv : HasDerivAt (fun u => Φ u (e p)) (f (Φ t (e p))) t := hode.2
      let q : E := e.symm (Φ t (e p))
      have hq_src : q ∈ e.source := e.map_target hmem_tgt
      have hq_self : q ∈ (extChartAt IE q).source := mem_extChartAt_source q
      apply HasMFDerivAt.hasMFDerivWithinAt
      have hcont_at : ContinuousAt (fun u => e.symm (Φ u (e p))) t :=
        ContinuousAt.comp (g := e.symm) (f := fun u => Φ u (e p))
          (continuousAt_extChartAt_symm'' hmem_tgt) hdrv.continuousAt
      refine ⟨hcont_at, ?_⟩
      have htc : HasFDerivAt (extChartAt IE q ∘ e.symm)
          (tangentCoordChange IE p₀ q q) (Φ t (e p)) := by
        have h1 := hasFDerivWithinAt_tangentCoordChange (I := IE) (x := p₀) (y := q) (z := q)
          ⟨hq_src, hq_self⟩
        rw [e.right_inv hmem_tgt] at h1
        have hrange : Set.range IE = Set.univ := Set.range_id
        rw [hrange, hasFDerivWithinAt_univ] at h1
        exact h1
      have hdrv_q : HasDerivAt ((extChartAt IE q ∘ e.symm) ∘ (fun u => Φ u (e p)))
          ((w q : V)) t := by
        have h1 := htc.comp_hasDerivAt t hdrv
        let vq : V := w q
        have h2 : tangentCoordChange IE p₀ q q (f (Φ t (e p))) = vq := by
          change tangentCoordChange IE p₀ q q (tangentCoordChange IE q p₀ q vq) = vq
          rw [tangentCoordChange_comp (I := IE) (x := p₀) ⟨⟨hq_self, hq_src⟩, hq_self⟩,
            tangentCoordChange_self (I := IE) (x := q) (z := q) hq_self]
        rwa [h2] at h1
      have hfderiv_q : HasFDerivWithinAt ((extChartAt IE q ∘ e.symm) ∘ (fun u => Φ u (e p)))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (w q : V)) Set.univ t :=
        hdrv_q.hasDerivWithinAt.hasFDerivWithinAt
      have hrange_r : Set.range (𝓘(ℝ, ℝ) : ℝ → ℝ) = Set.univ := Set.range_id
      rw [← hrange_r] at hfderiv_q
      exact hfderiv_q
  · intro t ht
    have hU_sub : U ⊆ e.source := Set.inter_subset_left
    have hmaps : Set.MapsTo (Ψ t) U e.source := by
      intro p hp
      exact e.map_target (hΦ_ode (e p) hp.2 t ht).1
    have hΦt_cd : ContDiffOn ℝ ∞ (fun z => Φ t z) W := by
      have h1 : ContDiffOn ℝ ∞ (fun z => ((t, z) : ℝ × V)) W :=
        contDiffOn_const.prodMk contDiffOn_id
      have h2' : ContDiffOn ℝ ∞ (Function.uncurry Φ ∘ fun z => (t, z)) W :=
        hΦ_smooth.comp h1 (fun z hz => ⟨ht, hz⟩)
      exact h2'
    have hcont : ContinuousOn (Ψ t) U := by
      have h1 : ContinuousOn (fun p => Φ t (e p)) U :=
        hΦt_cd.continuousOn.comp (continuousOn_extChartAt p₀ |>.mono hU_sub) (fun p hp => hp.2)
      exact (continuousOn_extChartAt_symm p₀).comp h1 (fun p hp => (hΦ_ode (e p) hp.2 t ht).1)
    intro p hp
    have hq_src : Ψ t p ∈ (chartAt V p₀).source := by
      rw [← extChartAt_source IE p₀]
      exact hmaps hp
    have hp_src : p ∈ (chartAt V p₀).source := by
      rw [← extChartAt_source IE p₀]
      exact hp.1
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff_of_mem_source hp_src hq_src]
    refine ⟨hcont.continuousAt (hU_open.mem_nhds hp), ?_⟩
    have hcd_at : ContDiffAt ℝ ∞ (fun z => Φ t z) (e p) :=
      hΦt_cd.contDiffAt (hW_open.mem_nhds hp.2)
    refine (hcd_at.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hW_open.mem_nhds hp.2] with z hz
    simp only [Function.comp_apply, Ψ]
    have hzs : e.symm z ∈ e.source := e.map_target (hWU hz)
    rw [e.right_inv (hWU hz), e.right_inv (hΦ_ode z hz t ht).1]

private lemma const_isMIntegralCurve_of_zero
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {w : (p : E) → TangentSpace 𝓘(ℝ, V) p}
    {p : E} (hp : w p = 0) :
    IsMIntegralCurve (fun _ : ℝ => p) w := by
  intro t
  show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun _ : ℝ => p) t ((1 : ℝ →L[ℝ] ℝ).smulRight (w p))
  rw [hp, ContinuousLinearMap.smulRight_zero]
  exact hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, V)) p t

private lemma proj_flow_affine
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ} (hπ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π)
    {w : (p : E) → TangentSpace 𝓘(ℝ, V) p}
    (hw_lift : ∀ p : E, π p ∈ Set.Ioo (-1 : ℝ) 2 → mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π p (w p) = 1)
    {γ : ℝ → E} (hγ : IsMIntegralCurve γ w)
    {c a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Icc a b) (hγ0 : π (γ 0) = c)
    (hsub_ioo : ∀ t ∈ Set.Icc a b, c + t ∈ Set.Ioo (-1 : ℝ) 2) :
    ∀ t ∈ Set.Icc a b, π (γ t) = c + t := by
  let S : Set ℝ := {t : ℝ | π (γ t) = c + t}
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hS_closed : IsClosed S :=
    isClosed_eq (hπ.continuous.comp hγ_cont) (continuous_const.add continuous_id)
  have h_loc : ∀ t₀ ∈ Set.Icc a b ∩ S, ∃ δ > 0, ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), t ∈ S := by
    rintro t₀ ⟨ht₀_icc, ht₀_S⟩
    have ht₀_ioo : π (γ t₀) ∈ Set.Ioo (-1 : ℝ) 2 := by
      rw [ht₀_S]
      exact hsub_ioo t₀ ht₀_icc
    have hnhds : (fun t => π (γ t)) ⁻¹' Set.Ioo (-1 : ℝ) 2 ∈ 𝓝 t₀ :=
      (hπ.continuous.comp hγ_cont).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht₀_ioo)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hderiv_on : ∀ u ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
        DifferentiableAt ℝ (fun s : ℝ => π (γ s) - (c + s)) u ∧
        fderiv ℝ (fun s : ℝ => π (γ s) - (c + s)) u = 0 := by
      intro u hu
      have hu_ball : u ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hu_ioo : π (γ u) ∈ Set.Ioo (-1 : ℝ) 2 := hball hu_ball
      have hcomp :=
        ((hπ (γ u)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u (hγ u)
      let L : ℝ →L[ℝ] ℝ :=
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (w (γ u)))
      have hf1 : HasFDerivAt (fun s : ℝ => π (γ s)) L u := hcomp.hasFDerivAt
      have hf2 : HasFDerivAt (fun s : ℝ => c + s) (ContinuousLinearMap.id ℝ ℝ) u :=
        (hasFDerivAt_id u).const_add c
      have hdiff : DifferentiableAt ℝ (fun s : ℝ => π (γ s) - (c + s)) u :=
        hf1.differentiableAt.sub hf2.differentiableAt
      refine ⟨hdiff, ?_⟩
      have hsub_fd : HasFDerivAt (fun s : ℝ => π (γ s) - (c + s))
          (L - ContinuousLinearMap.id ℝ ℝ) u :=
        hf1.sub hf2
      rw [hsub_fd.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      have hLv : L v = v := by
        change ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)) (v • w (γ u)) : ℝ) = v
        have hsmul : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)) (v • w (γ u)) =
            v • (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π (γ u)) (w (γ u)) :=
          map_smul _ _ _
        rw [hsmul, hw_lift (γ u) hu_ioo]
        exact mul_one v
      show L v - v = 0
      rw [hLv, sub_self]
    have hconst : (π (γ t) - (c + t)) = (π (γ t₀) - (c + t₀)) := by
      have hconv : Convex ℝ (Set.Ioo (t₀ - δ) (t₀ + δ)) := convex_Ioo _ _
      exact hconv.is_const_of_fderivWithin_eq_zero
        (fun u hu => (hderiv_on u hu).1.differentiableWithinAt)
        (fun u hu => by
          rw [fderivWithin_of_isOpen isOpen_Ioo hu]
          exact (hderiv_on u hu).2)
        ht ⟨by linarith, by linarith⟩
    have ht₀_zero : π (γ t₀) - (c + t₀) = 0 := sub_eq_zero.mpr ht₀_S
    exact sub_eq_zero.mp (hconst.trans ht₀_zero)
  have hsub : Set.Icc a b ⊆ S := by
    have hconn : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
    have h_open_in : IsOpen {x : Set.Icc a b | (x : ℝ) ∈ S} := by
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨δ, hδ, hδS⟩ := h_loc x.1 ⟨x.2, hx⟩
      refine ⟨(Subtype.val : Set.Icc a b → ℝ) ⁻¹' Set.Ioo (x.1 - δ) (x.1 + δ),
        fun y hy => hδS y.1 hy, isOpen_Ioo.preimage continuous_subtype_val,
        ⟨by linarith, by linarith⟩⟩
    have h_closed_in : IsClosed {x : Set.Icc a b | (x : ℝ) ∈ S} :=
      hS_closed.preimage continuous_subtype_val
    have hclopen : IsClopen {x : Set.Icc a b | (x : ℝ) ∈ S} := ⟨h_closed_in, h_open_in⟩
    have : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace hconn
    have hne : ({x : Set.Icc a b | (x : ℝ) ∈ S}).Nonempty :=
      ⟨⟨0, h0⟩, by simp [S, hγ0]⟩
    have huniv := hclopen.eq_univ hne
    intro t ht
    have : (⟨t, ht⟩ : Set.Icc a b) ∈ Set.univ := trivial
    rw [← huniv] at this
    exact this
  exact fun t ht => hsub ht

private lemma contMDiff_fiber_induced
    {X Y : ClosedComplexManifold.{0} 2}
    {E : Type 0} [TopologicalSpace E] [T2Space E]
    [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ} {t₀ : ℝ}
    {ι₀ : X.carrier → E} {ι₁ : Y.carrier → E}
    (hι₀_range : Set.range ι₀ = π ⁻¹' {t₀})
    (hι₁_inj : Function.Injective ι₁)
    (hι₁_cont : Continuous ι₁)
    (hι₀_slice : ∀ x : X.carrier,
      ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ComplexCoordinates 2) ∞ X.carrier,
        ι₀ x ∈ φ.source ∧ x ∈ ψ.source ∧
        (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ x' ∈ ψ.source, ι₀ x' ∈ φ.source ∧ (φ (ι₀ x')).2 = ψ x'))
    (hι₁_slice : ∀ y : Y.carrier,
      ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E,
      ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ComplexCoordinates 2) ∞ Y.carrier,
        ι₁ y ∈ φ.source ∧ y ∈ ψ.source ∧
        (∀ q ∈ φ.source, (φ q).1 = π q) ∧
        (∀ y' ∈ ψ.source, ι₁ y' ∈ φ.source ∧ (φ (ι₁ y')).2 = ψ y'))
    {F : E → E} (hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ F)
    {g : X.carrier → Y.carrier} (hg : ∀ x : X.carrier, ι₁ (g x) = F (ι₀ x)) :
    ContMDiff 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ g := by
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 2) ∞ X.carrier :=
    closedComplexManifold_isManifoldReal X
  have : IsManifold 𝓘(ℝ, ComplexCoordinates 2) ∞ Y.carrier :=
    closedComplexManifold_isManifoldReal Y
  have hπ_eq : ∀ x' : X.carrier, π (ι₀ x') = t₀ := fun x' => by
    have hmem : ι₀ x' ∈ π ⁻¹' {t₀} := hι₀_range ▸ Set.mem_range_self x'
    exact hmem
  have hι₁_ind : Topology.IsInducing ι₁ :=
    (hι₁_cont.isClosedEmbedding hι₁_inj).isInducing
  have hg_cont : Continuous g := by
    rw [hι₁_ind.continuous_iff]
    have hcomp : ι₁ ∘ g = F ∘ ι₀ := funext hg
    rw [hcomp]
    refine hF.continuous.comp (continuous_iff_continuousAt.mpr fun x => ?_)
    obtain ⟨φ, _, ψ, _, hxφ, hxψ, hφπ, hψeq⟩ := hι₀_slice x
    have hlocal : ∀ x' ∈ ψ.source, ι₀ x' = φ.symm (t₀, ψ x') := by
      intro x' hx'
      have hmem : ι₀ x' ∈ φ.source := (hψeq x' hx').1
      have hpair : φ (ι₀ x') = (t₀, ψ x') :=
        Prod.ext ((hφπ (ι₀ x') hmem).trans (hπ_eq x')) (hψeq x' hx').2
      rw [← hpair, φ.left_inv hmem]
    have hcont_rhs : ContinuousAt (fun x' => φ.symm (t₀, ψ x')) x := by
      have hpair : (t₀, ψ x) ∈ φ.target := by
        have heq : φ (ι₀ x) = (t₀, ψ x) :=
          Prod.ext ((hφπ (ι₀ x) hxφ).trans (hπ_eq x)) (hψeq x hxψ).2
        rw [← heq]
        exact φ.map_source hxφ
      have hpair_cont : ContinuousAt (fun x' => (t₀, ψ x')) x :=
        continuousAt_const.prodMk (ψ.continuousOn.continuousAt (ψ.open_source.mem_nhds hxψ))
      have hsymm_cont : ContinuousAt φ.symm (t₀, ψ x) :=
        φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hpair)
      exact ContinuousAt.comp (g := φ.symm) (f := fun x' => (t₀, ψ x')) hsymm_cont hpair_cont
    exact hcont_rhs.congr (Filter.eventually_of_mem (ψ.open_source.mem_nhds hxψ) fun x' hx' =>
      (hlocal x' hx').symm)
  intro x
  obtain ⟨φ₀, hφ₀_mem, ψ₀, hψ₀_mem, hxφ₀, hxψ₀, hφ₀π, hψ₀eq⟩ := hι₀_slice x
  obtain ⟨φ₁, hφ₁_mem, ψ₁, hψ₁_mem, hyφ₁, hyψ₁, _, hψ₁eq⟩ := hι₁_slice (g x)
  have h1 : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, V) ∞
      (fun z : ComplexCoordinates 2 => ((t₀, z) : V)) (ψ₀ x) :=
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have hpair_x : φ₀ (ι₀ x) = (t₀, ψ₀ x) :=
    Prod.ext ((hφ₀π (ι₀ x) hxφ₀).trans (hπ_eq x)) (hψ₀eq x hxψ₀).2
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ₀.symm (t₀, ψ₀ x) := by
    rw [← hpair_x]
    exact contMDiffAt_symm_of_mem_maximalAtlas hφ₀_mem (φ₀.map_source hxφ₀)
  have h3 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ F (ι₀ x) := hF (ι₀ x)
  have h4 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ₁ (F (ι₀ x)) := by
    rw [← hg x]
    exact contMDiffAt_of_mem_maximalAtlas hφ₁_mem hyφ₁
  have h5 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ComplexCoordinates 2) ∞ Prod.snd (φ₁ (F (ι₀ x))) :=
    contDiffAt_snd.contMDiffAt
  have hpair0 : φ₀.symm (t₀, ψ₀ x) = ι₀ x := by
    rw [← hpair_x, φ₀.left_inv hxφ₀]
  have hcomp_cmd : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞
      (fun z => (φ₁ (F (φ₀.symm (t₀, z)))).2) (ψ₀ x) := by
    have h23 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (F ∘ φ₀.symm) (t₀, ψ₀ x) :=
      (hpair0.symm ▸ h3).comp (t₀, ψ₀ x) h2
    have h234 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (φ₁ ∘ F ∘ φ₀.symm) (t₀, ψ₀ x) :=
      (hpair0.symm ▸ h4).comp (t₀, ψ₀ x) h23
    have h2345 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ComplexCoordinates 2) ∞
        (Prod.snd ∘ φ₁ ∘ F ∘ φ₀.symm) (t₀, ψ₀ x) :=
      (hpair0.symm ▸ h5).comp (t₀, ψ₀ x) h234
    exact h2345.comp (ψ₀ x) h1
  have hψ₀_cmd : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ ψ₀ x :=
    contMDiffAt_of_mem_maximalAtlas hψ₀_mem hxψ₀
  have hψ₁_symm : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞
      ψ₁.symm (ψ₁ (g x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hψ₁_mem (ψ₁.map_source hyψ₁)
  have hval : (φ₁ (F (φ₀.symm (t₀, ψ₀ x)))).2 = ψ₁ (g x) := by
    rw [hpair0, ← hg x]
    exact (hψ₁eq (g x) hyψ₁).2
  have hfull : ContMDiffAt 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞
      (fun x' => ψ₁.symm (φ₁ (F (φ₀.symm (t₀, ψ₀ x')))).2) x :=
    (hval.symm ▸ hψ₁_symm).comp x (hcomp_cmd.comp x hψ₀_cmd)
  refine hfull.congr_of_eventuallyEq ?_
  have hnhds1 : ψ₀.source ∈ 𝓝 x := ψ₀.open_source.mem_nhds hxψ₀
  have hnhds2 : g ⁻¹' ψ₁.source ∈ 𝓝 x :=
    hg_cont.continuousAt.preimage_mem_nhds (ψ₁.open_source.mem_nhds hyψ₁)
  filter_upwards [hnhds1, hnhds2] with x' hx'0 hx'1
  have hpair' : φ₀ (ι₀ x') = (t₀, ψ₀ x') :=
    Prod.ext ((hφ₀π (ι₀ x') (hψ₀eq x' hx'0).1).trans (hπ_eq x')) (hψ₀eq x' hx'0).2
  have hsymm' : φ₀.symm (t₀, ψ₀ x') = ι₀ x' := by
    rw [← hpair', φ₀.left_inv (hψ₀eq x' hx'0).1]
  rw [hsymm', ← hg x', (hψ₁eq (g x') hx'1).2, ψ₁.left_inv hx'1]

end Helpers

theorem main : H1 → H2 → OMA.R_mo_373510_R1_H2_R1.H1 := by
  classical
  intro h1 h2 X Y hstep
  rcases hstep with
    ⟨E, hTop, hT2, hSC, hChart, hMan, π, ι₀, ι₁, hproper, hsub,
      ⟨hι₀_inj, hι₀_range, hι₀_smooth, hι₀_slice⟩,
      ⟨hι₁_inj, hι₁_range, hι₁_smooth, hι₁_slice⟩⟩
  let _ : TopologicalSpace E := hTop
  have _ : T2Space E := hT2
  have _ : SecondCountableTopology E := hSC
  let _ : ChartedSpace V E := hChart
  have _ : IsManifold 𝓘(ℝ, V) ∞ E := hMan
  obtain ⟨w, K, hw_smooth, hK_compact, hw_zero, hw_lift⟩ := h1 E π hproper hsub
  have hw1 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent 1
      (fun p => (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, V) E)) :=
    hw_smooth.of_le (by simp)
  have hπ_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π := contMDiff_proj_of_submersion hsub
  have hloc : ∀ p₀ : E, ∃ (U : Set E) (ε : ℝ) (Ψ : ℝ → E → E),
      IsOpen U ∧ p₀ ∈ U ∧ 0 < ε ∧
      (∀ p ∈ U, Ψ 0 p = p ∧ IsMIntegralCurveOn (fun t => Ψ t p) w (Set.Ioo (-ε) ε)) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Ψ t) U) :=
    fun p₀ => local_smooth_flow_of_H2 h2 hw_smooth p₀
  choose U_of ε_of Ψ_of hU_open hpU hε_pos hΨ_ic hΨ_smooth using hloc
  obtain ⟨F, hKF⟩ := hK_compact.elim_finite_subcover U_of hU_open fun p _ =>
    Set.mem_iUnion.mpr ⟨p, hpU p⟩
  let δ : ℝ := F.fold min (1 : ℝ) ε_of
  have hδ_pos : 0 < δ := by
    have : ∀ (S : Finset E), 0 < S.fold min (1 : ℝ) ε_of := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact lt_min (hε_pos a) ih
    exact this F
  have hδ_le : ∀ a ∈ F, δ ≤ ε_of a := by
    intro a ha
    have : ∀ (S : Finset E), a ∈ S → S.fold min (1 : ℝ) ε_of ≤ ε_of a := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => exact False.elim (Finset.notMem_empty a hS)
      | insert b s hb ih =>
        rw [Finset.fold_insert hb]
        rcases Finset.mem_insert.mp hS with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hmem)
    exact this F ha
  have hunif : ∀ p : E, ∃ γ : ℝ → E, γ 0 = p ∧ IsMIntegralCurveOn γ w (Set.Ioo (-δ) δ) := by
    intro p
    by_cases hpK : p ∈ K
    · obtain ⟨a, haF, hpa⟩ := Set.mem_iUnion₂.mp (hKF hpK)
      refine ⟨fun t => Ψ_of a t p, (hΨ_ic a p hpa).1, ?_⟩
      have hle := hδ_le a haF
      exact (hΨ_ic a p hpa).2.mono (Set.Ioo_subset_Ioo (neg_le_neg hle) hle)
    · exact ⟨fun _ => p, rfl, (const_isMIntegralCurve_of_zero (hw_zero p hpK)).isMIntegralCurveOn _⟩
  have hglobal : ∀ p : E, ∃ γ : ℝ → E, γ 0 = p ∧ IsMIntegralCurve γ w :=
    fun p => exists_isMIntegralCurve_of_isMIntegralCurveOn hw1 hδ_pos hunif p
  choose γ_of hγ0 hγ_ic using hglobal
  let flow : ℝ → E → E := fun t p => γ_of p t
  have hflow0 : ∀ p, flow 0 p = p := hγ0
  have hflow_add : ∀ t s p, flow (t + s) p = flow t (flow s p) := by
    intro t s p
    have h1' : IsMIntegralCurve (fun u => flow (u + s) p) w := (hγ_ic p).comp_add s
    have h2' : IsMIntegralCurve (fun u => flow u (flow s p)) w := hγ_ic (flow s p)
    have h0' : (fun u => flow (u + s) p) 0 = (fun u => flow u (flow s p)) 0 := by
      simp [flow, hγ0]
    exact congr_fun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hw1 h1' h2' h0') t
  have hflow_small_smooth : ∀ t ∈ Set.Ioo (-δ) δ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow t) := by
    intro t ht p
    by_cases hpK : p ∈ K
    · obtain ⟨a, haF, hpa⟩ := Set.mem_iUnion₂.mp (hKF hpK)
      have hle := hδ_le a haF
      have ht_a : t ∈ Set.Ioo (-(ε_of a)) (ε_of a) :=
        Set.Ioo_subset_Ioo (neg_le_neg hle) hle ht
      have hcmd_a : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Ψ_of a t) p :=
        (hΨ_smooth a t ht_a).contMDiffAt ((hU_open a).mem_nhds hpa)
      refine hcmd_a.congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds hpa] with q hq
      have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
        (t₀ := (0 : ℝ)) ⟨neg_lt_zero.mpr (hε_pos a), hε_pos a⟩ hw1
        ((hγ_ic q).isMIntegralCurveOn _) (hΨ_ic a q hq).2
        (by rw [hγ0 q, (hΨ_ic a q hq).1]) ht_a
      exact heq
    · have hKc_open : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKc_open.mem_nhds hpK] with q hq
      have hconst := const_isMIntegralCurve_of_zero (hw_zero q hq)
      exact congr_fun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := (0 : ℝ))
        hw1 (hγ_ic q) hconst (hγ0 q)) t
  have hflow_iter : ∀ (n : ℕ) (s : ℝ) (p : E), flow ((n : ℝ) * s) p = (flow s)^[n] p := by
    intro n s
    induction n with
    | zero =>
      intro p
      simp [hflow0]
    | succ k ih =>
      intro p
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, hflow_add, ih, Function.iterate_succ_apply']
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (one_div_pos.mpr hδ_pos) hN
  have hs_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  have hflow1_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow 1) := by
    have hstep_s : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow (1 / (N : ℝ))) :=
      hflow_small_smooth (1 / (N : ℝ)) ⟨by linarith [one_div_pos.mpr hN_pos], hs_lt⟩
    have heq : flow 1 = (flow (1 / (N : ℝ)))^[N] := by
      funext p
      have h1N : (N : ℝ) * (1 / (N : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hN_pos)
      calc flow 1 p = flow ((N : ℝ) * (1 / (N : ℝ))) p := by rw [h1N]
        _ = (flow (1 / (N : ℝ)))^[N] p := hflow_iter N (1 / (N : ℝ)) p
    rw [heq]
    exact hstep_s.iterate N
  have hflowm1_smooth : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow (-1)) := by
    have hstep_s : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (flow (-(1 / (N : ℝ)))) :=
      hflow_small_smooth (-(1 / (N : ℝ))) ⟨by linarith, by linarith [one_div_pos.mpr hN_pos]⟩
    have heq : flow (-1) = (flow (-(1 / (N : ℝ))))^[N] := by
      funext p
      have h1N : (N : ℝ) * (-(1 / (N : ℝ))) = -1 := by
        rw [mul_neg, mul_one_div_cancel (ne_of_gt hN_pos)]
      calc flow (-1) p = flow ((N : ℝ) * (-(1 / (N : ℝ)))) p := by rw [h1N]
        _ = (flow (-(1 / (N : ℝ))))^[N] p := hflow_iter N (-(1 / (N : ℝ))) p
    rw [heq]
    exact hstep_s.iterate N
  have hto_ex : ∀ x : X.carrier, ∃ y : Y.carrier, ι₁ y = flow 1 (ι₀ x) := by
    intro x
    have hπ0 : π (ι₀ x) = 0 := by
      have hmem : ι₀ x ∈ π ⁻¹' {0} := hι₀_range ▸ Set.mem_range_self x
      exact hmem
    have hπ1 : π (flow 1 (ι₀ x)) = 1 := by
      have := proj_flow_affine hπ_smooth hw_lift (hγ_ic (ι₀ x))
        (c := 0) (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ (by simpa [hγ0] using hπ0)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        1 ⟨zero_le_one, le_rfl⟩
      linarith
    have hmem : flow 1 (ι₀ x) ∈ Set.range ι₁ := by
      rw [hι₁_range]
      exact hπ1
    exact hmem
  have hinv_ex : ∀ y : Y.carrier, ∃ x : X.carrier, ι₀ x = flow (-1) (ι₁ y) := by
    intro y
    have hπ1 : π (ι₁ y) = 1 := by
      have hmem : ι₁ y ∈ π ⁻¹' {1} := hι₁_range ▸ Set.mem_range_self y
      exact hmem
    have hπ0 : π (flow (-1) (ι₁ y)) = 0 := by
      have := proj_flow_affine hπ_smooth hw_lift (hγ_ic (ι₁ y))
        (c := 1) (a := -1) (b := 0) ⟨by norm_num, le_rfl⟩ (by simpa [hγ0] using hπ1)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (-1) ⟨le_rfl, by norm_num⟩
      linarith
    have hmem : flow (-1) (ι₁ y) ∈ Set.range ι₀ := by
      rw [hι₀_range]
      exact hπ0
    exact hmem
  choose g hg using hto_ex
  choose ginv hginv using hinv_ex
  have hleft : Function.LeftInverse ginv g := by
    intro x
    apply hι₀_inj
    rw [hginv (g x), hg x, ← hflow_add]
    simp [hflow0]
  have hright : Function.RightInverse ginv g := by
    intro y
    apply hι₁_inj
    rw [hg (ginv y), hginv y, ← hflow_add]
    simp [hflow0]
  have hg_smooth : ContMDiff 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ g :=
    contMDiff_fiber_induced hι₀_range hι₁_inj hι₁_smooth.continuous
      hι₀_slice hι₁_slice hflow1_smooth hg
  have hginv_smooth : ContMDiff 𝓘(ℝ, ComplexCoordinates 2) 𝓘(ℝ, ComplexCoordinates 2) ∞ ginv :=
    contMDiff_fiber_induced hι₁_range hι₀_inj hι₀_smooth.continuous
      hι₁_slice hι₀_slice hflowm1_smooth hginv
  exact ⟨{ toEquiv := ⟨g, ginv, hleft, hright⟩
           contMDiff_toFun := hg_smooth
           contMDiff_invFun := hginv_smooth }⟩

end OMA.R_mo_373510_R1_H2_R1_H1_R1
