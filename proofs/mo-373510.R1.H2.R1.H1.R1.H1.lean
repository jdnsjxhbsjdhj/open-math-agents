import OMAReductions.R_mo_373510_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of Smooth Compactly-Supported Horizontal Lift (`mo-373510.R1.H2.R1.H1.R1.H1`)

Given a Hausdorff, second-countable smooth manifold `E` modeled on `ℝ × ComplexCoordinates 2`
and a proper smooth submersion `π : E → ℝ`, we construct a smooth vector field `w` on `E`
vanishing outside the compact set `K = π ⁻¹' [-2, 3]` such that `mfderiv π p (w p) = 1`
for every `p` with `π p ∈ (-1, 2)`:

1. Locally in each submersion chart `φ`, the pushforward of `(1, 0)` along `φ.symm` is a
   smooth local vector field `s_loc` satisfying `mfderiv π q (s_loc q) = 1`.
2. Since `{v | mfderiv π q v = 1}` is convex in every tangent space, Mathlib's
   `exists_contMDiffSection_forall_mem_convex_of_local` glues these local lifts via a
   smooth partition of unity into a global smooth horizontal vector field `v`.
3. Multiplying `v` by `χ ∘ π`, where `χ : ℝ → ℝ` is a smooth bump function equal to `1`
   on `[-1, 2]` and `0` outside `(-2, 3)`, yields the desired compactly-supported lift `w`.
-/

namespace OMA.P_mo_373510_R1_H2_R1_H1_R1_H1

open OMA.S_mo_373510
open scoped ContDiff Manifold Topology

private abbrev V := ℝ × ComplexCoordinates 2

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

private lemma local_horizontal_lift
    {E : Type 0} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℝ, V) ∞ E]
    {π : E → ℝ} (hπ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ π)
    {φ : OpenPartialHomeomorph E V} (hφ_mem : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ E)
    (hφ_eq : ∀ q ∈ φ.source, (φ q).1 = π q) :
    let v₀ : V := ((1 : ℝ), (0 : ComplexCoordinates 2))
    let s_loc : (q : E) → TangentSpace 𝓘(ℝ, V) q :=
      fun q => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm (φ q) v₀
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
      (fun q => (⟨q, s_loc q⟩ : TangentBundle 𝓘(ℝ, V) E)) φ.source ∧
    ∀ q ∈ φ.source, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) π q (s_loc q) = 1 := by
  let IE := 𝓘(ℝ, V)
  let v₀ : V := ((1 : ℝ), (0 : ComplexCoordinates 2))
  let s_loc : (q : E) → TangentSpace IE q :=
    fun q => mfderiv IE IE φ.symm (φ q) v₀
  have hlift : ∀ q ∈ φ.source, mfderiv IE 𝓘(ℝ, ℝ) π q (s_loc q) = 1 := by
    intro q hq
    have hq_tgt : φ q ∈ φ.target := φ.map_source hq
    have hφsymm_md : MDifferentiableAt IE IE φ.symm (φ q) :=
      (contMDiffAt_symm_of_mem_maximalAtlas hφ_mem hq_tgt).mdifferentiableAt (by simp)
    have hπ_md : MDifferentiableAt IE 𝓘(ℝ, ℝ) π (φ.symm (φ q)) :=
      (hπ (φ.symm (φ q))).mdifferentiableAt (by simp)
    have hcomp : mfderiv IE 𝓘(ℝ, ℝ) (π ∘ φ.symm) (φ q) =
        (mfderiv IE 𝓘(ℝ, ℝ) π (φ.symm (φ q))).comp (mfderiv IE IE φ.symm (φ q)) :=
      mfderiv_comp (φ q) hπ_md hφsymm_md
    have hev : (π ∘ φ.symm) =ᶠ[𝓝 (φ q)] Prod.fst := by
      filter_upwards [φ.open_target.mem_nhds hq_tgt] with z hz
      simp only [Function.comp_apply]
      rw [← hφ_eq (φ.symm z) (φ.map_target hz), φ.right_inv hz]
    have hfst_mf : mfderiv IE 𝓘(ℝ, ℝ) (π ∘ φ.symm) (φ q) =
        mfderiv IE 𝓘(ℝ, ℝ) Prod.fst (φ q) :=
      hev.mfderiv_eq
    have hfst_eval : mfderiv IE 𝓘(ℝ, ℝ) Prod.fst (φ q) v₀ = (1 : ℝ) := by
      have hfd : HasMFDerivAt IE 𝓘(ℝ, ℝ) Prod.fst (φ q) (ContinuousLinearMap.fst ℝ ℝ (ComplexCoordinates 2)) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ComplexCoordinates 2) (p := φ q)).hasMFDerivAt
      rw [hfd.mfderiv]
      rfl
    have heval : mfderiv IE 𝓘(ℝ, ℝ) (π ∘ φ.symm) (φ q) v₀ =
        mfderiv IE 𝓘(ℝ, ℝ) π (φ.symm (φ q)) (s_loc q) :=
      congr_arg (fun L => L v₀) hcomp
    have hq_inv : φ.symm (φ q) = q := φ.left_inv hq
    rw [hq_inv] at heval
    rw [← heval, hfst_mf]
    exact hfst_eval
  refine ⟨?_, hlift⟩
  intro q₀ hq₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := extChartAt IE q₀
  have hq₀_src : q₀ ∈ (chartAt V q₀).source := mem_chart_source V q₀
  have hsq₀_src : (⟨q₀, s_loc q₀⟩ : TangentBundle IE E) ∈
      (chartAt (ModelProd V V) (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)).source :=
    mem_chart_source _ _
  have hU_open : IsOpen (e.source ∩ φ.source) :=
    (isOpen_extChartAt_source q₀).inter φ.open_source
  have hq₀U : q₀ ∈ e.source ∩ φ.source := ⟨mem_extChartAt_source q₀, hq₀⟩
  have hW_open : IsOpen (e.target ∩ e.symm ⁻¹' φ.source) :=
    (continuousOn_extChartAt_symm q₀).isOpen_inter_preimage (isOpen_extChartAt_target q₀) φ.open_source
  have hq₀W : e q₀ ∈ e.target ∩ e.symm ⁻¹' φ.source := by
    refine ⟨mem_extChartAt_target q₀, ?_⟩
    simpa [e.left_inv (mem_extChartAt_source q₀)] using hq₀
  have htr1 : ContDiffAt ℝ ∞ (e ∘ φ.symm) (φ q₀) := by
    have h1 : ContMDiffAt IE IE ∞ φ.symm (φ q₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas hφ_mem (φ.map_source hq₀)
    have h2 : ContMDiffAt IE IE ∞ e (φ.symm (φ q₀)) := by
      rw [φ.left_inv hq₀]
      exact contMDiffAt_extChartAt
    have h3 : ContMDiffAt IE IE ∞ (e ∘ φ.symm) (φ q₀) := h2.comp (φ q₀) h1
    exact h3.contDiffAt
  have htr2 : ContDiffAt ℝ ∞ (φ ∘ e.symm) (e q₀) := by
    have h1 : ContMDiffAt IE IE ∞ e.symm (e q₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q₀)
        ((chartAt V q₀).map_source (mem_chart_source V q₀))
    have h2 : ContMDiffAt IE IE ∞ φ (e.symm (e q₀)) := by
      rw [e.left_inv (mem_extChartAt_source q₀)]
      exact contMDiffAt_of_mem_maximalAtlas hφ_mem hq₀
    have h3 : ContMDiffAt IE IE ∞ (φ ∘ e.symm) (e q₀) := h2.comp (e q₀) h1
    exact h3.contDiffAt
  have hderiv_cd : ContDiffAt ℝ ∞ (fun w : V => fderiv ℝ (e ∘ φ.symm) w v₀) (φ q₀) := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (e ∘ φ.symm)) (φ q₀) :=
      htr1.fderiv_right (m := ∞) (by simp)
    exact ((ContinuousLinearMap.apply ℝ V v₀).contDiff.contDiffAt).comp (φ q₀) hfd
  have hcomp_cd : ContDiffAt ℝ ∞ (fun z : V => fderiv ℝ (e ∘ φ.symm) (φ (e.symm z)) v₀) (e q₀) := by
    have hval : (φ ∘ e.symm) (e q₀) = φ q₀ := by
      simp [e.left_inv (mem_extChartAt_source q₀)]
    exact (hval ▸ hderiv_cd).comp (e q₀) htr2
  have hsec_eq : ∀ z ∈ e.target ∩ e.symm ⁻¹' φ.source,
      (extChartAt IE.tangent (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)
        (⟨e.symm z, s_loc (e.symm z)⟩ : TangentBundle IE E)) =
      (z, fderiv ℝ (e ∘ φ.symm) (φ (e.symm z)) v₀) := by
    intro z hz
    have hx_e : e.symm z ∈ e.source := e.map_target hz.1
    have hx_φ : e.symm z ∈ φ.source := hz.2
    let x : E := e.symm z
    have hx_self : x ∈ (extChartAt IE x).source := mem_extChartAt_source x
    refine Prod.ext (e.right_inv hz.1) ?_
    change tangentCoordChange IE x q₀ x (s_loc x) = fderiv ℝ (e ∘ φ.symm) (φ x) v₀
    have hφs_md : MDifferentiableAt IE IE φ.symm (φ x) :=
      (contMDiffAt_symm_of_mem_maximalAtlas hφ_mem (φ.map_source hx_φ)).mdifferentiableAt (by simp)
    have hx_e_chart : x ∈ (chartAt V q₀).source := by
      rw [← extChartAt_source IE q₀]
      exact hx_e
    have he_md : MDifferentiableAt IE IE e x :=
      (contMDiffAt_extChartAt' (I := IE) (n := ∞) hx_e_chart).mdifferentiableAt (by simp)
    have he_mf : mfderiv IE IE e x = tangentCoordChange IE x q₀ x := by
      have hfd : HasFDerivWithinAt (e ∘ (extChartAt IE x).symm)
          (tangentCoordChange IE x q₀ x) (Set.range IE) (extChartAt IE x x) :=
        hasFDerivWithinAt_tangentCoordChange (I := IE) (x := x) (y := q₀) (z := x) ⟨hx_self, hx_e⟩
      have hmf : HasMFDerivAt IE IE e x (tangentCoordChange IE x q₀ x) :=
        ⟨continuousAt_extChartAt' hx_e, hfd⟩
      exact hmf.mfderiv
    have hcomp_mf : mfderiv IE IE (e ∘ φ.symm) (φ x) =
        (mfderiv IE IE e (φ.symm (φ x))).comp (mfderiv IE IE φ.symm (φ x)) :=
      mfderiv_comp (φ x) (by rw [φ.left_inv hx_φ]; exact he_md) hφs_md
    have heval : mfderiv IE IE (e ∘ φ.symm) (φ x) v₀ =
        mfderiv IE IE e (φ.symm (φ x)) (s_loc x) :=
      congr_arg (fun L => L v₀) hcomp_mf
    have hfx : φ.symm (φ x) = x := φ.left_inv hx_φ
    rw [hfx] at heval
    have heval3 : mfderiv IE IE e x (s_loc x) = tangentCoordChange IE x q₀ x (s_loc x) :=
      congr_arg (fun L => L (s_loc x)) he_mf
    rw [← heval3, ← heval, mfderiv_eq_fderiv]
    rfl
  have hchart_cd : ContDiffAt ℝ ∞
      (extChartAt IE.tangent (⟨q₀, s_loc q₀⟩ : TangentBundle IE E) ∘
        (fun q => (⟨q, s_loc q⟩ : TangentBundle IE E)) ∘ e.symm) (e q₀) := by
    have hpair : ContDiffAt ℝ ∞
        (fun z : V => (z, fderiv ℝ (e ∘ φ.symm) (φ (e.symm z)) v₀)) (e q₀) :=
      contDiffAt_id.prodMk hcomp_cd
    refine hpair.congr_of_eventuallyEq ?_
    filter_upwards [hW_open.mem_nhds hq₀W] with z hz
    exact hsec_eq z hz
  have hcont_at : ContinuousAt (fun q => (⟨q, s_loc q⟩ : TangentBundle IE E)) q₀ := by
    let eT := extChartAt IE.tangent (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)
    have hpt_eq : (e q₀, fderiv ℝ (e ∘ φ.symm) (φ q₀) v₀) =
        eT (⟨q₀, s_loc q₀⟩ : TangentBundle IE E) := by
      have h := hsec_eq (e q₀) hq₀W
      rw [e.left_inv (mem_extChartAt_source q₀)] at h
      exact h.symm
    have hpt : (e q₀, fderiv ℝ (e ∘ φ.symm) (φ q₀) v₀) ∈ eT.target := by
      rw [hpt_eq]
      exact mem_extChartAt_target (I := IE.tangent) (⟨q₀, s_loc q₀⟩ : TangentBundle IE E)
    have h1 : ContinuousAt (fun q => eT.symm (e q, fderiv ℝ (e ∘ φ.symm) (φ q) v₀)) q₀ := by
      have hsymm_c : ContinuousAt eT.symm (e q₀, fderiv ℝ (e ∘ φ.symm) (φ q₀) v₀) :=
        continuousAt_extChartAt_symm'' hpt
      have hsnd_c : ContinuousAt (fun q => fderiv ℝ (e ∘ φ.symm) (φ q) v₀) q₀ :=
        ContinuousAt.comp (g := fun w : V => fderiv ℝ (e ∘ φ.symm) w v₀) (f := φ)
          hderiv_cd.continuousAt (φ.continuousOn.continuousAt (φ.open_source.mem_nhds hq₀))
      have hpair_c : ContinuousAt (fun q => (e q, fderiv ℝ (e ∘ φ.symm) (φ q) v₀)) q₀ :=
        (continuousAt_extChartAt q₀).prodMk hsnd_c
      exact ContinuousAt.comp (g := eT.symm)
        (f := fun q => (e q, fderiv ℝ (e ∘ φ.symm) (φ q) v₀)) hsymm_c hpair_c
    refine h1.congr ?_
    filter_upwards [hU_open.mem_nhds hq₀U] with q hq
    have hqW : e q ∈ e.target ∩ e.symm ⁻¹' φ.source := by
      refine ⟨e.map_source hq.1, ?_⟩
      simpa [e.left_inv hq.1] using hq.2
    have heq := hsec_eq (e q) hqW
    rw [e.left_inv hq.1] at heq
    rw [← heq]
    have hmemT : (⟨q, s_loc q⟩ : TangentBundle IE E) ∈ eT.source := by
      rw [extChartAt_source]
      have hq_chart : q ∈ (chartAt V q₀).source := by
        rw [← extChartAt_source IE q₀]
        exact hq.1
      simpa [TangentBundle.chartAt, FiberBundle.chartedSpace_chartAt] using hq_chart
    exact eT.left_inv hmemT
  rw [contMDiffAt_iff_of_mem_source hq₀_src hsq₀_src]
  refine ⟨hcont_at, ?_⟩
  have hrange : Set.range IE = Set.univ := Set.range_id
  rw [hrange, contDiffWithinAt_univ]
  exact hchart_cd

lemma solution_aux : OMA.R_mo_373510_R1_H2_R1_H1_R1.H1 := by
  intro E hTop hT2 hSC hChart hMan π hproper hsub
  let IE := 𝓘(ℝ, ℝ × ComplexCoordinates 2)
  have : LocallyCompactSpace E := ChartedSpace.locallyCompactSpace (ℝ × ComplexCoordinates 2) E
  have : SigmaCompactSpace E := inferInstance
  have hπ : ContMDiff IE 𝓘(ℝ, ℝ) ∞ π := contMDiff_proj_of_submersion hsub
  let t : (p : E) → Set (TangentSpace IE p) :=
    fun p => {v : TangentSpace IE p | mfderiv IE 𝓘(ℝ, ℝ) π p v = 1}
  have ht_conv : ∀ p : E, Convex ℝ (t p) := by
    intro p v₁ hv₁ v₂ hv₂ a b _ _ hab
    show mfderiv IE 𝓘(ℝ, ℝ) π p (a • v₁ + b • v₂) = 1
    rw [map_add, map_smul, map_smul, hv₁, hv₂]
    have h1 : a • (1 : ℝ) + b • (1 : ℝ) = a + b := by simp
    exact h1.trans hab
  have hloc : ∀ p₀ : E, ∃ U ∈ 𝓝 p₀, ∃ s_loc : (p : E) → TangentSpace IE p,
      ContMDiffOn IE IE.tangent ∞ (fun p => (⟨p, s_loc p⟩ : TangentBundle IE E)) U ∧
      ∀ q ∈ U, s_loc q ∈ t q := by
    intro p₀
    obtain ⟨φ, hφ_mem, hp₀_src, hφ_eq⟩ := hsub p₀
    obtain ⟨hcmd, hlift⟩ := local_horizontal_lift hπ hφ_mem hφ_eq
    exact ⟨φ.source, φ.open_source.mem_nhds hp₀_src, _, hcmd, hlift⟩
  obtain ⟨v_sec, hv_mem⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := IE) (F_fiber := ℝ × ComplexCoordinates 2) (V := TangentSpace IE)
    (n := (⊤ : ℕ∞)) t ht_conv hloc
  have hdisj : Disjoint (Set.Ioo (-2 : ℝ) 3)ᶜ (Set.Icc (-1 : ℝ) 2) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx1 ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := (⊤ : ℕ∞)) isOpen_Ioo.isClosed_compl isClosed_Icc hdisj
  let f : E → ℝ := fun p => χ (π p)
  have hf_cmd : ContMDiff IE 𝓘(ℝ, ℝ) ∞ f := χ.contMDiff.comp hπ
  let w : (p : E) → TangentSpace IE p := fun p => f p • v_sec p
  let K : Set E := π ⁻¹' Set.Icc (-2 : ℝ) 3
  refine ⟨w, K, ?_, hproper.isCompact_preimage isCompact_Icc, ?_, ?_⟩
  · exact hf_cmd.smul_section v_sec.contMDiff
  · intro p hpK
    have hnot : π p ∉ Set.Ioo (-2 : ℝ) 3 := fun hioo =>
      hpK ⟨le_of_lt hioo.1, le_of_lt hioo.2⟩
    have hf0 : f p = 0 := hχ0 hnot
    simp [w, hf0]
  · intro p hp
    have hmem : π p ∈ Set.Icc (-1 : ℝ) 2 := ⟨le_of_lt hp.1, le_of_lt hp.2⟩
    have hf1 : f p = 1 := hχ1 hmem
    simp only [w, hf1, one_smul]
    exact hv_mem p

end OMA.P_mo_373510_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_373510_R1_H2_R1_H1_R1_H1.solution_aux
