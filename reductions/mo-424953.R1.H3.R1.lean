import OMAReductions.R_mo_424953_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped Manifold ContDiff

namespace OMA.R_mo_424953_R1_H3_R1

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Classification of connected compact topological 1-manifolds. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E 1) M], Nonempty (M ≃ₜ Circle)

/-- Smoothability of connected compact topological 2-manifolds. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E 2) M],
    ∃ smoothCharts : ChartedSpace (E 2) M,
      letI : ChartedSpace (E 2) M := smoothCharts
      IsManifold 𝓘(ℝ, E 2) ∞ M

/-- Smooth immersion of connected closed smooth surfaces into 3-space. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M],
    ∃ g : M → E 3,
      ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) ∞ g ∧
        ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) g x)

section

private lemma exists_complement_vector {n : ℕ} (L₀ : E n →L[ℝ] E (n + 1)) :
    ∃ v : E (n + 1), v ∉ LinearMap.range L₀.toLinearMap := by
  by_contra h
  push Not at h
  have htop : LinearMap.range L₀.toLinearMap = ⊤ := by
    ext y
    exact ⟨fun _ => trivial, fun _ => h y⟩
  have h1 : Module.finrank ℝ (LinearMap.range L₀.toLinearMap) = n + 1 := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have h2 : Module.finrank ℝ (LinearMap.range L₀.toLinearMap) ≤ Module.finrank ℝ (E n) :=
    LinearMap.finrank_range_le L₀.toLinearMap
  rw [finrank_euclideanSpace_fin] at h2
  omega

private noncomputable def extendLinearEquiv {n : ℕ} (L₀ : E n →L[ℝ] E (n + 1))
    (hL₀ : Function.Injective L₀) (v : E (n + 1))
    (hv : v ∉ LinearMap.range L₀.toLinearMap) : (E n × ℝ) ≃L[ℝ] E (n + 1) := by
  let L : (E n × ℝ) →L[ℝ] E (n + 1) :=
    L₀.comp (ContinuousLinearMap.fst ℝ (E n) ℝ) +
      (ContinuousLinearMap.snd ℝ (E n) ℝ).smulRight v
  have hL_inj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ h
    have heq : L₀ u + t • v = 0 := h
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at heq
      have hu : u = 0 := hL₀ (heq.trans (map_zero L₀).symm)
      exact Prod.ext hu rfl
    · exfalso
      apply hv
      refine ⟨(-t⁻¹) • u, ?_⟩
      change L₀ ((-t⁻¹) • u) = v
      rw [map_smul]
      have h1 : t • v = -L₀ u := eq_neg_of_add_eq_zero_right heq
      calc (-t⁻¹) • L₀ u = t⁻¹ • (-L₀ u) := by rw [neg_smul, smul_neg]
        _ = t⁻¹ • (t • v) := by rw [← h1]
        _ = (t⁻¹ * t) • v := by rw [smul_smul]
        _ = v := by rw [inv_mul_cancel₀ ht, one_smul]
  have hfin : Module.finrank ℝ (E n × ℝ) = Module.finrank ℝ (E (n + 1)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self]
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩
  exact (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv

private def unitToCLE {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : (V →L[ℝ] V)ˣ) : V ≃L[ℝ] V where
  toLinearEquiv :=
    { toFun := (u : V →L[ℝ] V)
      invFun := (↑u⁻¹ : V →L[ℝ] V)
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => by
        have h : (↑u⁻¹ : V →L[ℝ] V) * (u : V →L[ℝ] V) = 1 := u.inv_mul
        exact congrArg (fun f : V →L[ℝ] V => f x) h
      right_inv := fun x => by
        have h : (u : V →L[ℝ] V) * (↑u⁻¹ : V →L[ℝ] V) = 1 := u.mul_inv
        exact congrArg (fun f : V →L[ℝ] V => f x) h }
  continuous_toFun := (u : V →L[ℝ] V).continuous
  continuous_invFun := (↑u⁻¹ : V →L[ℝ] V).continuous

private lemma mem_maximalAtlas_self_of_contDiffOn {n : ℕ}
    (e : OpenPartialHomeomorph (E n) (E n))
    (h1 : ContDiffOn ℝ ∞ e e.source)
    (h2 : ContDiffOn ℝ ∞ e.symm e.target) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ (E n) := by
  rw [IsManifold.mem_maximalAtlas_iff]
  intro e' he'
  rw [chartedSpaceSelf_atlas] at he'
  subst he'
  constructor
  · rw [OpenPartialHomeomorph.trans_refl, contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h2
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h1
  · rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans,
      contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h1
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using h2

private theorem isImmersionOfComplement_of_injective_mfderiv {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {g : M → E (n + 1)}
    (hg : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g)
    (hinj : ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) g x)) :
    Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g := by
  intro x
  let φ := chartAt (E n) x
  have hxφ : x ∈ φ.source := mem_chart_source (E n) x
  let u₀ : E n := φ x
  have hu₀ : u₀ ∈ φ.target := φ.map_source hxφ
  let f : E n → E (n + 1) := g ∘ φ.symm
  have hf_on : ContDiffOn ℝ ∞ f φ.target := by
    intro u hu
    have h1 := (contMDiffAt_iff_of_mem_source (φ.map_target hu)
      (mem_chart_source (E (n + 1)) (g (φ.symm u)))).mp (hg (φ.symm u))
    have h2 := h1.2
    simp only [extChartAt, chartAt_self_eq, mfld_simps] at h2
    have h3 : ContDiffWithinAt ℝ ∞ f univ u := by
      change ContDiffWithinAt ℝ ∞ f univ (φ (φ.symm u)) at h2
      rwa [φ.right_inv hu] at h2
    exact (h3.contDiffAt Filter.univ_mem).contDiffWithinAt
  have hf_at : ContDiffAt ℝ ∞ f u₀ := hf_on.contDiffAt (φ.open_target.mem_nhds hu₀)
  have hmfderiv : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) g x = fderiv ℝ f u₀ := by
    have hhas : HasMFDerivAt 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) g x (fderiv ℝ f u₀) := by
      refine ⟨(hg x).continuousAt, ?_⟩
      have hfd : HasFDerivWithinAt f (fderiv ℝ f u₀) univ u₀ :=
        (hf_at.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
      exact hfd
    exact hhas.mfderiv
  let L₀ : E n →L[ℝ] E (n + 1) := fderiv ℝ f u₀
  have hL₀_inj : Function.Injective L₀ := by
    show Function.Injective (fderiv ℝ f u₀)
    rw [← hmfderiv]
    exact hinj x
  have hf_deriv : HasFDerivAt f L₀ u₀ := (hf_at.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨v, hv⟩ := exists_complement_vector L₀
  let eL : (E n × ℝ) ≃L[ℝ] E (n + 1) := extendLinearEquiv L₀ hL₀_inj v hv
  let Φ : E n × ℝ → E (n + 1) := fun p => f p.1 + p.2 • v
  have hΦ_on : ContDiffOn ℝ ∞ Φ (φ.target ×ˢ univ) := by
    exact (hf_on.comp contDiffOn_fst (fun p hp => hp.1)).add
      (contDiffOn_snd.smul contDiffOn_const)
  have hΦ_at : ContDiffAt ℝ ∞ Φ (u₀, 0) :=
    hΦ_on.contDiffAt ((φ.open_target.prod isOpen_univ).mem_nhds ⟨hu₀, trivial⟩)
  have hΦ_deriv : HasFDerivAt Φ (eL : (E n × ℝ) →L[ℝ] E (n + 1)) (u₀, 0) := by
    have h1 := (hf_deriv.comp (u₀, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := E n) (F := ℝ))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := E n) (F := ℝ) (p := (u₀, (0 : ℝ)))).smul_const v)
    have heq : (eL : (E n × ℝ) →L[ℝ] E (n + 1)) =
        L₀.comp (ContinuousLinearMap.fst ℝ (E n) ℝ) +
          (ContinuousLinearMap.snd ℝ (E n) ℝ).smulRight v :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [heq]
    exact h1
  let ψ := hΦ_at.toOpenPartialHomeomorph Φ hΦ_deriv (by simp)
  have hψ_mem : (u₀, (0 : ℝ)) ∈ ψ.source :=
    hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_deriv (by simp)
  let T : E n × ℝ → (E n × ℝ) →L[ℝ] (E n × ℝ) :=
    fun p => (eL.symm : E (n + 1) →L[ℝ] E n × ℝ).comp (fderiv ℝ Φ p)
  have hT_cont : ContinuousOn T (φ.target ×ˢ univ) := by
    have hfd_cont : ContinuousOn (fderiv ℝ Φ) (φ.target ×ˢ univ) := by
      have h1 : ContDiffOn ℝ 1 Φ (φ.target ×ˢ univ) := hΦ_on.of_le (by simp)
      have h2 := h1.continuousOn_fderivWithin (φ.open_target.prod isOpen_univ).uniqueDiffOn le_rfl
      refine h2.congr fun p hp => ?_
      exact (fderivWithin_of_isOpen (φ.open_target.prod isOpen_univ) hp).symm
    exact ((ContinuousLinearMap.compL ℝ (E n × ℝ) (E (n + 1)) (E n × ℝ)
      (eL.symm : E (n + 1) →L[ℝ] E n × ℝ)).continuous).comp_continuousOn hfd_cont
  let S : Set (E n × ℝ) :=
    (ψ.source ∩ (φ.target ×ˢ univ)) ∩
      (fun p => ‖(1 : (E n × ℝ) →L[ℝ] (E n × ℝ)) - T p‖) ⁻¹' Iio 1
  have hS_open : IsOpen S := by
    have hopen1 : IsOpen (ψ.source ∩ (φ.target ×ˢ univ)) :=
      ψ.open_source.inter (φ.open_target.prod isOpen_univ)
    have hsub : ψ.source ∩ (φ.target ×ˢ univ) ⊆ φ.target ×ˢ univ := inter_subset_right
    have hcont_norm : ContinuousOn (fun p => ‖(1 : (E n × ℝ) →L[ℝ] (E n × ℝ)) - T p‖)
        (ψ.source ∩ (φ.target ×ˢ univ)) :=
      (continuousOn_const.sub (hT_cont.mono hsub)).norm
    exact hcont_norm.isOpen_inter_preimage hopen1 isOpen_Iio
  have hS_mem : (u₀, (0 : ℝ)) ∈ S := by
    refine ⟨⟨hψ_mem, ⟨hu₀, trivial⟩⟩, ?_⟩
    change ‖(1 : (E n × ℝ) →L[ℝ] (E n × ℝ)) - T (u₀, 0)‖ < 1
    have hTu : T (u₀, 0) = 1 :=
      ContinuousLinearMap.ext fun p => by simp [T, hΦ_deriv.fderiv]
    rw [hTu, sub_self, norm_zero]
    exact zero_lt_one
  let ψ' := ψ.restr S
  have hψ'_source : ψ'.source = S := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hS_open]
    exact inter_eq_right.mpr (fun p hp => hp.1.1)
  have hψ'_coe : (ψ' : E n × ℝ → E (n + 1)) = Φ := rfl
  have hψ'_symm_on : ContDiffOn ℝ ∞ ψ'.symm ψ'.target := by
    intro y hy
    have hys : ψ'.symm y ∈ ψ'.source := ψ'.map_target hy
    rw [hψ'_source] at hys
    have hp_open : ψ'.symm y ∈ φ.target ×ˢ univ := hys.1.2
    have hp_smooth : ContDiffAt ℝ ∞ Φ (ψ'.symm y) :=
      hΦ_on.contDiffAt ((φ.open_target.prod isOpen_univ).mem_nhds hp_open)
    have hp_unit : ‖(1 : (E n × ℝ) →L[ℝ] (E n × ℝ)) - T (ψ'.symm y)‖ < 1 := hys.2
    let uUnit := Units.oneSub ((1 : (E n × ℝ) →L[ℝ] (E n × ℝ)) - T (ψ'.symm y)) hp_unit
    let eTp : (E n × ℝ) ≃L[ℝ] (E n × ℝ) := unitToCLE uUnit
    let eDeriv : (E n × ℝ) ≃L[ℝ] E (n + 1) := eTp.trans eL
    have heDeriv : (eDeriv : (E n × ℝ) →L[ℝ] E (n + 1)) = fderiv ℝ Φ (ψ'.symm y) :=
      ContinuousLinearMap.ext fun p => by
        change eL (uUnit.val p) = fderiv ℝ Φ (ψ'.symm y) p
        have huval : (uUnit : (E n × ℝ) →L[ℝ] (E n × ℝ)) = T (ψ'.symm y) := by
          simp [uUnit, Units.val_oneSub]
        rw [huval]
        simp [T]
    have hp_has : HasFDerivAt ψ' (eDeriv : (E n × ℝ) →L[ℝ] E (n + 1)) (ψ'.symm y) := by
      rw [hψ'_coe, heDeriv]
      exact (hp_smooth.differentiableAt (by simp)).hasFDerivAt
    exact (ψ'.contDiffAt_symm hy hp_has hp_smooth).contDiffWithinAt
  let codChart : OpenPartialHomeomorph (E (n + 1)) (E (n + 1)) :=
    ψ'.symm.trans eL.toHomeomorph.toOpenPartialHomeomorph
  have hcod_mem : codChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E (n + 1)) ∞ (E (n + 1)) := by
    apply mem_maximalAtlas_self_of_contDiffOn
    · intro y hy
      have hy' : y ∈ ψ'.target := hy.1
      exact (eL.contDiff.contDiffAt.comp y
        ((hψ'_symm_on y hy').contDiffAt (ψ'.open_target.mem_nhds hy'))).contDiffWithinAt
    · intro z hz
      have hz' : eL.symm z ∈ ψ'.source := hz.2
      rw [hψ'_source] at hz'
      have h1 : ContDiffAt ℝ ∞ Φ (eL.symm z) :=
        hΦ_on.contDiffAt ((φ.open_target.prod isOpen_univ).mem_nhds hz'.1.2)
      have h2 : ContDiffAt ℝ ∞ (fun w => Φ (eL.symm w)) z :=
        h1.comp z eL.symm.contDiff.contDiffAt
      exact h2.contDiffWithinAt
  let U₀ : Set (E n) := φ.target ∩ (fun u : E n => (u, (0 : ℝ))) ⁻¹' S
  have hU₀_open : IsOpen U₀ :=
    φ.open_target.inter (hS_open.preimage (continuous_id.prodMk continuous_const))
  have hu₀_U₀ : u₀ ∈ U₀ := ⟨hu₀, hS_mem⟩
  let V₀ : Set M := φ.source ∩ φ ⁻¹' U₀
  have hV₀_open : IsOpen V₀ :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hU₀_open
  let domChart : OpenPartialHomeomorph M (E n) := φ.restr V₀
  have hdom_source : domChart.source = V₀ := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hV₀_open]
    exact inter_eq_right.mpr inter_subset_left
  have hdom_target : domChart.target = U₀ := by
    ext u
    simp only [domChart, OpenPartialHomeomorph.restr_target, hV₀_open.interior_eq]
    constructor
    · rintro ⟨hu, _, hmem⟩
      simpa [φ.right_inv hu] using hmem
    · intro hu
      have huφ : u ∈ φ.target := hu.1
      exact ⟨huφ, φ.map_target huφ, by simpa [φ.right_inv huφ] using hu⟩
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M := by
    rw [IsManifold.mem_maximalAtlas_iff]
    exact restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, E n))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E n)) (n := ∞) x) hV₀_open
  have hx_dom : x ∈ domChart.source := by
    rw [hdom_source]
    exact ⟨hxφ, hu₀_U₀⟩
  have hgx_cod : g x ∈ codChart.source := by
    refine ⟨?_, trivial⟩
    change g x ∈ ψ'.target
    have hfx : g x = ψ' (u₀, 0) := by
      change g x = f u₀ + (0 : ℝ) • v
      simp [f, u₀, φ.left_inv hxφ]
    rw [hfx]
    exact ψ'.map_source (by rw [hψ'_source]; exact hS_mem)
  have hsrc : domChart.source ⊆ g ⁻¹' codChart.source := by
    intro y hy
    rw [hdom_source] at hy
    refine ⟨?_, trivial⟩
    change g y ∈ ψ'.target
    have hgy : g y = ψ' (φ y, 0) := by
      change g y = f (φ y) + (0 : ℝ) • v
      simp [f, φ.left_inv hy.1]
    rw [hgy]
    exact ψ'.map_source (by rw [hψ'_source]; exact hy.2.2)
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts eL domChart codChart
    hx_dom hgx_cod hdom_mem hcod_mem hsrc ?_
  intro u hu
  simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
    preimage_id_eq, id_eq, hdom_target] at hu
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, id_eq]
  change eL (ψ'.symm (g (φ.symm u))) = eL (u, 0)
  have hgu : g (φ.symm u) = ψ' (u, 0) := by
    change f u = f u + (0 : ℝ) • v
    simp
  rw [hgu, ψ'.left_inv (by rw [hψ'_source]; exact hu.1.2)]

private noncomputable def complexToE2 : ℂ ≃L[ℝ] E 2 :=
  Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv)

private def circleToSphere : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨z.1, mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)⟩
  invFun z := ⟨z.1, by simp [Submonoid.unitSphere]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk (fun z => mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z))
  continuous_invFun := continuous_subtype_val.subtype_mk (fun z => by simp [Submonoid.unitSphere])

private theorem sphere_smooth_immersion :
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
    ∃ (_ : IsManifold 𝓘(ℝ, E 1) ∞ (Metric.sphere (0 : ℂ) 1)),
      ∃ g : Metric.sphere (0 : ℂ) 1 → E 2,
        Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E 1) 𝓘(ℝ, E 2) ∞ g := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have hMan : IsManifold 𝓘(ℝ, E 1) ∞ (Metric.sphere (0 : ℂ) 1) :=
    IsManifold.of_le (n := ω) (by simp)
  let g : Metric.sphere (0 : ℂ) 1 → E 2 := fun z => complexToE2 (z : ℂ)
  have hcoe_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) :=
    contMDiff_coe_sphere (n := 1)
  refine ⟨hMan, g, isImmersionOfComplement_of_injective_mfderiv ?_ ?_⟩
  · exact (complexToE2.contDiff.contMDiff (n := ∞)).comp hcoe_smooth
  · intro z
    have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z :=
      (hcoe_smooth z).mdifferentiableAt (by simp)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E 2) (complexToE2 : ℂ → E 2) (z : ℂ) :=
      (complexToE2.contDiff.contMDiff (n := ∞) (z : ℂ)).mdifferentiableAt (by simp)
    have hcomp : mfderiv (𝓡 1) 𝓘(ℝ, E 2) g z =
        (complexToE2 : ℂ →L[ℝ] E 2).comp
          (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z) := by
      have h2 := mfderiv_comp z h1 hcoe
      have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E 2) (complexToE2 : ℂ → E 2) (z : ℂ) =
          (complexToE2 : ℂ →L[ℝ] E 2) := by
        rw [mfderiv_eq_fderiv]
        exact complexToE2.hasFDerivAt.fderiv
      rw [h3] at h2
      exact h2
    rw [hcomp]
    exact complexToE2.injective.comp (injective_mvfderiv_subtypeVal_sphere (n := 1) z)

private noncomputable def pullbackChartedSpace {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (E n) N]
    (e : M ≃ₜ N) : ChartedSpace (E n) M where
  atlas := (fun φ : OpenPartialHomeomorph N (E n) => e.toOpenPartialHomeomorph.trans φ) ''
    atlas (E n) N
  chartAt x := e.toOpenPartialHomeomorph.trans (chartAt (E n) (e x))
  mem_chart_source x := by simp [mem_chart_source]
  chart_mem_atlas x := ⟨chartAt (E n) (e x), chart_mem_atlas _ _, rfl⟩

private lemma pullback_trans_eq {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (φ₁ φ₂ : OpenPartialHomeomorph N (E n)) :
    ((e.toOpenPartialHomeomorph.trans φ₁).symm.trans (e.toOpenPartialHomeomorph.trans φ₂)) =
      φ₁.symm.trans φ₂ := by
  apply OpenPartialHomeomorph.ext
  · intro u; simp
  · intro u; simp
  · ext u; simp

private theorem pullback_smooth_immersion {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (E n) N]
    [IsManifold 𝓘(ℝ, E n) ∞ N]
    (e : M ≃ₜ N) {g : N → E (n + 1)}
    (hg : Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g) :
    ∃ smoothCharts : ChartedSpace (E n) M,
      letI : ChartedSpace (E n) M := smoothCharts
      ∃ (_ : IsManifold 𝓘(ℝ, E n) ∞ M), ∃ g' : M → E (n + 1),
        Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g' := by
  let : ChartedSpace (E n) M := pullbackChartedSpace e
  have hMan : IsManifold 𝓘(ℝ, E n) ∞ M := by
    refine { compatible := ?_ }
    rintro _ _ ⟨φ₁, hφ₁, rfl⟩ ⟨φ₂, hφ₂, rfl⟩
    rw [pullback_trans_eq]
    exact HasGroupoid.compatible hφ₁ hφ₂
  refine ⟨pullbackChartedSpace e, hMan, g ∘ e, ?_⟩
  intro x
  let hx := hg (e x)
  let domChart := e.toOpenPartialHomeomorph.trans hx.domChart
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M := by
    rw [IsManifold.mem_maximalAtlas_iff]
    rintro _ ⟨φ, hφ, rfl⟩
    constructor
    · rw [pullback_trans_eq]
      exact IsManifold.compatible_of_mem_maximalAtlas
        hx.domChart_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E n)) (n := ∞) hφ)
    · rw [pullback_trans_eq]
      exact IsManifold.compatible_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E n)) (n := ∞) hφ)
        hx.domChart_mem_maximalAtlas
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts hx.equiv domChart hx.codChart
    (by simp [domChart, hx.mem_domChart_source])
    hx.mem_codChart_source
    hdom_mem
    hx.codChart_mem_maximalAtlas
    (fun y hy => hx.source_subset_preimage_source hy.2) ?_
  intro u hu
  have hu' : u ∈ (hx.domChart.extend 𝓘(ℝ, E n)).target := by
    simpa [domChart, OpenPartialHomeomorph.extend_target] using hu
  have hwr := hx.writtenInCharts hu'
  simpa [domChart, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    Function.comp_apply] using hwr

private lemma locallyConnectedSpace_of_chartedSpace {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] : LocallyConnectedSpace M := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  let φ := chartAt (E n) x
  have hx : x ∈ φ.source := mem_chart_source (E n) x
  have hnhds : φ.symm ⁻¹' U ∩ φ.target ∈ 𝓝 (φ x) := by
    have h1 : φ.symm ⁻¹' U ∈ 𝓝 (φ x) := by
      have hc : ContinuousAt φ.symm (φ x) :=
        φ.continuousOn_invFun.continuousAt (φ.open_target.mem_nhds (φ.map_source hx))
      exact hc.preimage_mem_nhds (by rwa [φ.left_inv hx])
    exact Filter.inter_mem h1 (φ.open_target.mem_nhds (φ.map_source hx))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨φ.symm '' Metric.ball (φ x) r, ?_, ?_, ?_⟩
  · have hopen : IsOpen (φ.symm '' Metric.ball (φ x) r) :=
      φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball (fun y hy => (hball hy).2)
    exact hopen.mem_nhds ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hx⟩
  · exact (convex_ball (φ x) r).isPreconnected.image _
      (φ.continuousOn_invFun.mono (fun y hy => (hball hy).2))
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).1

open scoped Classical in
private noncomputable def liftChart {n : ℕ} {M : Type*} [TopologicalSpace M]
    {s : Set M} (hs : IsOpen s) (φ : OpenPartialHomeomorph s (E n)) :
    OpenPartialHomeomorph M (E n) where
  toFun x := if hx : x ∈ s then φ ⟨x, hx⟩ else 0
  invFun u := (φ.symm u).val
  source := Subtype.val '' φ.source
  target := φ.target
  map_source' := by
    rintro _ ⟨⟨x, hx⟩, hxs, rfl⟩
    simp only [dif_pos hx]
    exact φ.map_source hxs
  map_target' := by
    intro u hu
    exact ⟨φ.symm u, φ.map_target hu, rfl⟩
  left_inv' := by
    rintro _ ⟨⟨x, hx⟩, hxs, rfl⟩
    simp only [dif_pos hx]
    exact congrArg Subtype.val (φ.left_inv hxs)
  right_inv' := by
    intro u hu
    have hmem : (φ.symm u).val ∈ s := (φ.symm u).property
    simp only [dif_pos hmem]
    exact φ.right_inv hu
  open_source := hs.isOpenEmbedding_subtypeVal.isOpenMap _ φ.open_source
  open_target := φ.open_target
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmem_s (p : Subtype.val '' φ.source) : p.1 ∈ s := by
      rcases p.2 with ⟨⟨x, hx⟩, _, hpeq⟩
      exact hpeq ▸ hx
    have h1 : Continuous (fun p : Subtype.val '' φ.source => (⟨p.1, hmem_s p⟩ : s)) :=
      continuous_subtype_val.subtype_mk _
    have hcont : Continuous (fun p : Subtype.val '' φ.source => φ ⟨p.1, hmem_s p⟩) :=
      φ.continuousOn_toFun.comp_continuous h1 fun p => by
        rcases p.2 with ⟨⟨x, hx⟩, hxs, hpeq⟩
        have hsub : (⟨p.1, hmem_s p⟩ : s) = ⟨x, hx⟩ := Subtype.ext hpeq.symm
        rw [hsub]
        exact hxs
    refine hcont.congr fun p => ?_
    dsimp [Set.domRestrict]
    simp [hmem_s p]
  continuousOn_invFun := continuous_subtype_val.comp_continuousOn φ.continuousOn_invFun

private lemma liftChart_trans_disjoint {n : ℕ} {M : Type*} [TopologicalSpace M]
    {s₁ s₂ : Set M} (hs₁ : IsOpen s₁) (hs₂ : IsOpen s₂) (hdisj : Disjoint s₁ s₂)
    (φ₁ : OpenPartialHomeomorph s₁ (E n)) (φ₂ : OpenPartialHomeomorph s₂ (E n)) :
    ((liftChart hs₁ φ₁).symm.trans (liftChart hs₂ φ₂)).source = ∅ := by
  ext u
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
  intro _ h2
  rcases h2 with ⟨⟨y, hy2⟩, _, hy1⟩
  have h1 : (φ₁.symm u).val ∈ s₁ := (φ₁.symm u).property
  have h2' : (φ₁.symm u).val ∈ s₂ := by
    have : y = (φ₁.symm u).val := hy1
    rwa [← this]
  exact hdisj.le_bot ⟨h1, h2'⟩

open scoped Classical in
private lemma liftChart_trans_same {n : ℕ} {M : Type*} [TopologicalSpace M]
    {s : Set M} (hs : IsOpen s)
    (φ₁ φ₂ : OpenPartialHomeomorph s (E n)) :
    (liftChart hs φ₁).symm.trans (liftChart hs φ₂) = φ₁.symm.trans φ₂ := by
  apply OpenPartialHomeomorph.ext
  · intro u
    change (if h : (φ₁.symm u).val ∈ s then φ₂ ⟨(φ₁.symm u).val, h⟩ else 0) = φ₂ (φ₁.symm u)
    exact dif_pos (φ₁.symm u).property
  · intro u
    change (if h : (φ₂.symm u).val ∈ s then φ₁ ⟨(φ₂.symm u).val, h⟩ else 0) = φ₁ (φ₂.symm u)
    exact dif_pos (φ₂.symm u).property
  · ext u
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, liftChart]
    constructor
    · rintro ⟨hu, ⟨y, hy, heq⟩⟩
      exact ⟨hu, (Subtype.ext heq) ▸ hy⟩
    · rintro ⟨hu, h2⟩
      exact ⟨hu, ⟨φ₁.symm u, h2, rfl⟩⟩

private lemma empty_mem_contDiffGroupoid {n : ℕ}
    (e : OpenPartialHomeomorph (E n) (E n)) (he : e.source = ∅) :
    e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E n) := by
  have ht : e.target = ∅ := by
    ext u
    simp only [mem_empty_iff_false, iff_false]
    intro hu
    have := e.map_target hu
    rw [he] at this
    exact this
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid, he, ht]

private theorem assemble_components {n : ℕ}
    (hconn : ∀ (C : Type) [TopologicalSpace C] [T2Space C]
      [SecondCountableTopology C] [CompactSpace C] [ConnectedSpace C]
      [ChartedSpace (E n) C],
      ∃ smoothCharts : ChartedSpace (E n) C,
        letI : ChartedSpace (E n) C := smoothCharts
        ∃ (_ : IsManifold 𝓘(ℝ, E n) ∞ C), ∃ g : C → E (n + 1),
          Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g)
    (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (E n) M] :
    ∃ smoothCharts : ChartedSpace (E n) M,
      letI : ChartedSpace (E n) M := smoothCharts
      ∃ (_ : IsManifold 𝓘(ℝ, E n) ∞ M), ∃ g : M → E (n + 1),
        Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g := by
  classical
  let : LocallyConnectedSpace M := locallyConnectedSpace_of_chartedSpace (n := n)
  let U : ConnectedComponents M → Set M := fun c => ConnectedComponents.mk ⁻¹' {c}
  have hU_eq (x : M) : U (ConnectedComponents.mk x) = connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  have hU_open (c : ConnectedComponents M) : IsOpen (U c) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hU_eq]
    exact isOpen_connectedComponent
  have hU_closed (c : ConnectedComponents M) : IsClosed (U c) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hU_eq]
    exact isClosed_connectedComponent
  have hU_disj {c₁ c₂ : ConnectedComponents M} (hne : c₁ ≠ c₂) : Disjoint (U c₁) (U c₂) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact hne (h1.symm.trans h2)
  have hcomp_data (c : ConnectedComponents M) :
      ∃ smoothCharts : ChartedSpace (E n) (U c),
        letI : ChartedSpace (E n) (U c) := smoothCharts
        ∃ (_ : IsManifold 𝓘(ℝ, E n) ∞ (U c)), ∃ g : U c → E (n + 1),
          Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ, E n) 𝓘(ℝ, E (n + 1)) ∞ g := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    let : CompactSpace (U (ConnectedComponents.mk x)) :=
      isCompact_iff_compactSpace.mp (hU_closed _).isCompact
    let : ConnectedSpace (U (ConnectedComponents.mk x)) := by
      have hconnSet : IsConnected (U (ConnectedComponents.mk x)) := by
        rw [hU_eq]
        exact isConnected_connectedComponent
      exact isConnected_iff_connectedSpace.mp hconnSet
    let O : TopologicalSpace.Opens M := ⟨U (ConnectedComponents.mk x), hU_open _⟩
    let : ChartedSpace (E n) (U (ConnectedComponents.mk x)) :=
      (inferInstance : ChartedSpace (E n) O)
    exact hconn (U (ConnectedComponents.mk x))
  choose sc hMan gC hgC using hcomp_data
  let globalAtlas : Set (OpenPartialHomeomorph M (E n)) :=
    {e | ∃ (c : ConnectedComponents M) (φ : OpenPartialHomeomorph (U c) (E n)),
      φ ∈ (sc c).atlas ∧ e = liftChart (hU_open c) φ}
  let globalCharts : ChartedSpace (E n) M :=
    { atlas := globalAtlas
      chartAt := fun x =>
        liftChart (hU_open (ConnectedComponents.mk x))
          ((sc (ConnectedComponents.mk x)).chartAt ⟨x, rfl⟩)
      mem_chart_source := fun x =>
        ⟨⟨x, rfl⟩, (sc (ConnectedComponents.mk x)).mem_chart_source ⟨x, rfl⟩, rfl⟩
      chart_mem_atlas := fun x =>
        ⟨ConnectedComponents.mk x, (sc (ConnectedComponents.mk x)).chartAt ⟨x, rfl⟩,
          (sc (ConnectedComponents.mk x)).chart_mem_atlas ⟨x, rfl⟩, rfl⟩ }
  let : ChartedSpace (E n) M := globalCharts
  have hGlobalMan : IsManifold 𝓘(ℝ, E n) ∞ M := by
    refine { compatible := ?_ }
    rintro _ _ ⟨c₁, φ₁, hφ₁, rfl⟩ ⟨c₂, φ₂, hφ₂, rfl⟩
    by_cases hc : c₁ = c₂
    · subst hc
      rw [liftChart_trans_same]
      let := sc c₁
      let := hMan c₁
      exact HasGroupoid.compatible hφ₁ hφ₂
    · exact empty_mem_contDiffGroupoid _ (liftChart_trans_disjoint _ _ (hU_disj hc) φ₁ φ₂)
  let gGlobal : M → E (n + 1) := fun x => gC (ConnectedComponents.mk x) ⟨x, rfl⟩
  have hval : ∀ (c : ConnectedComponents M) (y : U c), gGlobal y.val = gC c y := by
    intro c ⟨y, hy⟩
    change gC (ConnectedComponents.mk y) ⟨y, rfl⟩ = gC c ⟨y, hy⟩
    have hce : ConnectedComponents.mk y = c := hy
    subst hce
    rfl
  refine ⟨globalCharts, hGlobalMan, gGlobal, ?_⟩
  intro x
  let c := ConnectedComponents.mk x
  let := sc c
  let := hMan c
  let hx := hgC c ⟨x, rfl⟩
  let domChart := liftChart (hU_open c) hx.domChart
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M := by
    rw [IsManifold.mem_maximalAtlas_iff]
    rintro _ ⟨c', φ', hφ', rfl⟩
    by_cases hc : c' = c
    · subst hc
      constructor
      · rw [liftChart_trans_same]
        exact IsManifold.compatible_of_mem_maximalAtlas
          hx.domChart_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E n)) (n := ∞) hφ')
      · rw [liftChart_trans_same]
        exact IsManifold.compatible_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E n)) (n := ∞) hφ')
          hx.domChart_mem_maximalAtlas
    · constructor
      · exact empty_mem_contDiffGroupoid _
          (liftChart_trans_disjoint _ _ (hU_disj (Ne.symm hc)) hx.domChart φ')
      · exact empty_mem_contDiffGroupoid _
          (liftChart_trans_disjoint _ _ (hU_disj hc) φ' hx.domChart)
  have hx_dom : x ∈ domChart.source := ⟨⟨x, rfl⟩, hx.mem_domChart_source, rfl⟩
  have hsrc : domChart.source ⊆ gGlobal ⁻¹' hx.codChart.source := by
    rintro _ ⟨y, hys, rfl⟩
    rw [mem_preimage, hval c y]
    exact hx.source_subset_preimage_source hys
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts hx.equiv domChart hx.codChart
    hx_dom hx.mem_codChart_source hdom_mem hx.codChart_mem_maximalAtlas hsrc ?_
  intro u hu
  have hu' : u ∈ (hx.domChart.extend 𝓘(ℝ, E n)).target := by
    simpa [domChart, liftChart, OpenPartialHomeomorph.extend_target] using hu
  have hwr := hx.writtenInCharts hu'
  have hval_u : gGlobal (hx.domChart.symm u).val = gC c (hx.domChart.symm u) :=
    hval c (hx.domChart.symm u)
  change (hx.codChart.extend 𝓘(ℝ, E (n + 1))) (gGlobal (hx.domChart.symm u).val) = hx.equiv (u, 0)
  rw [hval_u]
  simpa [OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_apply] using hwr

end

theorem main : H1 → H2 → H3 → OMA.R_mo_424953_R1.H3 := by
  intro h1 h2 h3 n hn1 hn3 M _ _ _ _ _
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl
  · refine assemble_components (n := 1) (fun C _ _ _ _ _ _ => ?_) M
    obtain ⟨e⟩ := h1 C
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
    obtain ⟨hMan, g, hg⟩ := sphere_smooth_immersion
    exact pullback_smooth_immersion (e.trans circleToSphere) hg
  · refine assemble_components (n := 2) (fun C _ _ _ _ _ _ => ?_) M
    obtain ⟨sc, hMan⟩ := h2 C
    let : ChartedSpace (E 2) C := sc
    obtain ⟨g, hg_smooth, hg_inj⟩ := h3 C
    exact ⟨sc, hMan, g, isImmersionOfComplement_of_injective_mfderiv hg_smooth hg_inj⟩

end OMA.R_mo_424953_R1_H3_R1
