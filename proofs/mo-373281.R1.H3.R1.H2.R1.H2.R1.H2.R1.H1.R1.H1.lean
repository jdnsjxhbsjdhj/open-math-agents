import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1:
Every compact smooth Spin(7) 7-manifold with boundary carries a smooth global unit spinor section.

Method:
1. Cover the compact 7-manifold W by finitely many smooth bump functions β_i supported inside
   the local spinor trivialization domains W_{p_i} = (extChartAt I7 p_i).symm '' U (p_i), with
   β_i = 1 on compact neighborhoods K_i covering W.
2. Each pair (β_i, v_i) with v_i : ℝ⁸ generates a smooth globally compatible spinor section
   supported in W_{p_i}, bounded in norm by ‖v_i‖, and identically equal to v_i on K_i in chart p_i.
3. Inductively choose perturbations v_1, ..., v_m ∈ ℝ⁸ avoiding the measure-zero smooth images
   of the 7-dimensional compact domains K_i in ℝ⁸ (via Mathlib's Sard lemma
   `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`) while preserving nonvanishing
   on previously cleared compact sets.
4. Normalize the resulting smooth nowhere-vanishing spinor section to unit norm using the
   orthogonality of the Spin(7) transition maps G.
-/

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

open scoped ContDiff Manifold Topology
open TopologicalSpace Set Metric Function MeasureTheory

private abbrev E7 := EuclideanSpace ℝ (Fin 7)
private abbrev E8 := EuclideanSpace ℝ (Fin 8)
private abbrev HS7 := EuclideanHalfSpace 7

private noncomputable def proj7 : E8 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 7 → ℝ)).symm (fun k => x k.castSucc)
      map_add' := fun x y => by ext k; rfl
      map_smul' := fun r x => by ext k; rfl }

private noncomputable def embed7 (z : E7) : E8 :=
  (WithLp.equiv 2 (Fin 8 → ℝ)).symm (Fin.snoc (fun k : Fin 7 => z k) 0)

private lemma proj7_embed7 (z : E7) : proj7 (embed7 z) = z := by
  ext k
  simp [proj7, embed7, Fin.snoc_castSucc]

private noncomputable def e8Last : E8 :=
  (WithLp.equiv 2 (Fin 8 → ℝ)).symm (Pi.single (Fin.last 7) 1)

private lemma e8Last_ne_zero : e8Last ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : E8 => x (Fin.last 7)) h
  simp [e8Last] at h1

private lemma proj7_e8Last : proj7 e8Last = 0 := by
  ext k
  simp only [proj7, e8Last, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.equiv_symm_apply, PiLp.zero_apply]
  exact Pi.single_eq_of_ne (M := fun _ : Fin 8 => ℝ) (Fin.castSucc_lt_last k).ne (1 : ℝ)

/-- The image of a subset S of a smooth domain U in R^7 under a smooth map g : R^7 -> R^8
has Lebesgue measure zero in R^8. -/
private lemma volume_image_eq_zero_of_contDiffOn (g : E7 → E8) (U S : Set E7)
    (hSU : S ⊆ U) (hg : ContDiffOn ℝ ∞ g U) :
    volume (g '' S) = 0 := by
  let gtilde : E8 → E8 := fun x => g (proj7 x)
  let Stilde : Set E8 := proj7 ⁻¹' S
  have hsub : g '' S ⊆ gtilde '' Stilde := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨embed7 z, ?_, ?_⟩
    · show proj7 (embed7 z) ∈ S
      rw [proj7_embed7]
      exact hz
    · show g (proj7 (embed7 z)) = g z
      rw [proj7_embed7]
  have hvol0 : volume (gtilde '' Stilde) = 0 := by
    let f' : E8 → E8 →L[ℝ] E8 := fun x => (fderivWithin ℝ g U (proj7 x)).comp proj7
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f := gtilde) (f' := f')
      (s := Stilde) ?_ ?_
    · intro x hx
      have hdiff : HasFDerivWithinAt g (fderivWithin ℝ g U (proj7 x)) U (proj7 x) :=
        (hg.differentiableOn (by simp) (proj7 x) (hSU hx)).hasFDerivWithinAt
      exact hdiff.comp x proj7.hasFDerivAt.hasFDerivWithinAt (fun y hy => hSU hy)
    · intro x _
      have hker : f' x e8Last = 0 := by
        change fderivWithin ℝ g U (proj7 x) (proj7 e8Last) = 0
        rw [proj7_e8Last, map_zero]
      have hnotinj : ¬ Injective (f' x).toLinearMap := by
        intro hinj
        exact e8Last_ne_zero (hinj (hker.trans (map_zero _).symm))
      by_contra hdet
      have hfin : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis (f' x).toLinearMap).det ≠ 0 := by
        rwa [LinearMap.det_toMatrix]
      have hinv := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hfin)
      have hlin : LinearMap.ker (f' x).toLinearMap = ⊥ :=
        (LinearMap.isUnit_iff_ker_eq_bot _).mp
          ((LinearMap.isUnit_toMatrix_iff (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis).mp hinv)
      exact hnotinj (LinearMap.ker_eq_bot.mp hlin)
  exact measure_mono_null hsub hvol0

/-- Any ball of positive radius in R^8 contains a point outside the smooth image of a subset of R^7. -/
private lemma exists_avoiding_smooth_image (g : E7 → E8) (U S : Set E7)
    (hSU : S ⊆ U) (hg : ContDiffOn ℝ ∞ g U) (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ Metric.ball (0 : E8) ε, v ∉ g '' S := by
  have hzero : volume (g '' S) = 0 := volume_image_eq_zero_of_contDiffOn g U S hSU hg
  have hpos : 0 < volume (Metric.ball (0 : E8) ε) := Metric.measure_ball_pos volume 0 hε
  by_contra hall
  push Not at hall
  have hle : volume (Metric.ball (0 : E8) ε) ≤ volume (g '' S) := measure_mono hall
  rw [hzero] at hle
  exact not_lt_of_ge hle hpos

/-- Smoothness of norm inversion on a nowhere-vanishing smooth vector-valued function on E8. -/
private lemma contDiffOn_normalize (σ : E7 → E8) (U : Set E7)
    (hσ : ContDiffOn ℝ ∞ σ U) (hne : ∀ z ∈ U, σ z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => ‖σ z‖⁻¹ • σ z) U := by
  have hnorm_cd : ContDiffOn ℝ ∞ (fun z => ‖σ z‖) U := by
    intro z hz
    exact (hσ z hz).norm ℝ (hne z hz)
  have hnorm_ne : ∀ z ∈ U, ‖σ z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.mpr (hne z hz)
  exact (hnorm_cd.inv hnorm_ne).smul hσ

/-- Main constructive theorem: any compact smooth Spin(7) 7-manifold with boundary carries
a smooth global unit spinor section. -/
theorem exists_unit_spinor_section
    (W : Type) [TopologicalSpace W] [ChartedSpace HS7 W] [IsManifold (𝓡∂ 7) ∞ W]
    [CompactSpace W] [T2Space W] [SecondCountableTopology W]
    (U : W → Set E7) (G : W → W → E7 → E8 →L[ℝ] E8)
    (hU : ∀ p, IsOpen ((𝓡∂ 7) ⁻¹' U p) ∧ extChartAt (𝓡∂ 7) p p ∈ U p ∧
      U p ⊆ (extChartAt (𝓡∂ 7) p).target)
    (hG_id : ∀ p, ∀ z ∈ U p, G p p z = ContinuousLinearMap.id ℝ E8)
    (hG_cd : ∀ p q, ContDiffOn ℝ ∞ (G p q)
      {z | z ∈ U p ∧ (extChartAt (𝓡∂ 7) p).symm z ∈ (extChartAt (𝓡∂ 7) q).source ∧
        extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z) ∈ U q})
    (hG_norm : ∀ p q, ∀ z ∈ {z | z ∈ U p ∧ (extChartAt (𝓡∂ 7) p).symm z ∈ (extChartAt (𝓡∂ 7) q).source ∧
      extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z) ∈ U q}, ∀ x : E8, ‖G p q z x‖ = ‖x‖)
    (hG_coc : ∀ p q, ∀ z ∈ {z | z ∈ U p ∧ (extChartAt (𝓡∂ 7) p).symm z ∈ (extChartAt (𝓡∂ 7) q).source ∧
      extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z) ∈ U q},
      ∀ r, z ∈ {z | z ∈ U p ∧ (extChartAt (𝓡∂ 7) p).symm z ∈ (extChartAt (𝓡∂ 7) r).source ∧
        extChartAt (𝓡∂ 7) r ((extChartAt (𝓡∂ 7) p).symm z) ∈ U r} →
      ∀ x : E8, G q r (extChartAt (𝓡∂ 7) q ((extChartAt (𝓡∂ 7) p).symm z)) (G p q z x) = G p r z x) :
    let I7 := 𝓡∂ 7; let c := extChartAt I7; let t p q u := c q ((c p).symm u)
    let V p q := {z | z ∈ U p ∧ (c p).symm z ∈ (c q).source ∧ t p q z ∈ U q}
    ∃ s : W → E7 → E8, (∀ p, ContDiffOn ℝ ∞ (s p) (U p) ∧ ∀ z ∈ U p, ‖s p z‖ = 1) ∧
      ∀ p q z, z ∈ V p q → G p q z (s p z) = s q (t p q z) := by
  intro I7 c t V
  classical
  -- Open trivialization domain Wdom p = (c p).source ∩ (c p) ⁻¹' U p
  let Wdom (p : W) : Set W := (c p).source ∩ (c p) ⁻¹' U p
  have hWdom_open : ∀ p, IsOpen (Wdom p) := by
    intro p
    have hpre : Wdom p = (chartAt HS7 p).source ∩ (chartAt HS7 p) ⁻¹' (I7 ⁻¹' U p) := by
      ext x
      simp only [Wdom, c, mem_inter_iff, mem_preimage, extChartAt_source, extChartAt_coe,
        Function.comp_apply]
    rw [hpre]
    exact (chartAt HS7 p).continuousOn.isOpen_inter_preimage
      (chartAt HS7 p).open_source (hU p).1
  have hp_mem_Wdom : ∀ p, p ∈ Wdom p := fun p => ⟨mem_extChartAt_source p, (hU p).2.1⟩
  -- For each p, choose a SmoothBumpFunction β p with tsupport (β p) ⊆ Wdom p
  have hbump : ∀ p : W, ∃ β : SmoothBumpFunction I7 p, tsupport β ⊆ Wdom p := by
    intro p
    have hmem : Wdom p ∈ 𝓝 p := (hWdom_open p).mem_nhds (hp_mem_Wdom p)
    obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I7) p).mem_iff.mp hmem
    exact ⟨β, hβ⟩
  let β (p : W) : SmoothBumpFunction I7 p := (hbump p).choose
  have hβ_supp : ∀ p, tsupport (β p) ⊆ Wdom p := fun p => (hbump p).choose_spec
  -- Compact inner ball K p where β p = 1, and its open interior O p containing p
  let Sball (p : W) : Set E7 := closedBall (c p p) (β p).rIn ∩ range I7
  let K (p : W) : Set W := (c p).symm '' Sball p
  let O (p : W) : Set W := (c p).source ∩ (c p) ⁻¹' ball (c p p) (β p).rIn
  have hO_open : ∀ p, IsOpen (O p) := fun p => by
    simpa only [O, c, extChartAt_source] using isOpen_extChartAt_preimage (I := I7) p isOpen_ball
  have hp_mem_O : ∀ p, p ∈ O p := fun p => by
    refine ⟨mem_extChartAt_source p, ?_⟩
    simp [(β p).rIn_pos]
  have hSball_sub_U : ∀ p, Sball p ⊆ U p := by
    intro p z hz
    have hlt : dist z (c p p) < (β p).rOut := lt_of_le_of_lt hz.1 (β p).rIn_lt_rOut
    have hball : z ∈ ball (c p p) (β p).rOut ∩ range I7 := ⟨hlt, hz.2⟩
    have hsym : (c p).symm z ∈ support (β p) := by
      rw [(β p).support_eq_symm_image]
      exact ⟨z, hball, rfl⟩
    have hmemW : (c p).symm z ∈ Wdom p := hβ_supp p (subset_closure hsym)
    have hztgt : z ∈ (c p).target := (β p).ball_subset hball
    have hright : c p ((c p).symm z) = z := (c p).right_inv hztgt
    rw [← hright]
    exact hmemW.2
  have hO_sub_K : ∀ p, O p ⊆ K p := by
    intro p x hx
    refine ⟨c p x, ⟨Metric.ball_subset_closedBall hx.2, extChartAt_target_subset_range p ((c p).map_source hx.1)⟩,
      (c p).left_inv hx.1⟩
  have hK_compact : ∀ p, IsCompact (K p) := by
    intro p
    have hScomp : IsCompact (Sball p) := (isCompact_closedBall _ _).inter_right I7.isClosed_range
    exact hScomp.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono
      ((hSball_sub_U p).trans (hU p).2.2))
  have hβ_one_on_K : ∀ p x, x ∈ K p → β p x = 1 := by
    rintro p _ ⟨z, hz, rfl⟩
    have hztgt : z ∈ (c p).target := (hU p).2.2 (hSball_sub_U p hz)
    have hxsrc : (c p).symm z ∈ (chartAt HS7 p).source := by
      simpa only [← extChartAt_source I7] using (c p).map_target hztgt
    apply (β p).one_of_dist_le hxsrc
    have hr : extChartAt I7 p ((extChartAt I7 p).symm z) = z := (c p).right_inv hztgt
    change dist (extChartAt I7 p ((extChartAt I7 p).symm z)) (extChartAt I7 p p) ≤ (β p).rIn
    rw [hr]
    exact hz.1
  -- Extract a finite subcover of W by O (pts i)
  have hcov : (Set.univ : Set W) ⊆ ⋃ p : W, O p := fun x _ => Set.mem_iUnion.mpr ⟨x, hp_mem_O x⟩
  obtain ⟨sfin, hsfin⟩ := isCompact_univ.elim_finite_subcover O hO_open hcov
  let m : ℕ := sfin.card
  let pts : Fin m → W := fun i => (sfin.equivFin.symm i).1
  have hK_cover : ∀ x : W, ∃ i : Fin m, x ∈ K (pts i) := by
    intro x
    have hx := hsfin (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    refine ⟨sfin.equivFin ⟨p, hp⟩, ?_⟩
    have hpt : pts (sfin.equivFin ⟨p, hp⟩) = p := by simp [pts]
    rw [hpt]
    exact hO_sub_K p hxp
  -- Chart transition smoothness
  have ht_cd : ∀ p q, ContDiffOn ℝ ∞ (t p q) ((c p).target ∩ (c p).symm ⁻¹' (c q).source) := by
    intro p q
    have hc := (inferInstance : IsManifold I7 ∞ W).compatible
      (chart_mem_atlas HS7 p) (chart_mem_atlas HS7 q)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
    dsimp only at hc
    have hfun : (I7 ∘ (chartAt HS7 p).symm.trans (chartAt HS7 q) ∘ I7.symm) = t p q := by
      funext z; rfl
    have hset : I7.symm ⁻¹' ((chartAt HS7 p).symm.trans (chartAt HS7 q)).source ∩ range I7 =
        (c p).target ∩ (c p).symm ⁻¹' (c q).source := by
      ext z
      simp only [c, extChartAt_target, extChartAt_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.extend_coe_symm,
        Function.comp_apply]
      tauto
    rw [hfun, hset] at hc
    exact hc.1
  -- Define basis section for a fixed point q and vector v : E8
  let bsec (q : W) (v : E8) (p : W) (z : E7) : E8 :=
    if (c p).symm z ∈ Wdom q then β q ((c p).symm z) • G q p (t p q z) v else 0
  have hbsec_compat : ∀ q v p₁ p₂ z, z ∈ V p₁ p₂ →
      G p₁ p₂ z (bsec q v p₁ z) = bsec q v p₂ (t p₁ p₂ z) := by
    intro q v p₁ p₂ z hz
    have hsym : (c p₂).symm (t p₁ p₂ z) = (c p₁).symm z := (c p₂).left_inv hz.2.1
    simp only [bsec, hsym]
    by_cases hmem : (c p₁).symm z ∈ Wdom q
    · rw [if_pos hmem, if_pos hmem, map_smul]
      congr 1
      have hu1 : t p₁ q z ∈ V q p₁ := by
        refine ⟨hmem.2, ?_, ?_⟩
        · have h1 : (c q).symm (t p₁ q z) = (c p₁).symm z := (c q).left_inv hmem.1
          rw [h1]; exact (c p₁).map_target ((hU p₁).2.2 hz.1)
        · have h1 : (c q).symm (t p₁ q z) = (c p₁).symm z := (c q).left_inv hmem.1
          change c p₁ ((c q).symm (t p₁ q z)) ∈ U p₁
          rw [h1, (c p₁).right_inv ((hU p₁).2.2 hz.1)]
          exact hz.1
      have hu2 : t p₁ q z ∈ V q p₂ := by
        refine ⟨hmem.2, ?_, ?_⟩
        · have h1 : (c q).symm (t p₁ q z) = (c p₁).symm z := (c q).left_inv hmem.1
          rw [h1]; exact hz.2.1
        · have h1 : (c q).symm (t p₁ q z) = (c p₁).symm z := (c q).left_inv hmem.1
          change c p₂ ((c q).symm (t p₁ q z)) ∈ U p₂
          rw [h1]; exact hz.2.2
      have htz : t q p₁ (t p₁ q z) = z := by
        change c p₁ ((c q).symm (c q ((c p₁).symm z))) = z
        rw [(c q).left_inv hmem.1, (c p₁).right_inv ((hU p₁).2.2 hz.1)]
      have htp2 : t p₂ q (t p₁ p₂ z) = t p₁ q z := by
        change c q ((c p₂).symm (t p₁ p₂ z)) = t p₁ q z
        rw [hsym]
      rw [htp2]
      have hcoc := hG_coc q p₁ (t p₁ q z) hu1 p₂ hu2 v
      change G p₁ p₂ (t q p₁ (t p₁ q z)) (G q p₁ (t p₁ q z) v) = G q p₂ (t p₁ q z) v at hcoc
      rwa [htz] at hcoc
    · rw [if_neg hmem, if_neg hmem, map_zero]
  have hbsec_cd : ∀ q v p, ContDiffOn ℝ ∞ (bsec q v p) (U p) := by
    intro q v p z hz
    by_cases hmem : (c p).symm z ∈ Wdom q
    · -- Open neighborhood in U p where (c p).symm u ∈ Wdom q
      have hcont_symm : ContinuousOn (c p).symm (U p) :=
        (continuousOn_extChartAt_symm p).mono (hU p).2.2
      have hopen_sub : U p ∩ (c p).symm ⁻¹' Wdom q ∈ 𝓝[U p] z :=
        Filter.inter_mem self_mem_nhdsWithin
          ((hcont_symm z hz).preimage_mem_nhdsWithin ((hWdom_open q).mem_nhds hmem))
      have heq : bsec q v p =ᶠ[𝓝[U p] z] fun u => β q ((c p).symm u) • G q p (t p q u) v := by
        filter_upwards [hopen_sub] with u hu
        exact if_pos hu.2
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (if_pos hmem)
      have hβ_cd : ContDiffWithinAt ℝ ∞ (fun u => β q ((c p).symm u)) (U p) z := by
        have hcmd : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun u => β q ((c p).symm u)) (c p).target :=
          (β q).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)
        exact (contMDiffOn_iff_contDiffOn.mp hcmd).mono (hU p).2.2 z hz
      have hG_cd_at : ContDiffWithinAt ℝ ∞ (fun u => G q p (t p q u) v) (U p) z := by
        have hSsub : U p ∩ (c p).symm ⁻¹' Wdom q ⊆ (c p).target ∩ (c p).symm ⁻¹' (c q).source := by
          intro u hu; exact ⟨(hU p).2.2 hu.1, hu.2.1⟩
        have hmaps : MapsTo (t p q) (U p ∩ (c p).symm ⁻¹' Wdom q) (V q p) := by
          intro u hu
          refine ⟨hu.2.2, ?_, ?_⟩
          · have h1 : (c q).symm (t p q u) = (c p).symm u := (c q).left_inv hu.2.1
            rw [h1]; exact (c p).map_target ((hU p).2.2 hu.1)
          · have h1 : (c q).symm (t p q u) = (c p).symm u := (c q).left_inv hu.2.1
            change c p ((c q).symm (t p q u)) ∈ U p
            rw [h1, (c p).right_inv ((hU p).2.2 hu.1)]
            exact hu.1
        have hcomp_cd : ContDiffOn ℝ ∞ (fun u => G q p (t p q u) v) (U p ∩ (c p).symm ⁻¹' Wdom q) := by
          have h1 := (hG_cd q p).comp ((ht_cd p q).mono hSsub) hmaps
          exact (ContinuousLinearMap.apply ℝ E8 v).contDiff.comp_contDiffOn h1
        exact (hcomp_cd z ⟨hz, hmem⟩).mono_of_mem_nhdsWithin hopen_sub
      exact hβ_cd.smul hG_cd_at
    · have hnot_tsupp : (c p).symm z ∈ (tsupport (β q))ᶜ := fun h => hmem (hβ_supp q h)
      have hcont_symm : ContinuousOn (c p).symm (U p) :=
        (continuousOn_extChartAt_symm p).mono (hU p).2.2
      have hopen_sub : U p ∩ (c p).symm ⁻¹' (tsupport (β q))ᶜ ∈ 𝓝[U p] z :=
        Filter.inter_mem self_mem_nhdsWithin
          ((hcont_symm z hz).preimage_mem_nhdsWithin ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot_tsupp))
      have heq : bsec q v p =ᶠ[𝓝[U p] z] fun _ => (0 : E8) := by
        filter_upwards [hopen_sub] with u hu
        dsimp only [bsec]
        split_ifs with h
        · have h0 : β q ((c p).symm u) = 0 := image_eq_zero_of_notMem_tsupport hu.2
          rw [h0, zero_smul]
        · rfl
      exact contDiffWithinAt_const.congr_of_eventuallyEq heq (if_neg hmem)
  have hbsec_norm : ∀ q v p z, z ∈ U p → ‖bsec q v p z‖ ≤ ‖v‖ := by
    intro q v p z hz
    dsimp only [bsec]
    split_ifs with hmem
    · rw [norm_smul, Real.norm_of_nonneg (β q).nonneg]
      have hu : t p q z ∈ V q p := by
        refine ⟨hmem.2, ?_, ?_⟩
        · have h1 : (c q).symm (t p q z) = (c p).symm z := (c q).left_inv hmem.1
          rw [h1]; exact (c p).map_target ((hU p).2.2 hz)
        · have h1 : (c q).symm (t p q z) = (c p).symm z := (c q).left_inv hmem.1
          change c p ((c q).symm (t p q z)) ∈ U p
          rw [h1, (c p).right_inv ((hU p).2.2 hz)]
          exact hz
      rw [hG_norm q p (t p q z) hu v]
      exact mul_le_of_le_one_left (norm_nonneg v) (β q).le_one
    · simp [norm_nonneg]
  have hbsec_on_K : ∀ q v z, z ∈ Sball q → bsec q v q z = v := by
    intro q v z hz
    have hzU : z ∈ U q := hSball_sub_U q hz
    have hztgt : z ∈ (c q).target := (hU q).2.2 hzU
    have hsym_mem_K : (c q).symm z ∈ K q := ⟨z, hz, rfl⟩
    have hsym_mem_W : (c q).symm z ∈ Wdom q := by
      refine ⟨(c q).map_target hztgt, ?_⟩
      change c q ((c q).symm z) ∈ U q
      rw [(c q).right_inv hztgt]
      exact hzU
    have htz : t q q z = z := (c q).right_inv hztgt
    dsimp only [bsec]
    rw [if_pos hsym_mem_W, hβ_one_on_K q _ hsym_mem_K, one_smul, htz, hG_id q z hzU]
    rfl
  -- Inductively build a smooth compatible section nonzero on ⋃ j < k, K (pts j)
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ σ : W → E7 → E8,
        (∀ p, ContDiffOn ℝ ∞ (σ p) (U p)) ∧
        (∀ p₁ p₂ z, z ∈ V p₁ p₂ → G p₁ p₂ z (σ p₁ z) = σ p₂ (t p₁ p₂ z)) ∧
        (∀ j : Fin m, j.val < k → ∀ x ∈ K (pts j), σ x (c x x) ≠ 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ _ _ => map_zero _, ?_⟩
      intro j hj; omega
    | succ k ih =>
      intro hk
      obtain ⟨σ, hσ_cd, hσ_compat, hσ_nz⟩ := ih (Nat.le_of_succ_le hk)
      let A : Set W := ⋃ j ∈ {j : Fin m | j.val < k}, K (pts j)
      have hA_comp : IsCompact A :=
        (Set.toFinite _).isCompact_biUnion fun j _ => hK_compact (pts j)
      -- Continuity of the chart-independent norm function x ↦ ‖σ x (c x x)‖
      have hnorm_eq : ∀ p x, x ∈ Wdom p → ‖σ x (c x x)‖ = ‖σ p (c p x)‖ := by
        intro p x hx
        have hz : c p x ∈ V p x := by
          refine ⟨hx.2, ?_, ?_⟩
          · rw [(c p).left_inv hx.1]; exact mem_extChartAt_source x
          · change c x ((c p).symm (c p x)) ∈ U x
            rw [(c p).left_inv hx.1]; exact (hU x).2.1
        have hcomp := hσ_compat p x (c p x) hz
        have htx : t p x (c p x) = c x x := by
          change c x ((c p).symm (c p x)) = c x x
          rw [(c p).left_inv hx.1]
        rw [htx] at hcomp
        rw [← hcomp, hG_norm p x (c p x) hz]
      have hnorm_cont : Continuous (fun x : W => ‖σ x (c x x)‖) := by
        rw [continuous_iff_continuousAt]
        intro p
        have hcontOn : ContinuousOn (fun x => ‖σ p (c p x)‖) (Wdom p) :=
          ((hσ_cd p).continuousOn.norm).comp
            ((continuousOn_extChartAt p).mono inter_subset_left) (fun x hx => hx.2)
        have heq : (fun x : W => ‖σ x (c x x)‖) =ᶠ[𝓝 p] fun x => ‖σ p (c p x)‖ := by
          filter_upwards [(hWdom_open p).mem_nhds (hp_mem_Wdom p)] with x hx
          exact hnorm_eq p x hx
        exact (hcontOn.continuousAt ((hWdom_open p).mem_nhds (hp_mem_Wdom p))).congr heq.symm
      have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ε ≤ ‖σ x (c x x)‖ := by
        by_cases hAne : A.Nonempty
        · obtain ⟨x₀, hx₀A, hmin⟩ := hA_comp.exists_isMinOn hAne hnorm_cont.continuousOn
          have hpos : 0 < ‖σ x₀ (c x₀ x₀)‖ := by
            simp only [A, mem_iUnion] at hx₀A
            obtain ⟨j, hj, hx₀K⟩ := hx₀A
            exact norm_pos_iff.mpr (hσ_nz j hj x₀ hx₀K)
          exact ⟨‖σ x₀ (c x₀ x₀)‖, hpos, fun x hx => hmin hx⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hAne
          exact ⟨1, zero_lt_one, fun x hx => by rw [hAne] at hx; exact False.elim hx⟩
      obtain ⟨ε, hε_pos, hε_le⟩ := hε_ex
      let kfin : Fin m := ⟨k, hk⟩
      let q : W := pts kfin
      obtain ⟨v, hv_ball, hv_avoid⟩ := exists_avoiding_smooth_image (fun z => -σ q z) (U q)
        (Sball q) (hSball_sub_U q) (hσ_cd q).neg ε hε_pos
      have hv_lt : ‖v‖ < ε := by simpa using hv_ball
      let σ' (p : W) (z : E7) : E8 := σ p z + bsec q v p z
      refine ⟨σ', fun p => (hσ_cd p).add (hbsec_cd q v p), ?_, ?_⟩
      · intro p₁ p₂ z hz
        dsimp only [σ']
        rw [map_add, hσ_compat p₁ p₂ z hz, hbsec_compat q v p₁ p₂ z hz]
      · intro j hj x hxK
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hxA : x ∈ A := Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt, hxK⟩⟩
          have h1 : ε ≤ ‖σ x (c x x)‖ := hε_le x hxA
          have h2 : ‖bsec q v x (c x x)‖ ≤ ‖v‖ := hbsec_norm q v x (c x x) (hU x).2.1
          intro hzero
          have h3 : σ x (c x x) = -bsec q v x (c x x) := eq_neg_of_add_eq_zero_left hzero
          have h4 : ‖σ x (c x x)‖ = ‖bsec q v x (c x x)‖ := by rw [h3, norm_neg]
          linarith
        · have hj_eq : j = kfin := Fin.ext heq
          subst hj_eq
          obtain ⟨z, hzS, rfl⟩ := hxK
          have hzU : z ∈ U q := hSball_sub_U q hzS
          have hztgt : z ∈ (c q).target := (hU q).2.2 hzU
          have hxsrc : (c q).symm z ∈ Wdom q := by
            refine ⟨(c q).map_target hztgt, ?_⟩
            change c q ((c q).symm z) ∈ U q
            rw [(c q).right_inv hztgt]
            exact hzU
          have hVqx : z ∈ V q ((c q).symm z) := by
            refine ⟨hzU, ?_, ?_⟩
            · exact mem_extChartAt_source _
            · exact (hU _).2.1
          have hcomp' := (by
            have h1 := hσ_compat q ((c q).symm z) z hVqx
            have h2 := hbsec_compat q v q ((c q).symm z) z hVqx
            have h3 : G q ((c q).symm z) z (σ' q z) = σ' ((c q).symm z) (t q ((c q).symm z) z) := by
              dsimp only [σ']; rw [map_add, h1, h2]
            exact h3)
          have htz : t q ((c q).symm z) z = c ((c q).symm z) ((c q).symm z) := rfl
          rw [htz] at hcomp'
          intro hzero
          rw [hzero] at hcomp'
          have hnorm0 : ‖σ' q z‖ = 0 := by
            rw [← hG_norm q ((c q).symm z) z hVqx, hcomp', norm_zero]
          have hσ'0 : σ' q z = 0 := norm_eq_zero.mp hnorm0
          dsimp only [σ'] at hσ'0
          rw [hbsec_on_K q v z hzS] at hσ'0
          have hv_eq : -σ q z = v := eq_of_sub_eq_zero (by
            have : -σ q z - v = -(σ q z + v) := by abel
            rw [this, hσ'0, neg_zero])
          exact hv_avoid ⟨z, hzS, hv_eq⟩
  obtain ⟨σ, hσ_cd, hσ_compat, hσ_nz⟩ := hind m le_rfl
  have hσ_everywhere_nz : ∀ p z, z ∈ U p → σ p z ≠ 0 := by
    intro p z hzU
    let x : W := (c p).symm z
    have hztgt : z ∈ (c p).target := (hU p).2.2 hzU
    have hxsrc : x ∈ (c p).source := (c p).map_target hztgt
    obtain ⟨i, hi⟩ := hK_cover x
    have hnz_x : σ x (c x x) ≠ 0 := hσ_nz i i.isLt x hi
    have hVpx : z ∈ V p x := ⟨hzU, mem_extChartAt_source x, (hU x).2.1⟩
    have hcomp := hσ_compat p x z hVpx
    have htz : t p x z = c x x := rfl
    rw [htz] at hcomp
    intro h0
    rw [h0, map_zero] at hcomp
    exact hnz_x hcomp.symm
  let s (p : W) (z : E7) : E8 := ‖σ p z‖⁻¹ • σ p z
  refine ⟨s, fun p => ⟨contDiffOn_normalize (σ p) (U p) (hσ_cd p) (hσ_everywhere_nz p), ?_⟩, ?_⟩
  · intro z hz
    dsimp only [s]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hσ_everywhere_nz p z hz))
  · intro p₁ p₂ z hz
    dsimp only [s]
    rw [map_smul, hσ_compat p₁ p₂ z hz]
    have hn : ‖σ p₂ (t p₁ p₂ z)‖ = ‖σ p₁ z‖ := by
      rw [← hσ_compat p₁ p₂ z hz, hG_norm p₁ p₂ z hz]
    rw [hn]

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1]
  intro W _ _ _ _ _ _ U F G h1 h2
  exact OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1.exists_unit_spinor_section
    W U G
    (fun p => ⟨(h1 p).1, (h1 p).2.1, (h1 p).2.2.1⟩)
    (fun p z hz => ((h1 p).2.2.2.2 z hz).2)
    (fun p q => (h2 p q).1)
    (fun p q z hz => ((h2 p q).2 z hz).1)
    (fun p q z hz => ((h2 p q).2 z hz).2.2)
