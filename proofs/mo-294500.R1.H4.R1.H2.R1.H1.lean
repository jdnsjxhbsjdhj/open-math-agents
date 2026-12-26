import OMAReductions.R_mo_294500_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H2_R1_H1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

private noncomputable def lowerTriEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) {b : ℝ} (hb : b ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun p := (p.1, a p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a p.1))
  map_add' p q := by
    ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
  map_smul' c p := by
    ext
    · rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
      ring
  left_inv p := by
    ext
    · rfl
    · simp only
      field_simp [hb]
      ring
  right_inv p := by
    ext
    · rfl
    · simp only
      field_simp [hb]
      ring
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop

private lemma injective_norm_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Space d →L[ℝ] F) (hA : Function.Injective A) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : Space d, c₀ * ‖h‖ ≤ ‖A h‖ := by
  have hne : (Metric.sphere (0 : Space d) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
    simp
  have hcomp : IsCompact (Metric.sphere (0 : Space d) 1) := isCompact_sphere 0 1
  have hcont : ContinuousOn (fun h : Space d => ‖A h‖) (Metric.sphere 0 1) :=
    (continuous_norm.comp A.continuous).continuousOn
  obtain ⟨h₀, hh₀_mem, hh₀_min⟩ := hcomp.exists_isMinOn hne hcont
  have hh₀_norm : ‖h₀‖ = 1 := by simpa [Metric.mem_sphere] using hh₀_mem
  have hh₀_ne : h₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh₀_norm
    norm_num at hh₀_norm
  have hAh₀_ne : A h₀ ≠ 0 := by
    intro h0
    exact hh₀_ne (hA (by rwa [map_zero]))
  refine ⟨‖A h₀‖, norm_pos_iff.mpr hAh₀_ne, fun h => ?_⟩
  by_cases hh : h = 0
  · subst hh
    simp
  · have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hunit : ‖h‖⁻¹ • h ∈ Metric.sphere (0 : Space d) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le),
        inv_mul_cancel₀ hhn.ne']
    have hle : ‖A h₀‖ ≤ ‖A (‖h‖⁻¹ • h)‖ := hh₀_min hunit
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le)] at hle
    calc ‖A h₀‖ * ‖h‖ ≤ (‖h‖⁻¹ * ‖A h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hle hhn.le
      _ = ‖A h‖ := by field_simp [hhn.ne']

private lemma hausdorffMeasure_space_eq_smul_volume (d : ℕ) :
    ∃ C : ℝ≥0, (Measure.hausdorffMeasure (d : ℝ) : Measure (Space d)) = C • volume := by
  have hfr : (d : ℝ) = (Module.finrank ℝ (Space d) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  refine ⟨Measure.addHaarScalarFactor
      (Measure.hausdorffMeasure (Module.finrank ℝ (Space d) : ℝ) : Measure (Space d)) volume, ?_⟩
  rw [hfr]
  exact Measure.isAddLeftInvariant_eq_smul
    (Measure.hausdorffMeasure (Module.finrank ℝ (Space d) : ℝ) : Measure (Space d)) volume

private lemma exists_ortho_equiv {n : ℕ} (hn : 2 ≤ n) (ν : Space n) (hν : ‖ν‖ = 1) :
    ∃ (ι : Space (n - 1) →ₗᵢ[ℝ] Space n) (E : (Space (n - 1) × ℝ) ≃L[ℝ] Space n),
      (∀ u : Space (n - 1), ⟪ι u, ν⟫ = 0) ∧
      (∀ u : Space (n - 1), ∀ t : ℝ, E (u, t) = ι u + t • ν) ∧
      (∀ w : Space n, ⟪w, ν⟫ = 0 → ∃ u : Space (n - 1), ι u = w) := by
  have hν_ne : ν ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hν
    norm_num at hν
  have hfact : Fact (Module.finrank ℝ (Space n) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let b : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ ν)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton (n - 1) hν_ne
  let ι : Space (n - 1) →ₗᵢ[ℝ] Space n :=
    (ℝ ∙ ν)ᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have horth : ∀ u : Space (n - 1), ⟪ι u, ν⟫ = 0 := by
    intro u
    have hmem : (b.repr.symm u : Space n) ∈ (ℝ ∙ ν)ᗮ := (b.repr.symm u).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    simpa [ι] using hmem
  have hsurj : ∀ w : Space n, ⟪w, ν⟫ = 0 → ∃ u : Space (n - 1), ι u = w := by
    intro w hw
    have hmem : w ∈ (ℝ ∙ ν)ᗮ :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hw
    refine ⟨b.repr ⟨w, hmem⟩, ?_⟩
    simp [ι]
  have hν_inner : ⟪ν, ν⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hproj_mem : ∀ w : Space n, w - ⟪w, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := fun w => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      conj_trivial, hν_inner, mul_one, sub_self]
  let projLin : Space n →ₗ[ℝ] (ℝ ∙ ν)ᗮ :=
    { toFun := fun w => ⟨w - ⟪w, ν⟫ • ν, hproj_mem w⟩
      map_add' := fun w₁ w₂ => Subtype.ext <| by
        change (w₁ + w₂) - ⟪w₁ + w₂, ν⟫ • ν = (w₁ - ⟪w₁, ν⟫ • ν) + (w₂ - ⟪w₂, ν⟫ • ν)
        rw [inner_add_left, add_smul]
        abel
      map_smul' := fun c w => Subtype.ext <| by
        change (c • w) - ⟪c • w, ν⟫ • ν = c • (w - ⟪w, ν⟫ • ν)
        rw [inner_smul_left, conj_trivial, smul_sub, smul_smul] }
  let proj : Space n →L[ℝ] (ℝ ∙ ν)ᗮ :=
    { projLin with cont := projLin.continuous_of_finiteDimensional }
  let E : (Space (n - 1) × ℝ) ≃L[ℝ] Space n :=
    { toFun := fun p => ι p.1 + p.2 • ν
      invFun := fun w => (b.repr (proj w), ⟪w, ν⟫)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul, RingHom.id_apply,
          smul_eq_mul]
      left_inv := fun p => by
        rcases p with ⟨u, t⟩
        refine Prod.ext ?_ ?_
        · have h1 : ⟪ι u + t • ν, ν⟫ = t := by
            rw [inner_add_left, inner_smul_left, horth u, hν_inner]
            simp
          have h2 : proj (ι u + t • ν) = b.repr.symm u := by
            refine Subtype.ext ?_
            change (ι u + t • ν) - ⟪ι u + t • ν, ν⟫ • ν = (b.repr.symm u : Space n)
            rw [h1, add_sub_cancel_right]
            rfl
          simp [h2]
        · change ⟪ι u + t • ν, ν⟫ = t
          rw [inner_add_left, inner_smul_left, horth u, hν_inner]
          simp
      right_inv := fun w => by
        change (b.repr.symm (b.repr (proj w)) : Space n) + ⟪w, ν⟫ • ν = w
        rw [LinearIsometryEquiv.symm_apply_apply]
        change (w - ⟪w, ν⟫ • ν) + ⟪w, ν⟫ • ν = w
        exact sub_add_cancel w (⟪w, ν⟫ • ν)
      continuous_toFun := by
        exact (ι.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
      continuous_invFun := by
        exact (b.repr.continuous.comp proj.continuous).prodMk
          (continuous_id.inner continuous_const) }
  exact ⟨ι, E, horth, fun _ _ => rfl, hsurj⟩

end OMA.P_mo_294500_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H2_R1.H1 := by
  open OMA.S_mo_294500 OMA.P_mo_294500_R1_H4_R1_H2_R1_H1 MeasureTheory Metric Set Filter in
  open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology in
  intro n hn S hS x hx
  obtain ⟨U, F, G, hU_open, hxU, hF_cd, _hG_cd, hSU, hCurv, _hbdry⟩ := hS.2.2 x hx
  have hFx : F x = 0 := ((hSU x hxU).mp hx).1
  obtain ⟨hDF_ne, hHess_nd⟩ := hCurv
  -- Construct unit normal ν and tangent isometry ι
  let g : Space n := (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ F x)
  have hg_inner : ∀ v : Space n, ⟪g, v⟫ = fderiv ℝ F x v := fun v =>
    InnerProductSpace.toDual_symm_apply
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hDF_ne
    ext v
    rw [← hg_inner v, hg0, inner_zero_left]
    rfl
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  let ν : Space n := ‖g‖⁻¹ • g
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgn_pos.le), inv_mul_cancel₀ hgn_pos.ne']
  have hDF_eq : ∀ v : Space n, fderiv ℝ F x v = ‖g‖ * ⟪ν, v⟫ := by
    intro v
    rw [← hg_inner v, show ⟪ν, v⟫ = ‖g‖⁻¹ * ⟪g, v⟫ by simp [ν, inner_smul_left]]
    field_simp [hgn_pos.ne']
  have hDF_ν : fderiv ℝ F x ν = ‖g‖ := by
    rw [hDF_eq ν, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]
  obtain ⟨ι, E, horth, hE_apply, hsurj⟩ := exists_ortho_equiv hn ν hν_norm
  have hDF_ι : ∀ u : Space (n - 1), fderiv ℝ F x (ι u) = 0 := by
    intro u
    rw [hDF_eq (ι u), real_inner_comm, horth u, mul_zero]
  -- Set up the map H (u, t) = (u, F (x + ι u + t • ν))
  let P : Space (n - 1) × ℝ → Space n := fun p => x + E p
  have hP_cd : ContDiff ℝ ∞ P :=
    contDiff_const.add E.toContinuousLinearMap.contDiff
  have hP_fderiv : ∀ p, HasFDerivAt P (E : Space (n - 1) × ℝ →L[ℝ] Space n) p := fun p =>
    (E.toContinuousLinearMap.hasFDerivAt (x := p)).const_add x
  have hP0 : P (0, 0) = x := by simp [P]
  let H : Space (n - 1) × ℝ → Space (n - 1) × ℝ := fun p => (p.1, F (P p))
  let W₀ : Set (Space (n - 1) × ℝ) := P ⁻¹' U
  have hW₀_open : IsOpen W₀ := hU_open.preimage hP_cd.continuous
  have h0_W₀ : (0, (0 : ℝ)) ∈ W₀ := by simpa [W₀, hP0] using hxU
  have hH_cd : ContDiffOn ℝ ∞ H W₀ := by
    refine contDiffOn_fst.prodMk ?_
    exact hF_cd.comp hP_cd.contDiffOn (Set.mapsTo_preimage P U)
  have hH_fderiv : ∀ p ∈ W₀, ∀ hb : fderiv ℝ F (P p) ν ≠ 0,
      HasFDerivAt H
        (lowerTriEquiv ((fderiv ℝ F (P p)).comp ι.toContinuousLinearMap) hb :
          Space (n - 1) × ℝ →L[ℝ] Space (n - 1) × ℝ) p := by
    intro p hp hb
    have hF_diff : DifferentiableAt ℝ F (P p) :=
      (hF_cd.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)
    have hFP : HasFDerivAt (fun q => F (P q)) ((fderiv ℝ F (P p)).comp E.toContinuousLinearMap) p :=
      hF_diff.hasFDerivAt.comp p (hP_fderiv p)
    have hprod := hasFDerivAt_fst.prodMk hFP
    have hL_eq :
        (lowerTriEquiv ((fderiv ℝ F (P p)).comp ι.toContinuousLinearMap) hb :
          Space (n - 1) × ℝ →L[ℝ] Space (n - 1) × ℝ) =
        (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ).prod
          ((fderiv ℝ F (P p)).comp E.toContinuousLinearMap) := by
      refine ContinuousLinearMap.ext fun q => Prod.ext rfl ?_
      rcases q with ⟨du, dt⟩
      change fderiv ℝ F (P p) (ι du) + fderiv ℝ F (P p) ν * dt = fderiv ℝ F (P p) (E (du, dt))
      rw [hE_apply, map_add, ContinuousLinearMap.map_smul _ dt ν, smul_eq_mul]
      ring
    rw [hL_eq]
    exact hprod
  have hH_cd0 : ContDiffAt ℝ ∞ H (0, 0) := hH_cd.contDiffAt (hW₀_open.mem_nhds h0_W₀)
  have hDF_ν0 : fderiv ℝ F (P (0, 0)) ν ≠ 0 := by rw [hP0, hDF_ν]; exact hgn_pos.ne'
  let e := hH_cd0.toOpenPartialHomeomorph H (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have he_coe : (e : Space (n - 1) × ℝ → Space (n - 1) × ℝ) = H := rfl
  have h0_src : (0, (0 : ℝ)) ∈ e.source :=
    hH_cd0.mem_toOpenPartialHomeomorph_source (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have hH0 : H (0, 0) = (0, 0) := by simp [H, hP0, hFx]
  have h0_tgt : (0, (0 : ℝ)) ∈ e.target := by
    rw [← hH0]
    exact hH_cd0.image_mem_toOpenPartialHomeomorph_target (hH_fderiv (0, 0) h0_W₀ hDF_ν0) (by simp)
  have he_symm0 : e.symm (0, 0) = (0, 0) := by
    have := e.left_inv h0_src
    simpa [he_coe, hH0] using this
  -- Restrict to an open set W₁ where fderiv F (P p) ν ≠ 0 so e.symm is C^∞ on T₁
  have hDF_cont : ContinuousOn (fun p => fderiv ℝ F (P p) ν) W₀ := by
    have h1 : ContinuousOn (fderiv ℝ F) U :=
      hF_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ ν).continuous.comp_continuousOn
      (h1.comp hP_cd.continuous.continuousOn (Set.mapsTo_preimage P U))
  let W₁ : Set (Space (n - 1) × ℝ) := e.source ∩ (W₀ ∩ {p | fderiv ℝ F (P p) ν ≠ 0})
  have hW₁_open : IsOpen W₁ := by
    refine e.open_source.inter ?_
    exact hDF_cont.isOpen_inter_preimage hW₀_open isOpen_ne
  have h0_W₁ : (0, (0 : ℝ)) ∈ W₁ := ⟨h0_src, h0_W₀, hDF_ν0⟩
  let T₁ : Set (Space (n - 1) × ℝ) := e.target ∩ e.symm ⁻¹' W₁
  have hT₁_open : IsOpen T₁ :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hW₁_open
  have h0_T₁ : (0, (0 : ℝ)) ∈ T₁ := ⟨h0_tgt, by simpa [he_symm0] using h0_W₁⟩
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm T₁ := by
    rw [hT₁_open.contDiffOn_iff]
    intro q hq
    have hq_tgt : q ∈ e.target := hq.1
    have hp_W₁ : e.symm q ∈ W₁ := hq.2
    have hp_W₀ : e.symm q ∈ W₀ := hp_W₁.2.1
    have hp_hb : fderiv ℝ F (P (e.symm q)) ν ≠ 0 := hp_W₁.2.2
    exact e.contDiffAt_symm hq_tgt (hH_fderiv (e.symm q) hp_W₀ hp_hb)
      (hH_cd.contDiffAt (hW₀_open.mem_nhds hp_W₀))
  -- Define φ and its open domain U_u
  let φ : Space (n - 1) → ℝ := fun u => (e.symm (u, 0)).2
  let U_u : Set (Space (n - 1)) := (fun u => (u, (0 : ℝ))) ⁻¹' T₁
  have hUu_open : IsOpen U_u := hT₁_open.preimage (continuous_id.prodMk continuous_const)
  have h0_Uu : (0 : Space (n - 1)) ∈ U_u := h0_T₁
  have hφ_cd_Uu : ContDiffOn ℝ ∞ φ U_u := by
    have hmap : ContDiff ℝ ∞ (fun u : Space (n - 1) => (u, (0 : ℝ))) :=
      contDiff_id.prodMk contDiff_const
    exact contDiff_snd.comp_contDiffOn (he_symm_cd.comp hmap.contDiffOn (Set.mapsTo_preimage _ _))
  have hφ0 : φ 0 = 0 := by simp [φ, he_symm0]
  have he_symm_fst : ∀ u ∈ U_u, (e.symm (u, 0)).1 = u := by
    intro u hu
    have hrt := e.right_inv hu.1
    have hrt1 := congrArg Prod.fst hrt
    simpa [he_coe, H] using hrt1
  let Φ : Space (n - 1) → Space n := fun u => x + ι u + φ u • ν
  have hΦ_eq_P : ∀ u ∈ U_u, Φ u = P (e.symm (u, 0)) := by
    intro u hu
    have hpair : e.symm (u, 0) = (u, φ u) := Prod.ext (he_symm_fst u hu) rfl
    simp [Φ, P, hpair, hE_apply, add_assoc]
  have hΦ_mem_U : ∀ u ∈ U_u, Φ u ∈ U := by
    intro u hu
    rw [hΦ_eq_P u hu]
    exact hu.2.2.1
  have hF_Φ : ∀ u ∈ U_u, F (Φ u) = 0 := by
    intro u hu
    have hrt := e.right_inv hu.1
    have hrt2 := congrArg Prod.snd hrt
    rw [hΦ_eq_P u hu]
    simpa [he_coe, H] using hrt2
  have hΦ0 : Φ 0 = x := by simp [Φ, hφ0]
  have hΦ_cd_Uu : ContDiffOn ℝ ∞ Φ U_u :=
    (contDiffOn_const.add ι.toContinuousLinearMap.contDiff.contDiffOn).add
      (hφ_cd_Uu.smul contDiffOn_const)
  -- First and second derivative of F ∘ Φ = 0 at 0
  have hΦ_fderiv : ∀ u ∈ U_u, ∀ w : Space (n - 1),
      fderiv ℝ Φ u w = ι w + (fderiv ℝ φ u w) • ν := by
    intro u hu w
    have hφ_diff : DifferentiableAt ℝ φ u :=
      (hφ_cd_Uu.contDiffAt (hUu_open.mem_nhds hu)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun z => x + ι z) ι.toContinuousLinearMap u :=
      (ι.toContinuousLinearMap.hasFDerivAt (x := u)).const_add x
    have h2 : HasFDerivAt (fun z => φ z • ν) ((fderiv ℝ φ u).smulRight ν) u :=
      hφ_diff.hasFDerivAt.smul_const ν
    have h3 : HasFDerivAt Φ (ι.toContinuousLinearMap + (fderiv ℝ φ u).smulRight ν) u :=
      h1.add h2
    rw [h3.fderiv]
    simp
  have hfirst : ∀ u ∈ U_u, ∀ w : Space (n - 1),
      fderiv ℝ F (Φ u) (ι w) + fderiv ℝ φ u w * fderiv ℝ F (Φ u) ν = 0 := by
    intro u hu w
    have hF_diff : DifferentiableAt ℝ F (Φ u) :=
      (hF_cd.contDiffAt (hU_open.mem_nhds (hΦ_mem_U u hu))).differentiableAt (by simp)
    have hΦ_diff : DifferentiableAt ℝ Φ u :=
      (hΦ_cd_Uu.contDiffAt (hUu_open.mem_nhds hu)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (F ∘ Φ) ((fderiv ℝ F (Φ u)).comp (fderiv ℝ Φ u)) u :=
      hF_diff.hasFDerivAt.comp u hΦ_diff.hasFDerivAt
    have hloc : (F ∘ Φ) =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_u, hUu_open.mem_nhds hu, fun z hz => hF_Φ z hz⟩
    have hzero : HasFDerivAt (F ∘ Φ) (0 : Space (n - 1) →L[ℝ] ℝ) u :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).congr_of_eventuallyEq hloc
    have heq := hcomp.unique hzero
    have hval := congrArg (fun L : Space (n - 1) →L[ℝ] ℝ => L w) heq
    simp only [ContinuousLinearMap.comp_apply, zero_apply,
      hΦ_fderiv u hu w, map_add, map_smul, smul_eq_mul] at hval
    exact hval
  have hDφ0 : fderiv ℝ φ 0 = 0 := by
    ext w
    have h := hfirst 0 h0_Uu w
    rw [hΦ0, hDF_ι w, zero_add, hDF_ν] at h
    exact (mul_eq_zero.mp h).resolve_right hgn_pos.ne'
  have hDΦ0 : fderiv ℝ Φ 0 = ι.toContinuousLinearMap := by
    ext w
    rw [hΦ_fderiv 0 h0_Uu w, hDφ0]
    simp
  -- Differentiate hfirst at u = 0 to relate D²φ(0) and D²F(x)
  have hF_cd_x : ContDiffAt ℝ ∞ F x := hF_cd.contDiffAt (hU_open.mem_nhds hxU)
  have hDF_diff_x : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF_cd_x.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hφ_cd_0 : ContDiffAt ℝ ∞ φ 0 := hφ_cd_Uu.contDiffAt (hUu_open.mem_nhds h0_Uu)
  have hDφ_cd_0 : ContDiffAt ℝ ∞ (fderiv ℝ φ) 0 := hφ_cd_0.fderiv_right (m := ∞) (by simp)
  have hDφ_diff_0 : DifferentiableAt ℝ (fderiv ℝ φ) 0 := hDφ_cd_0.differentiableAt (by simp)
  have hΦ_diff_0 : DifferentiableAt ℝ Φ 0 :=
    (hΦ_cd_Uu.contDiffAt (hUu_open.mem_nhds h0_Uu)).differentiableAt (by simp)
  have hsecond : ∀ v w : Space (n - 1),
      fderiv ℝ (fderiv ℝ F) x (ι v) (ι w) + fderiv ℝ (fderiv ℝ φ) 0 v w * ‖g‖ = 0 := by
    intro v w
    have hDF_at_Φ0 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) (Φ 0) := by
      rw [hΦ0]
      exact hDF_diff_x.hasFDerivAt
    have hΦ_at_0 : HasFDerivAt Φ ι.toContinuousLinearMap 0 := by
      rw [← hDΦ0]
      exact hΦ_diff_0.hasFDerivAt
    have hDFΦ : HasFDerivAt (fun u => fderiv ℝ F (Φ u))
        ((fderiv ℝ (fderiv ℝ F) x).comp ι.toContinuousLinearMap) 0 :=
      hDF_at_Φ0.comp 0 hΦ_at_0
    have hterm1 : HasFDerivAt (fun u => fderiv ℝ F (Φ u) (ι w))
        ((ContinuousLinearMap.apply ℝ ℝ (ι w)).comp
          ((fderiv ℝ (fderiv ℝ F) x).comp ι.toContinuousLinearMap)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (ι w)).hasFDerivAt.comp 0 hDFΦ
    have hDφw : HasFDerivAt (fun u => fderiv ℝ φ u w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp 0 hDφ_diff_0.hasFDerivAt
    have hDFΦν : DifferentiableAt ℝ (fun u => fderiv ℝ F (Φ u) ν) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ ν).hasFDerivAt.comp 0 hDFΦ).differentiableAt
    have hterm2 := hDφw.mul hDFΦν.hasFDerivAt
    have hsum := hterm1.add hterm2
    have hloc : (fun u => fderiv ℝ F (Φ u) (ι w) + fderiv ℝ φ u w * fderiv ℝ F (Φ u) ν) =ᶠ[𝓝 0]
        fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_u, hUu_open.mem_nhds h0_Uu, fun z hz => hfirst z hz w⟩
    have hzero : HasFDerivAt
        (fun u => fderiv ℝ F (Φ u) (ι w) + fderiv ℝ φ u w * fderiv ℝ F (Φ u) ν)
        (0 : Space (n - 1) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) 0).congr_of_eventuallyEq hloc
    have heq := hsum.unique hzero
    have hval := congrArg (fun L : Space (n - 1) →L[ℝ] ℝ => L v) heq
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply,
      zero_apply, smul_eq_mul, hDφ0, hΦ0, hDF_ν, zero_mul,
      LinearIsometry.coe_toContinuousLinearMap] at hval
    linarith
  -- Injectivity of A = D²φ(0)
  let A : Space (n - 1) →L[ℝ] (Space (n - 1) →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ φ) 0
  have hA_inj : Function.Injective A := by
    intro v₁ v₂ hAv
    have hsub : A (v₁ - v₂) = 0 := by rw [map_sub, hAv, sub_self]
    have hι_zero : ι (v₁ - v₂) = 0 := by
      refine hHess_nd (ι (v₁ - v₂)) (hDF_ι (v₁ - v₂)) fun w' hw' => ?_
      have hw'_orth : ⟪w', ν⟫ = 0 := by
        rw [hDF_eq w', real_inner_comm] at hw'
        exact (mul_eq_zero.mp hw').resolve_left hgn_pos.ne'
      obtain ⟨w, rfl⟩ := hsurj w' hw'_orth
      have hsec := hsecond (v₁ - v₂) w
      have hAvw : A (v₁ - v₂) w = 0 := by rw [hsub]; rfl
      change fderiv ℝ (fderiv ℝ F) x (ι (v₁ - v₂)) (ι w) + A (v₁ - v₂) w * ‖g‖ = 0 at hsec
      rw [hAvw, zero_mul, add_zero] at hsec
      exact hsec
    have hdiff : v₁ - v₂ = 0 := ι.injective (by simpa [map_zero] using hι_zero)
    exact sub_eq_zero.mp hdiff
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := injective_norm_lower_bound (by omega : 1 ≤ n - 1) A hA_inj
  -- Strict differentiability of fderiv φ at 0 gives gradient monotonicity on a ball
  have hstrict : HasStrictFDerivAt (fderiv ℝ φ) A 0 :=
    hDφ_cd_0.hasStrictFDerivAt' hDφ_diff_0.hasFDerivAt (by simp)
  have hbound := hstrict.isLittleO.bound (half_pos hc₀_pos)
  rw [nhds_prod_eq] at hbound
  obtain ⟨s₁, hs₁, s₂, hs₂, hpair⟩ := Filter.eventually_prod_iff.mp hbound
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs₁ hs₂)
  obtain ⟨r_u, hru_pos, hru_sub⟩ := Metric.isOpen_iff.mp hUu_open 0 h0_Uu
  have hW₁_nhds : W₁ ∈ 𝓝 (0 : Space (n - 1)) ×ˢ 𝓝 (0 : ℝ) := by
    rw [← nhds_prod_eq]
    exact hW₁_open.mem_nhds h0_W₁
  obtain ⟨t₁, ht₁, t₂, ht₂, hW₁_prod⟩ := Filter.mem_prod_iff.mp hW₁_nhds
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp ht₁
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht₂
  let r : ℝ := min (min (r₁ / 2) (r_u / 3)) r₂
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have h2r_le_r1 : 2 * r ≤ r₁ := by
    have : r ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2r_lt_ru : 2 * r < r_u := by
    have : r ≤ r_u / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr_le_r2 : r ≤ r₂ := min_le_right _ _
  have hball_sub_Uu : Metric.ball (0 : Space (n - 1)) (2 * r) ⊆ U_u :=
    (Metric.ball_subset_ball h2r_lt_ru.le).trans hru_sub
  have hclosed_sub_Uu : Metric.closedBall (0 : Space (n - 1)) r ⊆ U_u :=
    (Metric.closedBall_subset_ball (by linarith : r < r_u)).trans hru_sub
  have hφ_cd_ball : ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) :=
    hφ_cd_Uu.mono hball_sub_Uu
  have hgrad_mono : ∀ u ∈ Metric.ball (0 : Space (n - 1)) (2 * r),
      ∀ v ∈ Metric.ball (0 : Space (n - 1)) (2 * r),
      (c₀ / 2) * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖ := by
    intro u hu v hv
    have hu1 : u ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball h2r_le_r1 hu
    have hv1 : v ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball h2r_le_r1 hv
    have hrem : ‖fderiv ℝ φ u - fderiv ℝ φ v - A (u - v)‖ ≤ (c₀ / 2) * ‖u - v‖ :=
      hpair (hr₁_sub hu1).1 (hr₁_sub hv1).2
    have htri : ‖A (u - v)‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖ +
        ‖fderiv ℝ φ u - fderiv ℝ φ v - A (u - v)‖ := by
      have heq : A (u - v) = (fderiv ℝ φ u - fderiv ℝ φ v) -
          (fderiv ℝ φ u - fderiv ℝ φ v - A (u - v)) := by abel
      calc ‖A (u - v)‖ = ‖(fderiv ℝ φ u - fderiv ℝ φ v) -
              (fderiv ℝ φ u - fderiv ℝ φ v - A (u - v))‖ := congrArg norm heq
        _ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖ +
              ‖fderiv ℝ φ u - fderiv ℝ φ v - A (u - v)‖ := norm_sub_le _ _
    linarith [hc₀_bound (u - v)]
  -- Define V and prove S ∩ V ⊆ Φ '' ball 0 (r / 2)
  let V : Set (Space n) :=
    (fun y => E.symm (y - x)) ⁻¹' (Metric.ball (0 : Space (n - 1)) (r / 2) ×ˢ Metric.ball (0 : ℝ) δ)
  have hV_open : IsOpen V :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (E.symm.continuous.comp (continuous_id.sub continuous_const))
  have hx_V : x ∈ V := by
    simp only [V, Set.mem_preimage, sub_self, map_zero, Set.mem_prod]
    exact ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self hδ_pos⟩
  have hSV_sub : S ∩ V ⊆ Φ '' Metric.ball (0 : Space (n - 1)) (r / 2) := by
    intro y ⟨hyS, hyV⟩
    let p : Space (n - 1) × ℝ := E.symm (y - x)
    have hp1 : p.1 ∈ Metric.ball (0 : Space (n - 1)) (r / 2) := hyV.1
    have hp2 : p.2 ∈ Metric.ball (0 : ℝ) δ := hyV.2
    have hp_W₁ : p ∈ W₁ := by
      apply hW₁_prod
      refine ⟨hr₂_sub (Metric.ball_subset_ball (by linarith : r / 2 ≤ r₂) hp1), hδ_sub hp2⟩
    have hy_eq : y = P p := by
      simp [P, p]
    have hy_U : y ∈ U := by
      rw [hy_eq]
      exact hp_W₁.2.1
    have hFy : F y = 0 := ((hSU y hy_U).mp hyS).1
    have he_p : e p = (p.1, 0) := by
      change (p.1, F (P p)) = (p.1, 0)
      rw [← hy_eq, hFy]
    have hp_eq : p = e.symm (p.1, 0) := by
      rw [← he_p, e.left_inv hp_W₁.1]
    have hp2_eq : p.2 = φ p.1 := congrArg Prod.snd hp_eq
    refine ⟨p.1, hp1, ?_⟩
    rw [hy_eq]
    change x + ι p.1 + φ p.1 • ν = x + E p
    rw [← hp2_eq, add_assoc, ← hE_apply p.1 p.2]
  -- Lipschitz bound on Φ over ball 0 (r / 2) and Hausdorff measure domination
  have hDφ_cont_cb : ContinuousOn (fderiv ℝ φ) (Metric.closedBall (0 : Space (n - 1)) r) :=
    (hφ_cd_Uu.continuousOn_fderiv_of_isOpen hUu_open (by simp)).mono hclosed_sub_Uu
  obtain ⟨L_real, hL_bound⟩ := (isCompact_closedBall (0 : Space (n - 1)) r).exists_bound_of_continuousOn hDφ_cont_cb
  let L : ℝ≥0 := Real.toNNReal (max L_real 0)
  have hφ_lip : LipschitzOnWith L φ (Metric.ball (0 : Space (n - 1)) (r / 2)) := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_ball 0 (r / 2))
    · intro u hu
      have hu' : u ∈ U_u := hclosed_sub_Uu (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
      exact (hφ_cd_Uu.contDiffAt (hUu_open.mem_nhds hu')).differentiableAt (by simp)
    · intro u hu
      have hu_cb : u ∈ Metric.closedBall (0 : Space (n - 1)) r :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu)
      have h1 : ‖fderiv ℝ φ u‖ ≤ L_real := hL_bound u hu_cb
      have h2 : ‖fderiv ℝ φ u‖ ≤ (L : ℝ) := by
        dsimp [L]
        exact (h1.trans (le_max_left _ _)).trans (le_max_left _ _)
      exact_mod_cast h2
  have hΦ_lip : LipschitzOnWith (1 + L) Φ (Metric.ball (0 : Space (n - 1)) (r / 2)) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro u hu v hv
    have hφ_sub : ‖φ u - φ v‖ ≤ (L : ℝ) * ‖u - v‖ :=
      lipschitzOnWith_iff_norm_sub_le.mp hφ_lip hu hv
    have hΦ_sub : Φ u - Φ v = ι (u - v) + (φ u - φ v) • ν := by
      simp only [Φ, map_sub, sub_smul]
      abel
    rw [hΦ_sub]
    calc ‖ι (u - v) + (φ u - φ v) • ν‖
        ≤ ‖ι (u - v)‖ + ‖(φ u - φ v) • ν‖ := norm_add_le _ _
      _ = ‖u - v‖ + ‖φ u - φ v‖ := by
          rw [ι.norm_map, norm_smul, hν_norm, mul_one]
      _ ≤ ‖u - v‖ + (L : ℝ) * ‖u - v‖ := by linarith
      _ = ((1 + L : ℝ≥0) : ℝ) * ‖u - v‖ := by push_cast; ring
  obtain ⟨C_haar, hC_haar⟩ := hausdorffMeasure_space_eq_smul_volume (n - 1)
  have hd_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  have hd_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    rw [← hd_eq]
    exact Nat.cast_nonneg (n - 1)
  let M : ℝ := ((1 + (L : ℝ)) ^ ((n : ℝ) - 1)) * (C_haar : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨V, ι, ν, φ, r, c₀ / 2, M, hV_open, hx_V, hr_pos, half_pos hc₀_pos, hM_pos,
    hν_norm, horth, hφ_cd_ball, hgrad_mono, hSV_sub, ?_⟩
  intro A _hA
  let B : Set (Space (n - 1)) := {u ∈ Metric.ball (0 : Space (n - 1)) (r / 2) | Φ u ∈ A}
  have hB_sub : B ⊆ Metric.ball (0 : Space (n - 1)) (r / 2) := fun u hu => hu.1
  have hSVA_sub : S ∩ V ∩ A ⊆ Φ '' B := by
    intro y ⟨hySV, hyA⟩
    obtain ⟨u, hu_ball, hu_eq⟩ := hSV_sub hySV
    exact ⟨u, ⟨hu_ball, hu_eq.symm ▸ hyA⟩, hu_eq⟩
  have hlip_B : LipschitzOnWith (1 + L) Φ B := hΦ_lip.mono hB_sub
  have hstep1 := hlip_B.hausdorffMeasure_image_le hd_nonneg
  have hstep2 : (Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (Space (n - 1))) B =
      (C_haar : ℝ≥0∞) * volume B := by
    rw [← hd_eq, hC_haar, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hconst_le : (((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((n : ℝ) - 1)) * (C_haar : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    have h1 : (((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((n : ℝ) - 1)) =
        ENNReal.ofReal ((1 + (L : ℝ)) ^ ((n : ℝ) - 1)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_nonneg]
      congr 1
      simp [ENNReal.ofReal_add, ENNReal.ofReal_coe_nnreal]
    have h2 : (C_haar : ℝ≥0∞) = ENNReal.ofReal (C_haar : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  calc Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V ∩ A)
      ≤ Measure.hausdorffMeasure ((n : ℝ) - 1) (Φ '' B) := measure_mono hSVA_sub
    _ ≤ (((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((n : ℝ) - 1)) *
          Measure.hausdorffMeasure ((n : ℝ) - 1) B := hstep1
    _ = (((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((n : ℝ) - 1)) * ((C_haar : ℝ≥0∞) * volume B) := by
        rw [hstep2]
    _ = ((((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((n : ℝ) - 1)) * (C_haar : ℝ≥0∞)) * volume B := by
        rw [mul_assoc]
    _ ≤ ENNReal.ofReal M * volume B := by gcongr
