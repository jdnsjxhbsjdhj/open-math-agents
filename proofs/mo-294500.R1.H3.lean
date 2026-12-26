import OMAReductions.R_mo_294500_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H3

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology

/-! Part 1: Local Lipschitz graph patch on a curved hypersurface -/

private lemma exists_graph_patch {n : ℕ} (hn : 2 ≤ n) {S : Set (Space n)}
    (hS : CurvedHypersurface S) :
    ∃ (Φ : Space (n - 1) → Space n) (π : Space n → Space (n - 1))
      (u₀ : Space (n - 1)) (r : ℝ),
      0 < r ∧ Measurable Φ ∧ ContinuousOn Φ (ball u₀ r) ∧ LipschitzWith 1 π ∧
      (∀ u ∈ ball u₀ r, Φ u ∈ S) ∧
      (∀ u ∈ ball u₀ r, π (Φ u) = u) ∧
      (∀ u ∈ ball u₀ r, ∀ v ∈ ball u₀ r, ‖Φ u - Φ v‖ ≤ 2 * ‖u - v‖) := by
  rcases hS with ⟨⟨x, hxS⟩, _, hloc⟩
  obtain ⟨U, F, G, hUopen, hxU, hFcd, hGcd, hFG, hCurv, hBdry⟩ := hloc x hxS
  set L : Space n →L[ℝ] ℝ := fderiv ℝ F x with hL_def
  have hLne : L ≠ 0 := hCurv.1
  set g : Space n := (InnerProductSpace.toDual ℝ (Space n)).symm L
  have hg_inner : ∀ w : Space n, ⟪g, w⟫ = L w := fun w => by
    change InnerProductSpace.toDual ℝ (Space n) g w = L w
    simp [g]
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hLne
    ext w
    rw [← hg_inner w, hg0, inner_zero_left, ContinuousLinearMap.zero_apply]
  have hg_norm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  set ν : Space n := ‖g‖⁻¹ • g with hν_def
  have hν_norm : ‖ν‖ = 1 := by
    simp [hν_def, norm_smul, inv_mul_cancel₀ hg_norm_pos.ne']
  have hLν : L ν = ‖g‖ := by
    rw [← hg_inner, hν_def, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hg_norm_pos.ne']
  set Ksub : Submodule ℝ (Space n) := LinearMap.ker L.toLinearMap
  have hK_dim : Module.finrank ℝ Ksub = n - 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have hrange : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 1 := by
      have hle : Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range L.toLinearMap)
      have hpos : 0 < Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
        refine Module.finrank_pos_iff.mpr ?_
        refine ⟨⟨L ν, LinearMap.mem_range_self L.toLinearMap ν⟩, 0, ?_⟩
        intro h0
        have : L ν = 0 := congrArg Subtype.val h0
        linarith [hLν, hg_norm_pos]
      omega
    have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    change Module.finrank ℝ (LinearMap.ker L.toLinearMap) = n - 1
    omega
  let bK := (stdOrthonormalBasis ℝ Ksub).reindex (finCongr hK_dim)
  let ι : Space (n - 1) →ₗᵢ[ℝ] Space n := Ksub.subtypeₗᵢ.comp bK.repr.symm.toLinearIsometry
  have hι_mem : ∀ u, ι u ∈ Ksub := fun u => (bK.repr.symm u).2
  have hLι : ∀ u, L (ι u) = 0 := fun u => hι_mem u
  have hι_range : ∀ v : Space n, L v = 0 → ∃ w : Space (n - 1), ι w = v := by
    intro v hv
    refine ⟨bK.repr ⟨v, hv⟩, ?_⟩
    simp [ι]
  let πL : Space n →L[ℝ] Space (n - 1) :=
    (bK.repr.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (Ksub.orthogonalProjectionOnto)
  let π : Space n → Space (n - 1) := fun y => πL (y - x)
  have hπL_norm : ‖πL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    simp only [one_mul, πL, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    change ‖bK.repr (Ksub.orthogonalProjectionOnto y)‖ ≤ ‖y‖
    rw [bK.repr.norm_map]
    exact Submodule.norm_orthogonalProjectionOnto_apply_le Ksub y
  have hπ_lip : LipschitzWith 1 π := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, π, ← map_sub, sub_sub_sub_cancel_right]
    calc ‖πL (y₁ - y₂)‖ ≤ ‖πL‖ * ‖y₁ - y₂‖ := πL.le_opNorm (y₁ - y₂)
      _ ≤ 1 * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hπL_norm (norm_nonneg _)
      _ = ‖y₁ - y₂‖ := one_mul _
  have hπ_eval : ∀ (u : Space (n - 1)) (t : ℝ), π (x + ι u + t • ν) = u := by
    intro u t
    have hsub : x + ι u + t • ν - x = ι u + t • ν := by abel
    have hν_orth : t • ν ∈ Ksubᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [inner_smul_right, hν_def, inner_smul_right, real_inner_comm, hg_inner]
      have : L z = 0 := hz
      rw [this, mul_zero, mul_zero]
    have hproj_ν : Ksub.orthogonalProjectionOnto (t • ν) = 0 :=
      (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr hν_orth
    have hproj_ι : Ksub.orthogonalProjectionOnto (ι u) = ⟨ι u, hι_mem u⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ι u, hι_mem u⟩
    have heq : (⟨ι u, hι_mem u⟩ : Ksub) = bK.repr.symm u := by
      ext
      rfl
    simp only [π, hsub, πL, ContinuousLinearMap.comp_apply, map_add, hproj_ν, map_zero, add_zero,
      hproj_ι, heq]
    simp
  let A : Space (n - 1) × ℝ →L[ℝ] Space n :=
    ι.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ) +
      (ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ).smulRight ν
  have hA_apply : ∀ p : Space (n - 1) × ℝ, A p = ι p.1 + p.2 • ν := fun p => by
    simp [A]
  let Ψ : Space (n - 1) × ℝ → Space (n - 1) × ℝ := fun p => (p.1, F (x + A p))
  have hF_cdAt : ContDiffAt ℝ ∞ F x := hFcd.contDiffAt (hUopen.mem_nhds hxU)
  have hF_strict : HasStrictFDerivAt F L x := hF_cdAt.hasStrictFDerivAt (by simp)
  have hG_cdAt : ContDiffAt ℝ ∞ G x := hGcd.contDiffAt (hUopen.mem_nhds hxU)
  have hG_fderiv : HasFDerivAt G (fderiv ℝ G x) x :=
    (hG_cdAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp_strict : HasStrictFDerivAt (fun p : Space (n - 1) × ℝ => F (x + A p))
      (L.comp A) (0, 0) := by
    have haff : HasStrictFDerivAt (fun p : Space (n - 1) × ℝ => x + A p) A (0, 0) := by
      simpa using (A.hasStrictFDerivAt (x := (0, 0))).const_add x
    have h0 : x + A (0, 0) = x := by simp [hA_apply]
    exact (h0 ▸ hF_strict).comp (0, 0) haff
  have hLA : L.comp A = ‖g‖ • ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ := by
    apply ContinuousLinearMap.ext
    intro p
    simp [hA_apply, map_add, hLι, map_smul, hLν, smul_eq_mul, mul_comm]
  let D_snd : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfUnit (Units.mk0 ‖g‖ hg_norm_pos.ne')).toContinuousLinearEquiv
  let D : (Space (n - 1) × ℝ) ≃L[ℝ] (Space (n - 1) × ℝ) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Space (n - 1))) D_snd
  have hΨ_strict : HasStrictFDerivAt Ψ (D : (Space (n - 1) × ℝ) →L[ℝ] (Space (n - 1) × ℝ)) (0, 0) := by
    have h1 : HasStrictFDerivAt (fun p : Space (n - 1) × ℝ => p.1)
        (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ) (0, 0) := hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun p : Space (n - 1) × ℝ => F (x + A p))
        (‖g‖ • ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ) (0, 0) := hLA ▸ hcomp_strict
    have hD : (ContinuousLinearMap.fst ℝ (Space (n - 1)) ℝ).prod
        (‖g‖ • ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ) =
        (D : (Space (n - 1) × ℝ) →L[ℝ] (Space (n - 1) × ℝ)) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, t⟩
      ext
      · simp [D]
      · change ‖g‖ * t = ‖g‖ * t; rfl
    exact hD ▸ h1.prodMk h2
  have hFx0 : F x = 0 := ((hFG x hxU).mp hxS).1
  have hΨ0 : Ψ (0, 0) = (0, 0) := by simp [Ψ, hA_apply, hFx0]
  let e := hΨ_strict.toOpenPartialHomeomorph Ψ
  let φ : Space (n - 1) → ℝ := fun u => (e.symm (u, 0)).2
  let Φ₀ : Space (n - 1) → Space n := fun u => x + ι u + φ u • ν
  have he_symm_strict : HasStrictFDerivAt e.symm
      (D.symm : (Space (n - 1) × ℝ) →L[ℝ] (Space (n - 1) × ℝ)) (0, 0) := by
    have hinv := hΨ_strict.to_localInverse
    rw [hΨ0, hΨ_strict.localInverse_def] at hinv
    exact hinv
  have hφ_strict : HasStrictFDerivAt φ (0 : Space (n - 1) →L[ℝ] ℝ) 0 := by
    have h0 := (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : Space (n - 1))).prodMk
      (hasStrictFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Space (n - 1)))
    have hcomp1 := he_symm_strict.comp (0 : Space (n - 1)) h0
    have hcomp := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := Space (n - 1)) (F := ℝ)
      (p := e.symm (0, 0))).comp (0 : Space (n - 1)) hcomp1
    have hzero : ((ContinuousLinearMap.snd ℝ (Space (n - 1)) ℝ).comp
        ((D.symm : (Space (n - 1) × ℝ) →L[ℝ] (Space (n - 1) × ℝ)).comp
          ((ContinuousLinearMap.id ℝ (Space (n - 1))).prod (0 : Space (n - 1) →L[ℝ] ℝ)))) = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      simp [D, D_snd]
    exact hzero ▸ hcomp
  have hφ0 : φ 0 = 0 := by
    have h1 := hΨ_strict.localInverse_apply_image
    rw [hΨ0, hΨ_strict.localInverse_def] at h1
    change (e.symm (0, 0)).2 = 0
    rw [h1]
  have hΦ₀0 : Φ₀ 0 = x := by simp [Φ₀, hφ0]
  have htarget_mem : (0, (0 : ℝ)) ∈ e.target := by
    rw [← hΨ0]
    exact hΨ_strict.image_mem_toOpenPartialHomeomorph_target
  have htarget_nhds : {u : Space (n - 1) | (u, (0 : ℝ)) ∈ e.target} ∈ 𝓝 (0 : Space (n - 1)) := by
    have hcont : Continuous (fun u : Space (n - 1) => (u, (0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget_mem)
  have hΦ₀_contAt : ContinuousAt Φ₀ 0 := by
    have hφ_contAt : ContinuousAt φ 0 := hφ_strict.continuousAt
    exact (continuousAt_const.add ι.continuous.continuousAt).add
      (hφ_contAt.smul continuousAt_const)
  have hU_nhds : Φ₀ ⁻¹' U ∈ 𝓝 (0 : Space (n - 1)) := by
    have hUx : U ∈ 𝓝 (Φ₀ 0) := by rw [hΦ₀0]; exact hUopen.mem_nhds hxU
    exact hΦ₀_contAt.preimage_mem_nhds hUx
  have hlip_nhds : ∀ᶠ p : Space (n - 1) × Space (n - 1) in 𝓝 (0, 0),
      ‖φ p.1 - φ p.2‖ ≤ 1 * ‖p.1 - p.2‖ := by
    have h := hφ_strict.isLittleO.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h] with p hp
    simpa using hp
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hlip_nhds
  obtain ⟨P₁, hP₁, P₂, hP₂, hP₁₂⟩ := hlip_nhds
  have hball_nhds : ({u | (u, (0 : ℝ)) ∈ e.target} ∩ (Φ₀ ⁻¹' U) ∩ {u | P₁ u} ∩ {u | P₂ u}) ∈
      𝓝 (0 : Space (n - 1)) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem htarget_nhds hU_nhds) hP₁) hP₂
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  have hΦ₀_contOn : ContinuousOn Φ₀ (ball 0 ρ) := by
    have hφ_contOn : ContinuousOn φ (ball 0 ρ) := by
      have h1 : ContinuousOn (fun u : Space (n - 1) => (u, (0 : ℝ))) (ball 0 ρ) :=
        (continuous_id.prodMk continuous_const).continuousOn
      have h2 : MapsTo (fun u : Space (n - 1) => (u, (0 : ℝ))) (ball 0 ρ) e.target := fun u hu =>
        (hρ_sub hu).1.1.1
      exact continuous_snd.comp_continuousOn (e.continuousOn_symm.comp h1 h2)
    exact (continuousOn_const.add ι.continuous.continuousOn).add
      (hφ_contOn.smul continuousOn_const)
  have hFΦ₀ : ∀ u ∈ ball 0 ρ, F (Φ₀ u) = 0 := by
    intro u hu
    have hmem : (u, (0 : ℝ)) ∈ e.target := (hρ_sub hu).1.1.1
    have hrt := e.right_inv hmem
    have hcoe : (e (e.symm (u, 0))) = Ψ (e.symm (u, 0)) := rfl
    rw [hcoe] at hrt
    have hfst : (e.symm (u, 0)).1 = u := congrArg Prod.fst hrt
    have hsnd : F (x + A (e.symm (u, 0))) = 0 := congrArg Prod.snd hrt
    have hAeq : x + A (e.symm (u, 0)) = Φ₀ u := by
      rw [hA_apply, hfst]
      simp [Φ₀, φ, add_assoc]
    rwa [hAeq] at hsnd
  have hΦ₀_U : ∀ u ∈ ball 0 ρ, Φ₀ u ∈ U := fun u hu => (hρ_sub hu).1.1.2
  have hΦ₀_lip : ∀ u ∈ ball 0 ρ, ∀ v ∈ ball 0 ρ, ‖Φ₀ u - Φ₀ v‖ ≤ 2 * ‖u - v‖ := by
    intro u hu v hv
    have hφ_uv : ‖φ u - φ v‖ ≤ ‖u - v‖ := by
      have := hP₁₂ (hρ_sub hu).1.2 (hρ_sub hv).2
      simpa using this
    have hdiff : Φ₀ u - Φ₀ v = ι (u - v) + (φ u - φ v) • ν := by
      simp only [Φ₀, map_sub, sub_smul]
      abel
    rw [hdiff]
    calc ‖ι (u - v) + (φ u - φ v) • ν‖
        ≤ ‖ι (u - v)‖ + ‖(φ u - φ v) • ν‖ := norm_add_le _ _
      _ = ‖u - v‖ + ‖φ u - φ v‖ := by rw [ι.norm_map, norm_smul, hν_norm, mul_one]
      _ ≤ ‖u - v‖ + ‖u - v‖ := by linarith
      _ = 2 * ‖u - v‖ := by ring
  have hG_nonneg : 0 ≤ G x := ((hFG x hxU).mp hxS).2
  have h_exists_pos : ∃ u₀ ∈ ball (0 : Space (n - 1)) ρ, 0 < G (Φ₀ u₀) := by
    rcases lt_or_eq_of_le hG_nonneg with hpos | hzero
    · exact ⟨0, mem_ball_self hρ_pos, by rwa [hΦ₀0]⟩
    · obtain ⟨v, hvL, hvG⟩ := hBdry hzero.symm
      obtain ⟨w, rfl⟩ := hι_range v hvL
      have hΦ₀_fderiv : HasFDerivAt Φ₀ ι.toContinuousLinearMap 0 := by
        have h1 : HasFDerivAt (fun u => x + ι u) ι.toContinuousLinearMap 0 :=
          (ι.toContinuousLinearMap.hasFDerivAt).const_add x
        have h2 : HasFDerivAt (fun u => φ u • ν) (0 : Space (n - 1) →L[ℝ] Space n) 0 := by
          simpa using hφ_strict.hasFDerivAt.smul_const ν
        have hsum : ι.toContinuousLinearMap + (0 : Space (n - 1) →L[ℝ] Space n) =
            ι.toContinuousLinearMap := add_zero _
        exact hsum ▸ h1.add h2
      let hGΦ : Space (n - 1) → ℝ := fun u => G (Φ₀ u)
      have hGΦ_fderiv : HasFDerivAt hGΦ
          ((fderiv ℝ G x).comp ι.toContinuousLinearMap) 0 := by
        have hGx : HasFDerivAt G (fderiv ℝ G x) (Φ₀ 0) := by rwa [hΦ₀0]
        exact hGx.comp 0 hΦ₀_fderiv
      let w' : Space (n - 1) := if 0 < fderiv ℝ G x (ι w) then w else -w
      have hw'_pos : 0 < fderiv ℝ G x (ι w') := by
        dsimp only [w']
        split_ifs with h
        · exact h
        · rw [map_neg, map_neg]
          have hlt : fderiv ℝ G x (ι w) < 0 := lt_of_le_of_ne (not_lt.mp h) hvG
          linarith
      have hcurve : HasDerivAt (fun t : ℝ => G (Φ₀ (t • w'))) (fderiv ℝ G x (ι w')) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => t • w') w' 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const w'
        have hGx : HasFDerivAt hGΦ
            ((fderiv ℝ G x).comp ι.toContinuousLinearMap) ((0 : ℝ) • w') := by
          simpa [zero_smul] using hGΦ_fderiv
        have hcomp := hGx.comp_hasDerivAt (0 : ℝ) hlin
        exact hcomp
      have htend := hcurve.tendsto_slope_zero_right
      have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          0 < (t⁻¹) • (G (Φ₀ (t • w')) - G (Φ₀ 0)) := by
        filter_upwards [htend.eventually (Ioi_mem_nhds hw'_pos)] with t ht
        simpa [zero_add, zero_smul] using ht
      have hev_ball : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t • w' ∈ ball (0 : Space (n - 1)) ρ := by
        have hcont : Continuous (fun t : ℝ => t • w') := continuous_id.smul continuous_const
        have hnhds : {t : ℝ | t • w' ∈ ball (0 : Space (n - 1)) ρ} ∈ 𝓝 (0 : ℝ) :=
          hcont.continuousAt.preimage_mem_nhds
            (by simpa using isOpen_ball.mem_nhds (mem_ball_self hρ_pos))
        exact nhdsWithin_le_nhds hnhds
      have hcomb := (hev_pos.and hev_ball).and self_mem_nhdsWithin
      obtain ⟨t, ⟨htpos_slope, htball⟩, htpos⟩ := hcomb.exists
      have hGt : 0 < G (Φ₀ (t • w')) := by
        rw [smul_eq_mul, hΦ₀0, ← hzero, sub_zero] at htpos_slope
        exact pos_of_mul_pos_right htpos_slope (inv_nonneg.mpr (le_of_lt htpos))
      exact ⟨t • w', htball, hGt⟩
  obtain ⟨u₀, hu₀_ball, hGu₀_pos⟩ := h_exists_pos
  have hGΦ_contAt : ContinuousAt (fun u => G (Φ₀ u)) u₀ :=
    (hGcd.continuousOn.continuousAt (hUopen.mem_nhds (hΦ₀_U u₀ hu₀_ball))).comp
      (hΦ₀_contOn.continuousAt (isOpen_ball.mem_nhds hu₀_ball))
  have hG_nhds : {u | 0 < G (Φ₀ u)} ∈ 𝓝 u₀ := hGΦ_contAt.preimage_mem_nhds (Ioi_mem_nhds hGu₀_pos)
  have hboth : ball (0 : Space (n - 1)) ρ ∩ {u | 0 < G (Φ₀ u)} ∈ 𝓝 u₀ :=
    Filter.inter_mem (isOpen_ball.mem_nhds hu₀_ball) hG_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hboth
  classical
  let Φ : Space (n - 1) → Space n := fun u => if u ∈ ball u₀ r then Φ₀ u else x
  have hΦ_contOn : ContinuousOn Φ (ball u₀ r) :=
    (hΦ₀_contOn.mono (fun u hu => (hr_sub hu).1)).congr (fun u hu => if_pos hu)
  have hΦ_meas : Measurable Φ := by
    refine measurable_of_isOpen fun V hV => ?_
    have hpre : Φ ⁻¹' V = (ball u₀ r ∩ Φ₀ ⁻¹' V) ∪ ((ball u₀ r)ᶜ ∩ {u | x ∈ V}) := by
      ext u
      by_cases hu : u ∈ ball u₀ r
      · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, Φ, hu, ite_true,
          true_and, not_true_eq_false, false_and, or_false]
      · simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Φ,
          hu, ite_false, false_and, not_false_eq_true, true_and, false_or]
    rw [hpre]
    have h1 : IsOpen (ball u₀ r ∩ Φ₀ ⁻¹' V) :=
      (hΦ₀_contOn.mono (fun u hu => (hr_sub hu).1)).isOpen_inter_preimage isOpen_ball hV
    have h2 : MeasurableSet ((ball u₀ r)ᶜ ∩ {u | x ∈ V}) := by
      by_cases hxV : x ∈ V
      · simp [hxV, isOpen_ball.measurableSet.compl]
      · simp [hxV]
    exact h1.measurableSet.union h2
  refine ⟨Φ, π, u₀, r, hr_pos, hΦ_meas, hΦ_contOn, hπ_lip, ?_, ?_, ?_⟩
  · intro u hu
    simp only [Φ, if_pos hu]
    have huρ : u ∈ ball 0 ρ := (hr_sub hu).1
    have hGu : 0 < G (Φ₀ u) := (hr_sub hu).2
    exact (hFG (Φ₀ u) (hΦ₀_U u huρ)).mpr ⟨hFΦ₀ u huρ, hGu.le⟩
  · intro u hu
    simp only [Φ, if_pos hu]
    exact hπ_eval u (φ u)
  · intro u hu v hv
    simp only [Φ, if_pos hu, if_pos hv]
    exact hΦ₀_lip u (hr_sub hu).1 v (hr_sub hv).1

/-! Part 2: Measure comparison, kernel K, and dual estimate -/

private noncomputable def kernel {n : ℕ} (Φ : Space (n - 1) → Space n)
    (B : Set (Space (n - 1))) (x : Space n) : ℂ :=
  ∫ u in B, Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I)

private lemma norm_kernel_le {n : ℕ} {Φ : Space (n - 1) → Space n}
    {B : Set (Space (n - 1))} (x : Space n) :
    ‖kernel Φ B x‖ ≤ (volume B).toReal := by
  unfold kernel
  calc ‖∫ u in B, Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I)‖
      ≤ ∫ u in B, ‖Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ in B, (1 : ℝ) := by
        congr 1; ext u; exact Complex.norm_exp_ofReal_mul_I _
    _ = (volume B).toReal := by simp [Measure.real]

private lemma continuous_kernel {n : ℕ} {Φ : Space (n - 1) → Space n}
    {B : Set (Space (n - 1))} (hΦ_meas : Measurable Φ) (hB_fin : volume B < ⊤) :
    Continuous (kernel Φ B) := by
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  refine continuous_of_dominated (μ := volume.restrict B)
    (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro x
    have hcont : Continuous (fun y : Space n =>
        Complex.exp (↑(-2 * Real.pi * ⟪x, y⟫) * Complex.I)) := by
      fun_prop
    exact (hcont.measurable.comp hΦ_meas).aestronglyMeasurable
  · intro x
    filter_upwards with u
    rw [Complex.norm_exp_ofReal_mul_I]
  · filter_upwards with u
    fun_prop

private lemma map_volume_le_hausdorff {n : ℕ} (hn : 2 ≤ n)
    {Φ : Space (n - 1) → Space n} {π : Space n → Space (n - 1)}
    {S : Set (Space n)} {B : Set (Space (n - 1))}
    (hB_meas : MeasurableSet B) (hΦ_meas : Measurable Φ)
    (hπ_lip : LipschitzWith 1 π)
    (hΦS : ∀ u ∈ B, Φ u ∈ S) (hπΦ : ∀ u ∈ B, π (Φ u) = u) :
    Measure.map Φ (volume.restrict B) ≤
      (Measure.addHaarScalarFactor (volume : Measure (Space (n - 1)))
        (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)) : ℝ≥0∞) •
        (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S := by
  have hdim : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set cH : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (Space (n - 1)))
    (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ))
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.map_apply hΦ_meas hE, Measure.restrict_apply (hΦ_meas hE)]
  have hvol : (volume : Measure (Space (n - 1))) =
      (cH : ℝ≥0∞) • Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (n - 1),
      Measure.euclideanHausdorffMeasure_def (n - 1), ENNReal.smul_def]
  rw [hvol, Measure.smul_apply, smul_eq_mul, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hE, hdim]
  gcongr
  have hsub : Φ ⁻¹' E ∩ B ⊆ π '' (E ∩ S) := by
    intro u ⟨huE, huB⟩
    exact ⟨Φ u, ⟨huE, hΦS u huB⟩, hπΦ u huB⟩
  calc Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ) (Φ ⁻¹' E ∩ B)
      ≤ Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ) (π '' (E ∩ S)) := measure_mono hsub
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ ((n - 1 : ℕ) : ℝ) *
          Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ) (E ∩ S) :=
        hπ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg _) (E ∩ S)
    _ = Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ) (E ∩ S) := by simp

private lemma dual_bound_schwartz {n : ℕ} (hn : 2 ≤ n) {p q : ℝ≥0∞} (hq : 1 ≤ q)
    {S : Set (Space n)} (hEst : RestrictionEstimate p q S)
    {Φ : Space (n - 1) → Space n} {π : Space n → Space (n - 1)}
    {u₀ : Space (n - 1)} {r : ℝ} (hr : 0 < r)
    (hΦ_meas : Measurable Φ) (hπ_lip : LipschitzWith 1 π)
    (hΦS : ∀ u ∈ ball u₀ r, Φ u ∈ S) (hπΦ : ∀ u ∈ ball u₀ r, π (Φ u) = u) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : SchwartzMap (Space n) ℂ,
      ENNReal.ofReal ‖∫ x, (f x) * kernel Φ (ball u₀ r) x‖ ≤
        ENNReal.ofReal C₁ * eLpNorm (f : Space n → ℂ) p volume := by
  rcases hEst with ⟨C, hC_pos, hC⟩
  set B := ball u₀ r
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ := measure_ball_lt_top
  set cH : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (Space (n - 1)))
    (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ))
  have hmap := map_volume_le_hausdorff hn hB_meas hΦ_meas hπ_lip hΦS hπΦ
  set factor1 : ℝ≥0∞ := (cH : ℝ≥0∞) ^ (1 / q).toReal
  set factor2 : ℝ≥0∞ := (volume B) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)
  have hf1_lt : factor1 < ⊤ := ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  have h_exp_nonneg : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp
    · have hq_ge : (1 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono hq_top hq
      have hq_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_ge
      simp only [ENNReal.toReal_one, div_one, sub_nonneg, div_le_one hq_pos]
      exact hq_ge
  have hf2_lt : factor2 < ⊤ := ENNReal.rpow_lt_top_of_nonneg h_exp_nonneg hB_fin.ne
  set C₁ : ℝ := factor2.toReal * factor1.toReal * C + 1
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun f => ?_⟩
  have hf_int : Integrable (f : Space n → ℂ) volume := f.integrable
  have hFf_cont : Continuous (𝓕 (f : Space n → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  -- Fubini: ∫ u in B, 𝓕 f (Φ u) = ∫ x, f x * K x
  have hfub : ∫ u in B, 𝓕 (f : Space n → ℂ) (Φ u) = ∫ x, f x * kernel Φ B x := by
    have hint_prod : Integrable (Function.uncurry fun u x =>
        Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I) * f x)
        ((volume.restrict B).prod volume) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun u x =>
          Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I) * f x)
          ((volume.restrict B).prod volume) := by
        have hm1 : Measurable (fun p : Space (n - 1) × Space n =>
            Complex.exp (↑(-2 * Real.pi * ⟪p.2, Φ p.1⟫) * Complex.I)) := by
          have hinner : Measurable (fun p : Space (n - 1) × Space n => ⟪p.2, Φ p.1⟫) :=
            measurable_snd.inner (hΦ_meas.comp measurable_fst)
          exact Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp (hinner.const_mul (-2 * Real.pi))).mul_const
              Complex.I)
        have hm2 : Measurable (fun p : Space (n - 1) × Space n => f p.2) :=
          f.continuous.measurable.comp measurable_snd
        exact (hm1.mul hm2).aestronglyMeasurable
      refine Integrable.mono' (g := fun p : Space (n - 1) × Space n => ‖f p.2‖) ?_ hmeas ?_
      · exact (hf_int.norm.comp_snd (volume.restrict B))
      · filter_upwards with ⟨u, x⟩
        dsimp only [Function.uncurry]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ∫ u in B, 𝓕 (f : Space n → ℂ) (Φ u)
        = ∫ u in B, ∫ x, Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I) * f x := by
          congr 1; ext u; rw [Real.fourier_eq']; rfl
      _ = ∫ x, ∫ u in B, Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I) * f x :=
          integral_integral_swap hint_prod
      _ = ∫ x, f x * kernel Φ B x := by
          congr 1; ext x
          rw [integral_mul_const, mul_comm, kernel]
  -- Chain L^1 <= L^q on B <= Hausdorff L^q on S <= C * L^p
  have h1 : ENNReal.ofReal ‖∫ x, f x * kernel Φ B x‖ ≤
      eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) 1 (volume.restrict B) := by
    rw [← hfub]
    have hnorm_le : ‖∫ u in B, 𝓕 (f : Space n → ℂ) (Φ u)‖ ≤
        ∫ u in B, ‖𝓕 (f : Space n → ℂ) (Φ u)‖ := norm_integral_le_integral_norm _
    have h_int_B : Integrable (fun u => 𝓕 (f : Space n → ℂ) (Φ u)) (volume.restrict B) := by
      refine Integrable.mono' (g := fun _ => ∫ x, ‖f x‖) (integrable_const _)
        (hFf_cont.measurable.comp hΦ_meas).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.fourier_eq']
      calc ‖∫ x, Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I) • f x‖
          ≤ ∫ x, ‖Complex.exp (↑(-2 * Real.pi * ⟪x, Φ u⟫) * Complex.I) • f x‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ x, ‖f x‖ := by
            congr 1; ext x
            rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ENNReal.ofReal ‖∫ u in B, 𝓕 (f : Space n → ℂ) (Φ u)‖
        ≤ ENNReal.ofReal (∫ u in B, ‖𝓕 (f : Space n → ℂ) (Φ u)‖) :=
          ENNReal.ofReal_le_ofReal hnorm_le
      _ = ∫⁻ u in B, ‖𝓕 (f : Space n → ℂ) (Φ u)‖ₑ :=
          ofReal_integral_norm_eq_lintegral_enorm h_int_B
      _ = eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) 1 (volume.restrict B) := by
          rw [eLpNorm_one_eq_lintegral_enorm]; rfl
  have h2 : eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) 1 (volume.restrict B) ≤
      eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) q (volume.restrict B) * factor2 := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) hq
      (hFf_cont.measurable.comp hΦ_meas).aestronglyMeasurable
    simpa [factor2, Measure.restrict_apply_univ] using this
  have h3 : eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) q (volume.restrict B) ≤
      factor1 * eLpNorm (𝓕 (f : Space n → ℂ)) q
        ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) := by
    calc eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) q (volume.restrict B)
        = eLpNorm (𝓕 (f : Space n → ℂ)) q (Measure.map Φ (volume.restrict B)) :=
          (eLpNorm_map_measure hFf_cont.aestronglyMeasurable hΦ_meas.aemeasurable).symm
      _ ≤ eLpNorm (𝓕 (f : Space n → ℂ)) q
            ((cH : ℝ≥0∞) • (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) :=
          eLpNorm_mono_measure _ hmap
      _ ≤ factor1 • eLpNorm (𝓕 (f : Space n → ℂ)) q
            ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) :=
          eLpNorm_smul_measure_le _ _ _ _
      _ = factor1 * eLpNorm (𝓕 (f : Space n → ℂ)) q
            ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) := rfl
  have hconst : factor2 * factor1 * ENNReal.ofReal C ≤ ENNReal.ofReal C₁ := by
    rw [← ENNReal.ofReal_toReal hf2_lt.ne, ← ENNReal.ofReal_toReal hf1_lt.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simp only [C₁]; linarith)
  calc ENNReal.ofReal ‖∫ x, f x * kernel Φ B x‖
      ≤ eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) 1 (volume.restrict B) := h1
    _ ≤ eLpNorm (𝓕 (f : Space n → ℂ) ∘ Φ) q (volume.restrict B) * factor2 := h2
    _ ≤ (factor1 * eLpNorm (𝓕 (f : Space n → ℂ)) q
          ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S)) * factor2 := by gcongr
    _ ≤ (factor1 * (ENNReal.ofReal C * eLpNorm (f : Space n → ℂ) p volume)) * factor2 := by
        gcongr; exact hC f
    _ = (factor2 * factor1 * ENNReal.ofReal C) * eLpNorm (f : Space n → ℂ) p volume := by ring
    _ ≤ ENNReal.ofReal C₁ * eLpNorm (f : Space n → ℂ) p volume := by gcongr

private lemma dual_bound_compact {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {K : Space n → ℂ} {A C₁ : ℝ} (hA : 0 ≤ A) (hC₁ : 0 < C₁)
    (hK_cont : Continuous K) (hK_bdd : ∀ x, ‖K x‖ ≤ A)
    (hSch : ∀ f : SchwartzMap (Space n) ℂ,
      ENNReal.ofReal ‖∫ x, f x * K x‖ ≤ ENNReal.ofReal C₁ * eLpNorm (f : Space n → ℂ) p volume) :
    ∀ g : Space n → ℂ, HasCompactSupport g → Continuous g →
      ENNReal.ofReal ‖∫ x, g x * K x‖ ≤ ENNReal.ofReal C₁ * eLpNorm g p volume := by
  intro g hg_supp hg_cont
  by_cases htop : eLpNorm g p volume = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁).ne']
    exact le_top
  set T := tsupport g
  have hT_meas : MeasurableSet T := isClosed_tsupport g |>.measurableSet
  have hT_fin : volume T < ⊤ := hg_supp.measure_lt_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  set V : ℝ := (volume T).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  set M_err : ℝ := V * A + C₁ * (V + 1) + 1
  have hM_pos : 0 < M_err := by positivity
  set ε : ℝ := (δ : ℝ) / (2 * M_err)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨h, hh_cd, hh_dist, hh_supp_sub⟩ :=
    hg_cont.exists_contDiff_approx ⊤ (ε := fun _ => ε) continuous_const (fun _ => hε_pos)
  have hh_supp : HasCompactSupport h := hg_supp.mono hh_supp_sub
  let hS : SchwartzMap (Space n) ℂ := hh_supp.toSchwartzMap hh_cd
  have hhS_eq : (hS : Space n → ℂ) = h := by
    ext x; exact hh_supp.toSchwartzMap_toFun hh_cd x
  have hdiff_zero : ∀ x ∉ T, g x - h x = 0 := by
    intro x hx
    have hxg : g x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hxh : h x = 0 := by
      by_contra hne
      exact hx (subset_tsupport g (hh_supp_sub hne))
    simp [hxg, hxh]
  have hdiff_norm : ∀ x, ‖g x - h x‖ ≤ ε := fun x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hh_dist x).le
  have hgK_int : Integrable (fun x => g x * K x) volume :=
    (hg_cont.mul hK_cont).integrable_of_hasCompactSupport hg_supp.mul_right
  have hhK_int : Integrable (fun x => h x * K x) volume :=
    (hh_cd.continuous.mul hK_cont).integrable_of_hasCompactSupport hh_supp.mul_right
  have hint_diff : ‖∫ x, g x * K x‖ ≤ ‖∫ x, h x * K x‖ + ε * V * A := by
    have hsub : (∫ x, g x * K x) - (∫ x, h x * K x) = ∫ x, (g x - h x) * K x := by
      rw [← integral_sub hgK_int hhK_int]
      congr 1; ext x; ring
    have hbound : ‖∫ x, (g x - h x) * K x‖ ≤ ε * V * A := by
      calc ‖∫ x, (g x - h x) * K x‖
          ≤ ∫ x, ‖(g x - h x) * K x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, T.indicator (fun _ => ε * A) x := by
            have hind_int : Integrable (T.indicator (fun _ : Space n => ε * A)) volume :=
              (integrable_indicator_iff hT_meas).mpr (integrableOn_const hT_fin.ne)
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hind_int (Filter.Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ T
            · dsimp only
              rw [Set.indicator_of_mem hx, norm_mul]
              exact mul_le_mul (hdiff_norm x) (hK_bdd x) (norm_nonneg _) hε_pos.le
            · dsimp only
              rw [Set.indicator_of_notMem hx, hdiff_zero x hx, zero_mul, norm_zero]
        _ = ε * A * V := by
            rw [integral_indicator hT_meas, setIntegral_const, smul_eq_mul, mul_comm]
            rfl
        _ = ε * V * A := by ring
    calc ‖∫ x, g x * K x‖
        = ‖(∫ x, h x * K x) + ((∫ x, g x * K x) - (∫ x, h x * K x))‖ := by abel_nf
      _ ≤ ‖∫ x, h x * K x‖ + ‖(∫ x, g x * K x) - (∫ x, h x * K x)‖ := norm_add_le _ _
      _ ≤ ‖∫ x, h x * K x‖ + ε * V * A := by rw [hsub]; linarith
  have hlp_diff : eLpNorm (h - g) p volume ≤ ENNReal.ofReal (ε * (V + 1)) := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · calc eLpNorm (h - g) ⊤ volume
          ≤ ENNReal.ofReal ε := eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => by
            simpa [Pi.sub_apply, dist_eq_norm] using (hh_dist x).le)
        _ ≤ ENNReal.ofReal (ε * (V + 1)) := ENNReal.ofReal_le_ofReal (by nlinarith)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hp_top
      have h1_le_p : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      have hbound : eLpNorm (h - g) p volume ≤ ENNReal.ofReal ε * (volume T) ^ (1 / p.toReal) := by
        have h' := eLpNorm_sub_le_of_dist_bdd volume hp_top hT_meas hε_pos.le
          (fun x => (hh_dist x).le) (hh_supp_sub.trans (subset_tsupport g)) (subset_tsupport g)
        exact h'
      have hVp : (volume T) ^ (1 / p.toReal) ≤ ENNReal.ofReal (V + 1) := by
        rw [← ENNReal.ofReal_toReal hT_fin.ne]
        change (ENNReal.ofReal V) ^ (1 / p.toReal) ≤ ENNReal.ofReal (V + 1)
        by_cases hV1 : V ≤ 1
        · calc (ENNReal.ofReal V) ^ (1 / p.toReal)
              ≤ (ENNReal.ofReal 1) ^ (1 / p.toReal) :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hV1) (by positivity)
            _ = ENNReal.ofReal 1 := by simp
            _ ≤ ENNReal.ofReal (V + 1) := ENNReal.ofReal_le_ofReal (by linarith)
        · push Not at hV1
          have h1p : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ h1_le_p (by positivity)
          rw [ENNReal.ofReal_rpow_of_pos (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by
            calc V ^ (1 / p.toReal) ≤ V ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1.le h1p
              _ = V := Real.rpow_one V
              _ ≤ V + 1 := by linarith)
      calc eLpNorm (h - g) p volume
          ≤ ENNReal.ofReal ε * (volume T) ^ (1 / p.toReal) := hbound
        _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (V + 1) := by gcongr
        _ = ENNReal.ofReal (ε * (V + 1)) := (ENNReal.ofReal_mul hε_pos.le).symm
  have hlp_h : eLpNorm h p volume ≤ eLpNorm g p volume + ENNReal.ofReal (ε * (V + 1)) := by
    have hsplit : h = (h - g) + g := by ext x; simp
    calc eLpNorm h p volume
        = eLpNorm ((h - g) + g) p volume := by rw [← hsplit]
      _ ≤ eLpNorm (h - g) p volume + eLpNorm g p volume :=
          eLpNorm_add_le (hh_cd.continuous.sub hg_cont).aestronglyMeasurable
            hg_cont.aestronglyMeasurable hp
      _ = eLpNorm g p volume + eLpNorm (h - g) p volume := add_comm _ _
      _ ≤ eLpNorm g p volume + ENNReal.ofReal (ε * (V + 1)) := by gcongr
  have hSch_h : ENNReal.ofReal ‖∫ x, h x * K x‖ ≤ ENNReal.ofReal C₁ * eLpNorm h p volume := by
    simpa [hhS_eq] using hSch hS
  have herr_le : ENNReal.ofReal (ε * V * A) + ENNReal.ofReal C₁ * ENNReal.ofReal (ε * (V + 1)) ≤
      (δ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hreal : ε * V * A + C₁ * (ε * (V + 1)) ≤ (δ : ℝ) := by
      have h1 : ε * V * A + C₁ * (ε * (V + 1)) = ε * (V * A + C₁ * (V + 1)) := by ring
      rw [h1]
      have h2 : V * A + C₁ * (V + 1) ≤ M_err := by simp only [M_err]; linarith
      calc ε * (V * A + C₁ * (V + 1))
          ≤ ε * M_err := mul_le_mul_of_nonneg_left h2 hε_pos.le
        _ = (δ : ℝ) / 2 := by simp only [ε]; field_simp [hM_pos.ne']
        _ ≤ (δ : ℝ) := by linarith [NNReal.coe_nonneg δ]
    exact (ENNReal.ofReal_le_ofReal hreal).trans (by simp)
  calc ENNReal.ofReal ‖∫ x, g x * K x‖
      ≤ ENNReal.ofReal (‖∫ x, h x * K x‖ + ε * V * A) := ENNReal.ofReal_le_ofReal hint_diff
    _ = ENNReal.ofReal ‖∫ x, h x * K x‖ + ENNReal.ofReal (ε * V * A) :=
        ENNReal.ofReal_add (norm_nonneg _) (by positivity)
    _ ≤ ENNReal.ofReal C₁ * eLpNorm h p volume + ENNReal.ofReal (ε * V * A) := by gcongr
    _ ≤ ENNReal.ofReal C₁ * (eLpNorm g p volume + ENNReal.ofReal (ε * (V + 1))) +
          ENNReal.ofReal (ε * V * A) := by gcongr
    _ = ENNReal.ofReal C₁ * eLpNorm g p volume +
          (ENNReal.ofReal (ε * V * A) + ENNReal.ofReal C₁ * ENNReal.ofReal (ε * (V + 1))) := by
        rw [mul_add]; abel
    _ ≤ ENNReal.ofReal C₁ * eLpNorm g p volume + (δ : ℝ≥0∞) := by gcongr

private lemma dual_bound_weighted {n : ℕ} {p : ℝ≥0∞}
    {K : Space n → ℂ} {A C₁ : ℝ} (hA : 0 ≤ A)
    (hK_cont : Continuous K) (hK_bdd : ∀ x, ‖K x‖ ≤ A)
    (hComp : ∀ g : Space n → ℂ, HasCompactSupport g → Continuous g →
      ENNReal.ofReal ‖∫ x, g x * K x‖ ≤ ENNReal.ofReal C₁ * eLpNorm g p volume)
    {w : Space n → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_int : Integrable w volume) :
    ENNReal.ofReal (∫ x, ‖K x‖ ^ 2 * w x) ≤
      ENNReal.ofReal C₁ * eLpNorm (fun x => starRingEnd ℂ (K x) * (w x : ℂ)) p volume := by
  have hint_Kw : Integrable (fun x => ‖K x‖ ^ 2 * w x) volume := by
    refine Integrable.mono' (g := fun x => A ^ 2 * w x) (hw_int.const_mul (A ^ 2))
      ((hK_cont.norm.pow 2).mul hw_cont).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (K x), hK_bdd x]) (hK_bdd x)) (hw_nn x)
  have h_ball_le : ∀ m : ℕ,
      ENNReal.ofReal (∫ x in closedBall (0 : Space n) ((m : ℝ) + 1), ‖K x‖ ^ 2 * w x) ≤
        ENNReal.ofReal C₁ * eLpNorm (fun x => starRingEnd ℂ (K x) * (w x : ℂ)) p volume := by
    intro m
    let χ : ContDiffBump (0 : Space n) :=
      ⟨(m : ℝ) + 1, 2 * ((m : ℝ) + 1), by positivity, by linarith⟩
    let g : Space n → ℂ := fun x => starRingEnd ℂ (K x) * (w x : ℂ) * (χ x : ℂ)
    have hg_supp : HasCompactSupport g := by
      have hχC : HasCompactSupport (fun x => (χ x : ℂ)) :=
        χ.hasCompactSupport.comp_left Complex.ofReal_zero
      exact hχC.mul_left
    have hg_cont : Continuous g :=
      ((Complex.continuous_conj.comp hK_cont).mul (Complex.continuous_ofReal.comp hw_cont)).mul
        (Complex.continuous_ofReal.comp χ.continuous)
    have hprod : ∀ x, g x * K x = ((‖K x‖ ^ 2 * w x * χ x : ℝ) : ℂ) := by
      intro x
      have hconj : starRingEnd ℂ (K x) * K x = ((‖K x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc g x * K x = (starRingEnd ℂ (K x) * K x) * (w x : ℂ) * (χ x : ℂ) := by
            simp only [g]; ring
        _ = ((‖K x‖ ^ 2 : ℝ) : ℂ) * (w x : ℂ) * (χ x : ℂ) := by rw [hconj]
        _ = ((‖K x‖ ^ 2 * w x * χ x : ℝ) : ℂ) := by push_cast; ring
    have hint_gK : ‖∫ x, g x * K x‖ = ∫ x, ‖K x‖ ^ 2 * w x * χ x := by
      simp_rw [hprod]
      have hcomm : (∫ x, ((‖K x‖ ^ 2 * w x * χ x : ℝ) : ℂ)) =
          ((∫ x, ‖K x‖ ^ 2 * w x * χ x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm (by
          refine Integrable.mono' hint_Kw
            (((hK_cont.norm.pow 2).mul hw_cont).mul χ.continuous).aestronglyMeasurable ?_
          filter_upwards with x
          change ‖‖K x‖ ^ 2 * w x * χ x‖ ≤ ‖K x‖ ^ 2 * w x
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x)) χ.nonneg)]
          exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hw_nn x)) χ.le_one)
      rw [hcomm, Complex.norm_real, Real.norm_of_nonneg]
      exact integral_nonneg fun x => mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x)) χ.nonneg
    have hball_le_chi : ∫ x in closedBall (0 : Space n) ((m : ℝ) + 1), ‖K x‖ ^ 2 * w x ≤
        ∫ x, ‖K x‖ ^ 2 * w x * χ x := by
      rw [← integral_indicator isClosed_closedBall.measurableSet]
      refine integral_mono (hint_Kw.indicator isClosed_closedBall.measurableSet) ?_ fun x => ?_
      · refine Integrable.mono' hint_Kw
          (((hK_cont.norm.pow 2).mul hw_cont).mul χ.continuous).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x)) χ.nonneg)]
        exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hw_nn x)) χ.le_one
      · by_cases hx : x ∈ closedBall (0 : Space n) ((m : ℝ) + 1)
        · rw [Set.indicator_of_mem hx, χ.one_of_mem_closedBall hx, mul_one]
        · rw [Set.indicator_of_notMem hx]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x)) χ.nonneg
    have hlp_le : eLpNorm g p volume ≤
        eLpNorm (fun x => starRingEnd ℂ (K x) * (w x : ℂ)) p volume := by
      refine eLpNorm_mono fun x => ?_
      change ‖starRingEnd ℂ (K x) * (w x : ℂ) * (χ x : ℂ)‖ ≤ ‖starRingEnd ℂ (K x) * (w x : ℂ)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_right (norm_nonneg _) χ.le_one
    calc ENNReal.ofReal (∫ x in closedBall (0 : Space n) ((m : ℝ) + 1), ‖K x‖ ^ 2 * w x)
        ≤ ENNReal.ofReal (∫ x, ‖K x‖ ^ 2 * w x * χ x) := ENNReal.ofReal_le_ofReal hball_le_chi
      _ = ENNReal.ofReal ‖∫ x, g x * K x‖ := by rw [hint_gK]
      _ ≤ ENNReal.ofReal C₁ * eLpNorm g p volume := hComp g hg_supp hg_cont
      _ ≤ ENNReal.ofReal C₁ * eLpNorm (fun x => starRingEnd ℂ (K x) * (w x : ℂ)) p volume := by
          gcongr
  have htend_real : Filter.Tendsto
      (fun m : ℕ => ∫ x in closedBall (0 : Space n) ((m : ℝ) + 1), ‖K x‖ ^ 2 * w x)
      Filter.atTop (𝓝 (∫ x, ‖K x‖ ^ 2 * w x)) := by
    simp_rw [← integral_indicator isClosed_closedBall.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖K x‖ ^ 2 * w x)
      (fun m => (hint_Kw.indicator isClosed_closedBall.measurableSet).aestronglyMeasurable)
      hint_Kw (fun m => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ closedBall (0 : Space n) ((m : ℝ) + 1)
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (sq_nonneg _) (hw_nn x)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      have hx : x ∈ closedBall (0 : Space n) ((m : ℝ) + 1) := by
        rw [mem_closedBall, dist_zero_right]
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      rw [Set.indicator_of_mem hx]
  have htend : Filter.Tendsto
      (fun m : ℕ => ENNReal.ofReal (∫ x in closedBall (0 : Space n) ((m : ℝ) + 1), ‖K x‖ ^ 2 * w x))
      Filter.atTop (𝓝 (ENNReal.ofReal (∫ x, ‖K x‖ ^ 2 * w x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  exact le_of_tendsto htend (Filter.Eventually.of_forall h_ball_le)

/-! Part 3: Gaussian energy identity and two-sided linear growth -/

private noncomputable def energy {n : ℕ} (Φ : Space (n - 1) → Space n)
    (B : Set (Space (n - 1))) (R : ℝ) : ℝ :=
  ∫ x : Space n, ‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)

private lemma integrable_gaussian_real {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Space n => Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin n) (b := (a : ℂ)) (by simpa using ha) 0 0
  refine hc.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero]
  have : Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2) = ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma energy_eq_double_integral {n : ℕ} {Φ : Space (n - 1) → Space n}
    {B : Set (Space (n - 1))} (hΦ_meas : Measurable Φ) (hB_fin : volume B < ⊤)
    {R : ℝ} (hR : 0 < R) :
    energy Φ B R = R ^ n * ∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) := by
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  have hgauss_int : Integrable (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) volume := by
    have : (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) =
        (fun x : Space n => Real.exp (-(Real.pi / R ^ 2) * ‖x‖ ^ 2)) := by
      ext x; congr 1; ring
    rw [this]
    exact integrable_gaussian_real (by positivity)
  let F : Space n × (Space (n - 1) × Space (n - 1)) → ℂ := fun ⟨x, u, v⟩ =>
    Complex.exp (-(↑Real.pi / ↑R ^ 2 : ℂ) * ↑‖x‖ ^ 2 +
      (↑(-2 * Real.pi) * Complex.I) * ↑⟪Φ u - Φ v, x⟫)
  have hF_norm : ∀ x u v, ‖F (x, u, v)‖ = Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) := by
    intro x u v
    simp only [F, Complex.exp_add, norm_mul]
    have h1 : ‖Complex.exp (-(↑Real.pi / ↑R ^ 2 : ℂ) * ↑‖x‖ ^ 2)‖ =
        Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) := by
      have : -(↑Real.pi / ↑R ^ 2 : ℂ) * ↑‖x‖ ^ 2 = ↑(-Real.pi * ‖x‖ ^ 2 / R ^ 2) := by
        push_cast; ring
      rw [this, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : ‖Complex.exp ((↑(-2 * Real.pi) * Complex.I) * ↑⟪Φ u - Φ v, x⟫)‖ = 1 := by
      have : (↑(-2 * Real.pi) * Complex.I) * ↑⟪Φ u - Φ v, x⟫ =
          ↑(-2 * Real.pi * ⟪Φ u - Φ v, x⟫) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, h2, mul_one]
  have hF_int : Integrable F (volume.prod ((volume.restrict B).prod (volume.restrict B))) := by
    have hmeas : AEStronglyMeasurable F
        (volume.prod ((volume.restrict B).prod (volume.restrict B))) := by
      have hm_norm : Measurable (fun p : Space n × (Space (n - 1) × Space (n - 1)) =>
          -(↑Real.pi / ↑R ^ 2 : ℂ) * ↑‖p.1‖ ^ 2) :=
        (Complex.continuous_ofReal.measurable.comp measurable_fst.norm).pow_const 2 |>.const_mul _
      have hm_inn : Measurable (fun p : Space n × (Space (n - 1) × Space (n - 1)) =>
          (↑(-2 * Real.pi) * Complex.I) * ↑⟪Φ p.2.1 - Φ p.2.2, p.1⟫) := by
        have hsub : Measurable (fun p : Space n × (Space (n - 1) × Space (n - 1)) =>
            Φ p.2.1 - Φ p.2.2) :=
          (hΦ_meas.comp (measurable_fst.comp measurable_snd)).sub
            (hΦ_meas.comp (measurable_snd.comp measurable_snd))
        exact (Complex.continuous_ofReal.measurable.comp (hsub.inner measurable_fst)).const_mul _
      exact (Complex.continuous_exp.measurable.comp (hm_norm.add hm_inn)).aestronglyMeasurable
    refine Integrable.mono' (g := fun p => Real.exp (-Real.pi * ‖p.1‖ ^ 2 / R ^ 2)) ?_ hmeas ?_
    · exact hgauss_int.comp_fst ((volume.restrict B).prod (volume.restrict B))
    · filter_upwards with ⟨x, u, v⟩
      exact (hF_norm x u v).le
  have hstep1 : ((energy Φ B R : ℝ) : ℂ) =
      ∫ x : Space n, ∫ p : Space (n - 1) × Space (n - 1), F (x, p)
        ∂((volume.restrict B).prod (volume.restrict B)) := by
    unfold energy
    have hint_en : Integrable (fun x : Space n =>
        ‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) volume := by
      refine Integrable.mono' (hgauss_int.const_mul ((volume B).toReal ^ 2))
        (((continuous_kernel hΦ_meas hB_fin).norm.pow 2).mul
          (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).div_const _))).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [norm_nonneg (kernel Φ B x), norm_kernel_le (Φ := Φ) (B := B) x])
          (norm_kernel_le x))
        (Real.exp_pos _).le
    change Complex.ofRealCLM
        (∫ x : Space n, ‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_en]
    change (∫ x : Space n, ((‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) : ℝ) : ℂ)) = _
    congr 1; ext x
    have hconjK : starRingEnd ℂ (kernel Φ B x) =
        ∫ v in B, Complex.exp (↑(2 * Real.pi * ⟪x, Φ v⟫) * Complex.I) := by
      unfold kernel
      rw [← integral_conj]
      congr 1; ext v
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hKsq : ((‖kernel Φ B x‖ ^ 2 : ℝ) : ℂ) =
        ∫ u in B, ∫ v in B,
          Complex.exp (↑(-2 * Real.pi * ⟪Φ u - Φ v, x⟫) * Complex.I) := by
      have h1 : ((‖kernel Φ B x‖ ^ 2 : ℝ) : ℂ) = kernel Φ B x * starRingEnd ℂ (kernel Φ B x) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, hconjK, kernel, ← integral_mul_const]
      congr 1; ext u
      rw [← integral_const_mul]
      congr 1; ext v
      rw [← Complex.exp_add]
      congr 1
      rw [inner_sub_left, real_inner_comm (Φ u) x, real_inner_comm (Φ v) x]
      push_cast; ring
    have hexp_mul : ((‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) : ℝ) : ℂ) =
        ∫ u in B, ∫ v in B, F (x, u, v) := by
      rw [Complex.ofReal_mul, hKsq, ← integral_mul_const]
      congr 1; ext u
      rw [← integral_mul_const]
      congr 1; ext v
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hexp_mul]
    have hprod_x : Integrable (fun p : Space (n - 1) × Space (n - 1) => F (x, p))
        ((volume.restrict B).prod (volume.restrict B)) := by
      have hm : Measurable (fun p : Space (n - 1) × Space (n - 1) => F (x, p)) := by
        have hsub : Measurable (fun p : Space (n - 1) × Space (n - 1) => Φ p.1 - Φ p.2) :=
          (hΦ_meas.comp measurable_fst).sub (hΦ_meas.comp measurable_snd)
        have hinn : Measurable (fun p : Space (n - 1) × Space (n - 1) =>
            (↑(-2 * Real.pi) * Complex.I) * ↑⟪Φ p.1 - Φ p.2, x⟫) :=
          (Complex.continuous_ofReal.measurable.comp (hsub.inner measurable_const)).const_mul _
        exact Complex.continuous_exp.measurable.comp (measurable_const.add hinn)
      refine Integrable.mono' (g := fun _ => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2))
        (integrable_const _) hm.aestronglyMeasurable ?_
      filter_upwards with ⟨u, v⟩
      exact (hF_norm x u v).le
    exact (integral_prod _ hprod_x).symm
  have hswap : (∫ x : Space n, (∫ p : Space (n - 1) × Space (n - 1), F (x, p)
        ∂((volume.restrict B).prod (volume.restrict B)))) =
      ∫ p : Space (n - 1) × Space (n - 1), (∫ x : Space n, F (x, p))
        ∂((volume.restrict B).prod (volume.restrict B)) := by
    have hF_unc : Integrable (Function.uncurry fun x p => F (x, p))
        (volume.prod ((volume.restrict B).prod (volume.restrict B))) := by
      have heq : (Function.uncurry fun x p => F (x, p)) = F := by
        ext ⟨x, p⟩; rfl
      rw [heq]; exact hF_int
    exact integral_integral_swap (f := fun x p => F (x, p)) hF_unc
  have hinner : ∀ p : Space (n - 1) × Space (n - 1),
      (∫ x : Space n, F (x, p)) =
        ((R ^ n * Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2) : ℝ) : ℂ) := by
    intro ⟨u, v⟩
    have hb : 0 < ((Real.pi / R ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    have hG := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Space n) hb
      ((↑(-2 * Real.pi) * Complex.I) : ℂ) (Φ u - Φ v)
    have hF_eq : (fun x : Space n => F (x, u, v)) =
        (fun x : Space n => Complex.exp (-((Real.pi / R ^ 2 : ℝ) : ℂ) * ↑‖x‖ ^ 2 +
          (↑(-2 * Real.pi) * Complex.I) * ↑⟪Φ u - Φ v, x⟫)) := by
      ext x; simp [F]
    rw [hF_eq, hG]
    have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    rw [hfin]
    have h1 : ((Real.pi : ℂ) / ((Real.pi / R ^ 2 : ℝ) : ℂ)) ^ ((n : ℂ) / 2) = ((R ^ n : ℝ) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / ((Real.pi / R ^ 2 : ℝ) : ℂ) = ((R ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        field_simp [hpi, hR']
      have hc : ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, hc, ← Complex.ofReal_cpow (by positivity)]
      congr 1
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      have hexp : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have h2 : Complex.exp ((↑(-2 * Real.pi) * Complex.I) ^ 2 * ↑‖Φ u - Φ v‖ ^ 2 /
        (4 * ((Real.pi / R ^ 2 : ℝ) : ℂ))) =
        ((Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      push_cast
      rw [mul_pow, Complex.I_sq]
      field_simp [hpi, hR']
      ring
    rw [h1, h2, ← Complex.ofReal_mul]
  have hreal_int : Integrable (fun p : Space (n - 1) × Space (n - 1) =>
      Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2))
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hm : Measurable (fun p : Space (n - 1) × Space (n - 1) =>
        Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2)) :=
      Real.continuous_exp.measurable.comp
        ((((hΦ_meas.comp measurable_fst).sub (hΦ_meas.comp measurable_snd)).norm.pow_const 2).const_mul _)
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1) hm.aestronglyMeasurable ?_
    filter_upwards with ⟨u, v⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2 := by positivity
      linarith)
  have hfinal : ((energy Φ B R : ℝ) : ℂ) =
      ((R ^ n * ∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) : ℝ) : ℂ) := by
    rw [hstep1, hswap]
    simp_rw [hinner]
    have hcomm : (∫ p : Space (n - 1) × Space (n - 1),
          ((R ^ n * Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2) : ℝ) : ℂ)
          ∂((volume.restrict B).prod (volume.restrict B))) =
        ((∫ p : Space (n - 1) × Space (n - 1),
          R ^ n * Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2)
          ∂((volume.restrict B).prod (volume.restrict B)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hreal_int.const_mul (R ^ n))
    rw [hcomm, integral_const_mul, integral_prod _ hreal_int]
  exact Complex.ofReal_inj.mp hfinal

private lemma energy_le {n : ℕ} (hn : 2 ≤ n)
    {Φ : Space (n - 1) → Space n} {π : Space n → Space (n - 1)}
    {B : Set (Space (n - 1))} (hB_meas : MeasurableSet B)
    (hΦ_meas : Measurable Φ) (hB_fin : volume B < ⊤)
    (hπ_lip : LipschitzWith 1 π) (hπΦ : ∀ u ∈ B, π (Φ u) = u)
    {R : ℝ} (hR : 0 < R) :
    energy Φ B R ≤ (volume B).toReal * R := by
  rw [energy_eq_double_integral hΦ_meas hB_fin hR]
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  have hinner_int : ∀ u : Space (n - 1),
      Integrable (fun v => Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2)) (volume.restrict B) := by
    intro u
    have hm : Measurable (fun v : Space (n - 1) =>
        Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2)) := by
      have hcont : Continuous (fun y : Space n =>
          Real.exp (-Real.pi * R ^ 2 * ‖Φ u - y‖ ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))
      exact hcont.measurable.comp hΦ_meas
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1) hm.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2 := by positivity
      linarith)
  have hinner_le : ∀ u ∈ B,
      (∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2)) ≤ (R ^ (n - 1))⁻¹ := by
    intro u hu
    have hgauss_sub : Integrable (fun v : Space (n - 1) =>
        Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2)) volume := by
      have h0 := integrable_gaussian_real (n := n - 1) (a := Real.pi * R ^ 2) (by positivity)
      have heq : (fun v : Space (n - 1) => Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2)) =
          (fun v => Real.exp (-(Real.pi * R ^ 2) * ‖v - u‖ ^ 2)) := by
        ext v; rw [norm_sub_rev]
      rw [heq]
      exact h0.comp_sub_right u
    have h1 : (∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2)) ≤
        ∫ v in B, Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2) := by
      refine setIntegral_mono_on (hinner_int u) hgauss_sub.integrableOn hB_meas fun v hv => ?_
      apply Real.exp_le_exp.mpr
      have hdist : ‖u - v‖ ≤ ‖Φ u - Φ v‖ := by
        have hlip := hπ_lip.dist_le_mul (Φ u) (Φ v)
        simpa [hπΦ u hu, hπΦ v hv, dist_eq_norm] using hlip
      have hsq : ‖u - v‖ ^ 2 ≤ ‖Φ u - Φ v‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u - v), norm_nonneg (Φ u - Φ v)]) hdist
      have hprod : Real.pi * R ^ 2 * ‖u - v‖ ^ 2 ≤ Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have h2 : (∫ v in B, Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2)) ≤
        ∫ v : Space (n - 1), Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2) :=
      setIntegral_le_integral hgauss_sub (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have h3 : (∫ v : Space (n - 1), Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2)) =
        (R ^ (n - 1))⁻¹ := by
      have hshift : (∫ v : Space (n - 1), Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2)) =
          ∫ w : Space (n - 1), Real.exp (-(Real.pi * R ^ 2) * ‖w‖ ^ 2) := by
        have heq : (fun v : Space (n - 1) => Real.exp (-(Real.pi * R ^ 2) * ‖u - v‖ ^ 2)) =
            (fun v => Real.exp (-(Real.pi * R ^ 2) * ‖v - u‖ ^ 2)) := by
          ext v; rw [norm_sub_rev]
        rw [heq]
        exact integral_sub_right_eq_self
          (fun w : Space (n - 1) => Real.exp (-(Real.pi * R ^ 2) * ‖w‖ ^ 2)) u
      rw [hshift, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
        finrank_euclideanSpace_fin]
      have hdiv : Real.pi / (Real.pi * R ^ 2) = (R ^ 2)⁻¹ := by
        field_simp [Real.pi_ne_zero, hR.ne']
      rw [hdiv, Real.inv_rpow (by positivity), ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      have hexp : ((2 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) / 2) = ((n - 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    exact (h1.trans h2).trans h3.le
  have houter_int : Integrable (fun u => ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2))
      (volume.restrict B) := by
    have hreal_int : Integrable (fun p : Space (n - 1) × Space (n - 1) =>
        Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2))
        ((volume.restrict B).prod (volume.restrict B)) := by
      have hm : Measurable (fun p : Space (n - 1) × Space (n - 1) =>
          Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2)) :=
        Real.continuous_exp.measurable.comp
          ((((hΦ_meas.comp measurable_fst).sub (hΦ_meas.comp measurable_snd)).norm.pow_const 2).const_mul _)
      refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1) hm.aestronglyMeasurable ?_
      filter_upwards with ⟨u, v⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2 := by positivity
        linarith)
    exact hreal_int.integral_prod_left
  have houter_le : (∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2)) ≤
      (volume B).toReal * (R ^ (n - 1))⁻¹ := by
    calc (∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2))
        ≤ ∫ _ in B, (R ^ (n - 1))⁻¹ :=
          setIntegral_mono_on houter_int (integrableOn_const hB_fin.ne) hB_meas hinner_le
      _ = (volume B).toReal * (R ^ (n - 1))⁻¹ := by simp [Measure.real]
  calc R ^ n * (∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2))
      ≤ R ^ n * ((volume B).toReal * (R ^ (n - 1))⁻¹) :=
        mul_le_mul_of_nonneg_left houter_le (pow_nonneg hR.le _)
    _ = (volume B).toReal * R := by
        have hpow : R ^ n = R ^ (n - 1) * R := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        rw [hpow]
        field_simp [pow_ne_zero (n - 1) hR.ne']

private lemma energy_ge {n : ℕ} (hn : 2 ≤ n)
    {Φ : Space (n - 1) → Space n} {u₀ : Space (n - 1)} {r : ℝ} (hr : 0 < r)
    (hΦ_meas : Measurable Φ)
    (hΦ_lip : ∀ u ∈ ball u₀ r, ∀ v ∈ ball u₀ r, ‖Φ u - Φ v‖ ≤ 2 * ‖u - v‖) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ R : ℝ, max 1 (1 / r) ≤ R →
      c₁ * R ≤ energy Φ (ball u₀ r) R := by
  set B := ball u₀ r
  set Bhalf := ball u₀ (r / 2)
  have hB_fin : volume B < ⊤ := measure_ball_lt_top
  have hBhalf_fin : volume Bhalf < ⊤ := measure_ball_lt_top
  have hBhalf_sub : Bhalf ⊆ B := ball_subset_ball (by linarith)
  have hBhalf_pos : 0 < (volume Bhalf).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume u₀ (by positivity)).ne' hBhalf_fin.ne
  have hB1_pos : 0 < (volume (ball (0 : Space (n - 1)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  haveI : Nontrivial (Space (n - 1)) := by
    have h0 : 0 < n - 1 := by omega
    refine ⟨⟨0, EuclideanSpace.single ⟨0, h0⟩ 1, ?_⟩⟩
    intro h
    have := congrArg (fun v : Space (n - 1) => v ⟨0, h0⟩) h
    simp at this
  set c₁ : ℝ := Real.exp (-Real.pi) * (volume (ball (0 : Space (n - 1)) 1)).toReal *
      (volume Bhalf).toReal / (2 : ℝ) ^ (n - 1)
  have hc₁_pos : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁_pos, fun R hR_ge => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR_ge)
  have hR_inv : 1 / (2 * R) ≤ r / 2 := by
    have h1 : 1 / r ≤ R := le_trans (le_max_right _ _) hR_ge
    have h2 : 1 ≤ R * r := (div_le_iff₀ hr).mp h1
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  rw [energy_eq_double_integral hΦ_meas hB_fin hR_pos]
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  have hreal_int : Integrable (fun p : Space (n - 1) × Space (n - 1) =>
      Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2))
      ((volume.restrict B).prod (volume.restrict B)) := by
    have hm : Measurable (fun p : Space (n - 1) × Space (n - 1) =>
        Real.exp (-Real.pi * R ^ 2 * ‖Φ p.1 - Φ p.2‖ ^ 2)) :=
      Real.continuous_exp.measurable.comp
        ((((hΦ_meas.comp measurable_fst).sub (hΦ_meas.comp measurable_snd)).norm.pow_const 2).const_mul _)
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1) hm.aestronglyMeasurable ?_
    filter_upwards with ⟨u, v⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2 := by positivity
      linarith)
  have houter_int : Integrable (fun u => ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2))
      (volume.restrict B) := hreal_int.integral_prod_left
  have hinner_ge : ∀ u ∈ Bhalf,
      Real.exp (-Real.pi) * (1 / (2 * R)) ^ (n - 1) *
        (volume (ball (0 : Space (n - 1)) 1)).toReal ≤
      ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) := by
    intro u hu
    have huB : u ∈ B := hBhalf_sub hu
    set Bu := ball u (1 / (2 * R))
    have hBu_sub : Bu ⊆ B := by
      intro v hv
      rw [mem_ball] at hv hu ⊢
      calc dist v u₀ ≤ dist v u + dist u u₀ := dist_triangle v u u₀
        _ < 1 / (2 * R) + r / 2 := add_lt_add hv hu
        _ ≤ r / 2 + r / 2 := by gcongr
        _ = r := add_halves r
    have hinner_int_u : Integrable (fun v => Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2))
        (volume.restrict B) := by
      have hm : Measurable (fun v : Space (n - 1) =>
          Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2)) := by
        have hcont : Continuous (fun y : Space n =>
            Real.exp (-Real.pi * R ^ 2 * ‖Φ u - y‖ ^ 2)) :=
          Real.continuous_exp.comp
            (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))
        exact hcont.measurable.comp hΦ_meas
      refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrable_const 1) hm.aestronglyMeasurable ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2 := by positivity
        linarith)
    have hvol_Bu : (volume Bu).toReal =
        (1 / (2 * R)) ^ (n - 1) * (volume (ball (0 : Space (n - 1)) 1)).toReal := by
      rw [Measure.addHaar_ball volume u (by positivity), finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hstep1 : ∫ v in Bu, Real.exp (-Real.pi) ≤
        ∫ v in Bu, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (IntegrableOn.mono_set hinner_int_u hBu_sub) isOpen_ball.measurableSet fun v hv => ?_
      apply Real.exp_le_exp.mpr
      have hvB : v ∈ B := hBu_sub hv
      have hdist : ‖u - v‖ ≤ 1 / (2 * R) := by
        rw [mem_ball, dist_comm, dist_eq_norm] at hv
        exact hv.le
      have hΦdist : ‖Φ u - Φ v‖ ≤ 1 / R := by
        calc ‖Φ u - Φ v‖ ≤ 2 * ‖u - v‖ := hΦ_lip u huB v hvB
          _ ≤ 2 * (1 / (2 * R)) := by linarith
          _ = 1 / R := by field_simp [hR_pos.ne']
      have hsq : R ^ 2 * ‖Φ u - Φ v‖ ^ 2 ≤ 1 := by
        have h1 : R * ‖Φ u - Φ v‖ ≤ 1 := by
          calc R * ‖Φ u - Φ v‖ ≤ R * (1 / R) := mul_le_mul_of_nonneg_left hΦdist hR_pos.le
            _ = 1 := by field_simp [hR_pos.ne']
        have h2 : (R * ‖Φ u - Φ v‖) ^ 2 ≤ 1 ^ 2 :=
          sq_le_sq' (by nlinarith [norm_nonneg (Φ u - Φ v)]) h1
        nlinarith
      nlinarith [Real.pi_pos]
    have hstep2 : ∫ v in Bu, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) ≤
        ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) :=
      setIntegral_mono_set hinner_int_u
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hBu_sub)
    calc Real.exp (-Real.pi) * (1 / (2 * R)) ^ (n - 1) *
            (volume (ball (0 : Space (n - 1)) 1)).toReal
        = (volume Bu).toReal * Real.exp (-Real.pi) := by rw [hvol_Bu]; ring
      _ = ∫ _ in Bu, Real.exp (-Real.pi) := by simp [Measure.real]
      _ ≤ ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) := hstep1.trans hstep2
  have houter_ge : (volume Bhalf).toReal * (Real.exp (-Real.pi) * (1 / (2 * R)) ^ (n - 1) *
        (volume (ball (0 : Space (n - 1)) 1)).toReal) ≤
      ∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) := by
    have h1 : ∫ _ in Bhalf, (Real.exp (-Real.pi) * (1 / (2 * R)) ^ (n - 1) *
          (volume (ball (0 : Space (n - 1)) 1)).toReal) ≤
        ∫ u in Bhalf, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) :=
      setIntegral_mono_on (integrableOn_const hBhalf_fin.ne)
        (IntegrableOn.mono_set houter_int hBhalf_sub) isOpen_ball.measurableSet hinner_ge
    have h2 : ∫ u in Bhalf, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) ≤
        ∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) :=
      setIntegral_mono_set houter_int
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hBhalf_sub)
    simpa [Measure.real] using h1.trans h2
  calc c₁ * R
      = R ^ n * ((volume Bhalf).toReal * (Real.exp (-Real.pi) * (1 / (2 * R)) ^ (n - 1) *
          (volume (ball (0 : Space (n - 1)) 1)).toReal)) := by
        have hpow : R ^ n = R ^ (n - 1) * R := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        simp only [c₁, hpow, one_div, inv_pow, mul_pow]
        field_simp [pow_ne_zero (n - 1) hR_pos.ne']
    _ ≤ R ^ n * ∫ u in B, ∫ v in B, Real.exp (-Real.pi * R ^ 2 * ‖Φ u - Φ v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left houter_ge (pow_nonneg hR_pos.le _)

/-! Part 4: Elementary pointwise bound for dyadic Gaussian-annulus sums -/

private noncomputable def bumpH (B t : ℝ) : ℝ :=
  t * (Real.exp (-Real.pi * t ^ 2 / B ^ 2) - Real.exp (-Real.pi * t ^ 2))

private lemma bumpH_nonneg {B t : ℝ} (hB : 2 ≤ B) (ht : 0 ≤ t) : 0 ≤ bumpH B t := by
  unfold bumpH
  refine mul_nonneg ht (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
  have hB1 : 1 ≤ B ^ 2 := by nlinarith
  have hnum : 0 ≤ Real.pi * t ^ 2 := by positivity
  have hdiv : Real.pi * t ^ 2 / B ^ 2 ≤ Real.pi * t ^ 2 := div_le_self hnum hB1
  have heq : -Real.pi * t ^ 2 / B ^ 2 = -(Real.pi * t ^ 2 / B ^ 2) := by ring
  rw [heq]; linarith

private lemma bumpH_small_bounds {B t : ℝ} (hB : 2 ≤ B) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    (1 / 2 : ℝ) * t ^ 3 ≤ bumpH B t ∧ bumpH B t ≤ 4 * t ^ 3 := by
  have hBpos : 0 < B := by linarith
  have hBsq : 4 ≤ B ^ 2 := by nlinarith
  have hfac : (3 / 4 : ℝ) ≤ 1 - 1 / B ^ 2 := by
    have : 1 / B ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hBsq
    linarith
  set y : ℝ := Real.pi * (1 - 1 / B ^ 2) * t ^ 2
  have hy_nn : 0 ≤ y := by
    have : 0 ≤ 1 - 1 / B ^ 2 := by linarith
    positivity
  have hy_le1 : y ≤ 1 := by
    have h1 : 1 - 1 / B ^ 2 ≤ 1 := by
      have : 0 ≤ 1 / B ^ 2 := by positivity
      linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have : y ≤ Real.pi * 1 * (1 / 4) := by
      dsimp only [y]
      have h0 : Real.pi * (1 - 1 / B ^ 2) ≤ Real.pi * 1 := by nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos, sq_nonneg t]
    linarith
  have hy_ge : 2 * t ^ 2 ≤ y := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h0 : (2 : ℝ) ≤ Real.pi * (1 - 1 / B ^ 2) := by nlinarith
    dsimp only [y]
    nlinarith [sq_nonneg t]
  have hfactor : Real.exp (-Real.pi * t ^ 2 / B ^ 2) - Real.exp (-Real.pi * t ^ 2) =
      Real.exp (-Real.pi * t ^ 2 / B ^ 2) * (1 - Real.exp (-y)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    dsimp only [y]
    field_simp [hBpos.ne']
    ring
  have hexp_ge_half : (1 / 2 : ℝ) ≤ Real.exp (-Real.pi * t ^ 2 / B ^ 2) := by
    have h1 : -(1 / 2 : ℝ) ≤ -Real.pi * t ^ 2 / B ^ 2 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
      have hnum : Real.pi * t ^ 2 ≤ 1 := by nlinarith [Real.pi_pos]
      have hdiv : Real.pi * t ^ 2 / B ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have heq : -Real.pi * t ^ 2 / B ^ 2 = -(Real.pi * t ^ 2 / B ^ 2) := by ring
      rw [heq]; linarith
    have h2 : (-Real.pi * t ^ 2 / B ^ 2) + 1 ≤ Real.exp (-Real.pi * t ^ 2 / B ^ 2) :=
      Real.add_one_le_exp _
    linarith
  have hexp_le_one : Real.exp (-Real.pi * t ^ 2 / B ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Real.pi * t ^ 2 / B ^ 2 := by positivity
      have heq : -Real.pi * t ^ 2 / B ^ 2 = -(Real.pi * t ^ 2 / B ^ 2) := by ring
      rw [heq]; linarith)
  have h1sub_le : 1 - Real.exp (-y) ≤ y := by
    have := Real.add_one_le_exp (-y)
    linarith
  have h1sub_ge : y / 2 ≤ 1 - Real.exp (-y) := by
    have h1 : 1 ≤ (1 - y / 2) * (1 + y) := by nlinarith
    have h2 : (1 - y / 2) * (1 + y) ≤ (1 - y / 2) * Real.exp y :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (by linarith)
    have h3 : 1 ≤ (1 - y / 2) * Real.exp y := h1.trans h2
    have h4 : Real.exp (-y) ≤ 1 - y / 2 := by
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp y := Real.exp_pos y
      rw [inv_le_iff_one_le_mul₀' hexp_pos]
      linarith
    linarith
  unfold bumpH
  rw [hfactor]
  constructor
  · have hprod : (1 / 2 : ℝ) * t ^ 2 ≤
        Real.exp (-Real.pi * t ^ 2 / B ^ 2) * (1 - Real.exp (-y)) := by
      have : (1 / 2 : ℝ) * (y / 2) ≤
          Real.exp (-Real.pi * t ^ 2 / B ^ 2) * (1 - Real.exp (-y)) :=
        mul_le_mul hexp_ge_half h1sub_ge (by linarith) (by positivity)
      linarith
    nlinarith
  · have hy_le_4 : y ≤ 4 * t ^ 2 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h1 : 1 - 1 / B ^ 2 ≤ 1 := by
        have : 0 ≤ 1 / B ^ 2 := by positivity
        linarith
      have h0 : Real.pi * (1 - 1 / B ^ 2) ≤ 4 := by nlinarith [Real.pi_pos]
      dsimp only [y]
      nlinarith [sq_nonneg t]
    have hprod : Real.exp (-Real.pi * t ^ 2 / B ^ 2) * (1 - Real.exp (-y)) ≤ 4 * t ^ 2 := by
      have hnn : 0 ≤ 1 - Real.exp (-y) := by linarith
      calc Real.exp (-Real.pi * t ^ 2 / B ^ 2) * (1 - Real.exp (-y))
          ≤ 1 * y := mul_le_mul hexp_le_one h1sub_le hnn zero_le_one
        _ ≤ 4 * t ^ 2 := by linarith
    nlinarith

private lemma bumpH_large_step {B t : ℝ} (hB : 2 ≤ B) (ht : B ≤ t) :
    bumpH B (B * t) ≤ (1 / 2 : ℝ) * bumpH B t := by
  have hBpos : 0 < B := by linarith
  have htpos : 0 < t := by linarith
  set y : ℝ := Real.pi * (1 - 1 / B ^ 2) * t ^ 2
  have hBsq : 4 ≤ B ^ 2 := by nlinarith
  have hfac : (3 / 4 : ℝ) ≤ 1 - 1 / B ^ 2 := by
    have : 1 / B ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hBsq
    linarith
  have hy_ge_2B2 : 2 * B ^ 2 ≤ y := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h0 : (2 : ℝ) ≤ Real.pi * (1 - 1 / B ^ 2) := by nlinarith
    have ht2 : B ^ 2 ≤ t ^ 2 := by nlinarith
    dsimp only [y]
    nlinarith
  have hexp_y_ge : 4 * B ≤ Real.exp y := by
    have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    nlinarith
  have hexp_neg_y_le : Real.exp (-y) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by norm_num)]
    linarith
  have hfactor : Real.exp (-Real.pi * t ^ 2 / B ^ 2) - Real.exp (-Real.pi * t ^ 2) =
      Real.exp (-Real.pi * t ^ 2 / B ^ 2) * (1 - Real.exp (-y)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    dsimp only [y]
    field_simp [hBpos.ne']
    ring
  have hBt_upper : bumpH B (B * t) ≤ B * t * Real.exp (-Real.pi * t ^ 2) := by
    unfold bumpH
    have hsimp : -Real.pi * (B * t) ^ 2 / B ^ 2 = -Real.pi * t ^ 2 := by
      field_simp [hBpos.ne']
    rw [hsimp]
    have hsub : Real.exp (-Real.pi * t ^ 2) - Real.exp (-Real.pi * (B * t) ^ 2) ≤
        Real.exp (-Real.pi * t ^ 2) := by linarith [Real.exp_pos (-Real.pi * (B * t) ^ 2)]
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  have ht_lower : (1 / 2 : ℝ) * t * Real.exp (-Real.pi * t ^ 2 / B ^ 2) ≤ bumpH B t := by
    unfold bumpH
    rw [hfactor]
    have : (1 / 2 : ℝ) ≤ 1 - Real.exp (-y) := by linarith
    have : (1 / 2 : ℝ) * Real.exp (-Real.pi * t ^ 2 / B ^ 2) ≤
        Real.exp (-Real.pi * t ^ 2 / B ^ 2) * (1 - Real.exp (-y)) := by
      nlinarith [Real.exp_pos (-Real.pi * t ^ 2 / B ^ 2)]
    nlinarith
  have hratio : B * t * Real.exp (-Real.pi * t ^ 2) ≤
      (1 / 4 : ℝ) * t * Real.exp (-Real.pi * t ^ 2 / B ^ 2) := by
    have heq : Real.exp (-Real.pi * t ^ 2) =
        Real.exp (-Real.pi * t ^ 2 / B ^ 2) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [y]
      field_simp [hBpos.ne']
      ring
    rw [heq]
    have hB_exp : B * Real.exp (-y) ≤ 1 / 4 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos y)]
      linarith
    have hnn : 0 ≤ t * Real.exp (-Real.pi * t ^ 2 / B ^ 2) := by positivity
    calc B * t * (Real.exp (-Real.pi * t ^ 2 / B ^ 2) * Real.exp (-y))
        = (B * Real.exp (-y)) * (t * Real.exp (-Real.pi * t ^ 2 / B ^ 2)) := by ring
      _ ≤ (1 / 4 : ℝ) * (t * Real.exp (-Real.pi * t ^ 2 / B ^ 2)) :=
          mul_le_mul_of_nonneg_right hB_exp hnn
      _ = (1 / 4 : ℝ) * t * Real.exp (-Real.pi * t ^ 2 / B ^ 2) := by ring
  linarith

private lemma sum_geom_half_le_two (s : Finset ℕ) :
    ∑ j ∈ s, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  by_cases hs : s.Nonempty
  · set N := s.max' hs + 1
    have hsub : s ⊆ Finset.range N := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s j hj))
    calc ∑ j ∈ s, ((1 / 2 : ℝ) ^ j)
        ≤ ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) N
      _ = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
      _ ≤ 2 := by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) N]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

private lemma dyadic_sum_rpow_le {B R₀ p : ℝ} (hB : 2 ≤ B) (hR₀ : 0 < R₀) (hp : 1 ≤ p)
    (M : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (∑ k ∈ Finset.range M, (B ^ k * R₀)⁻¹ *
      (Real.exp (-Real.pi * r ^ 2 / (B * (B ^ k * R₀)) ^ 2) -
        Real.exp (-Real.pi * r ^ 2 / (B ^ k * R₀) ^ 2))) ^ p ≤
    (20 : ℝ) ^ p * ∑ k ∈ Finset.range M, ((B ^ k * R₀)⁻¹ *
      (Real.exp (-Real.pi * r ^ 2 / (B * (B ^ k * R₀)) ^ 2) -
        Real.exp (-Real.pi * r ^ 2 / (B ^ k * R₀) ^ 2))) ^ p := by
  have hBpos : 0 < B := by linarith
  let a : ℕ → ℝ := fun k => (B ^ k * R₀)⁻¹ *
    (Real.exp (-Real.pi * r ^ 2 / (B * (B ^ k * R₀)) ^ 2) -
      Real.exp (-Real.pi * r ^ 2 / (B ^ k * R₀) ^ 2))
  have ha_nn : ∀ k, 0 ≤ a k := by
    intro k
    have hRk : 0 < B ^ k * R₀ := by positivity
    refine mul_nonneg (inv_nonneg.mpr hRk.le) (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
    have hB1 : 1 ≤ B ^ 2 := by nlinarith
    have h1 : (B ^ k * R₀) ^ 2 ≤ (B * (B ^ k * R₀)) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (B ^ k * R₀)]
    have h2 : Real.pi * r ^ 2 / (B * (B ^ k * R₀)) ^ 2 ≤ Real.pi * r ^ 2 / (B ^ k * R₀) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    have heq1 : -Real.pi * r ^ 2 / (B * (B ^ k * R₀)) ^ 2 =
        -(Real.pi * r ^ 2 / (B * (B ^ k * R₀)) ^ 2) := by ring
    have heq2 : -Real.pi * r ^ 2 / (B ^ k * R₀) ^ 2 = -(Real.pi * r ^ 2 / (B ^ k * R₀) ^ 2) := by ring
    rw [heq1, heq2]; linarith
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have ha0 : ∀ k, a k = 0 := fun k => by simp [a]
    simp [a, ha0, Real.zero_rpow (by linarith : p ≠ 0)]
  by_cases hM : M = 0
  · subst hM
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr hM
  obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := Finset.exists_max_image (Finset.range M) a hne
  have hsum_le : ∑ k ∈ Finset.range M, a k ≤ 20 * a kmax := by
    let t : ℕ → ℝ := fun k => r / (B ^ k * R₀)
    have ht_pos : ∀ k, 0 < t k := fun k => by positivity
    have ha_eq : ∀ k, a k = r⁻¹ * bumpH B (t k) := by
      intro k
      have hRk : 0 < B ^ k * R₀ := by positivity
      simp only [a, bumpH, t]
      have h1 : -Real.pi * (r / (B ^ k * R₀)) ^ 2 / B ^ 2 =
          -Real.pi * r ^ 2 / (B * (B ^ k * R₀)) ^ 2 := by
        field_simp [hBpos.ne', hRk.ne']
      have h2 : -Real.pi * (r / (B ^ k * R₀)) ^ 2 = -Real.pi * r ^ 2 / (B ^ k * R₀) ^ 2 := by
        field_simp [hRk.ne']
      rw [h1, h2]
      field_simp [hr_pos.ne', hRk.ne']
    have hmax_h : ∀ k ∈ Finset.range M, bumpH B (t k) ≤ bumpH B (t kmax) := by
      intro k hk
      have h := hkmax_ge k hk
      rw [ha_eq k, ha_eq kmax] at h
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr hr_pos)).mp h
    suffices hH : ∑ k ∈ Finset.range M, bumpH B (t k) ≤ 20 * bumpH B (t kmax) by
      calc ∑ k ∈ Finset.range M, a k
          = ∑ k ∈ Finset.range M, r⁻¹ * bumpH B (t k) := Finset.sum_congr rfl fun k _ => ha_eq k
        _ = r⁻¹ * ∑ k ∈ Finset.range M, bumpH B (t k) := (Finset.mul_sum _ _ _).symm
        _ ≤ r⁻¹ * (20 * bumpH B (t kmax)) :=
            mul_le_mul_of_nonneg_left hH (inv_nonneg.mpr hr_pos.le)
        _ = 20 * a kmax := by rw [ha_eq kmax]; ring
    let S₁ := (Finset.range M).filter (fun k => t k ≤ 1 / 2)
    let S₂ := (Finset.range M).filter (fun k => 1 / 2 < t k ∧ t k < B)
    let S₃ := (Finset.range M).filter (fun k => B ≤ t k)
    have hpart : ∑ k ∈ Finset.range M, bumpH B (t k) ≤
        (∑ k ∈ S₁, bumpH B (t k)) + (∑ k ∈ S₂, bumpH B (t k)) + (∑ k ∈ S₃, bumpH B (t k)) := by
      have hsub : Finset.range M ⊆ S₁ ∪ S₂ ∪ S₃ := by
        intro k hk
        simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
        by_cases h1 : t k ≤ 1 / 2
        · exact Or.inl (Or.inl ⟨hk, h1⟩)
        · by_cases h2 : t k < B
          · exact Or.inl (Or.inr ⟨hk, not_le.mp h1, h2⟩)
          · exact Or.inr ⟨hk, not_lt.mp h2⟩
      have hd12 : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2.1
        linarith
      have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
        rw [Finset.disjoint_left]
        intro k hk12 hk3
        have h3 := (Finset.mem_filter.mp hk3).2
        rcases Finset.mem_union.mp hk12 with hk1 | hk2
        · have h1 := (Finset.mem_filter.mp hk1).2
          linarith
        · have h2 := (Finset.mem_filter.mp hk2).2.2
          linarith
      calc ∑ k ∈ Finset.range M, bumpH B (t k)
          ≤ ∑ k ∈ S₁ ∪ S₂ ∪ S₃, bumpH B (t k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun k _ _ => bumpH_nonneg hB (ht_pos k).le)
        _ = (∑ k ∈ S₁, bumpH B (t k)) + (∑ k ∈ S₂, bumpH B (t k)) +
              (∑ k ∈ S₃, bumpH B (t k)) := by
            rw [Finset.sum_union hd123, Finset.sum_union hd12]
    have hS₁ : ∑ k ∈ S₁, bumpH B (t k) ≤ 16 * bumpH B (t kmax) := by
      by_cases hne₁ : S₁.Nonempty
      · set k₁ := S₁.min' hne₁
        have hk₁_mem : k₁ ∈ S₁ := Finset.min'_mem S₁ hne₁
        have hk₁_rng : k₁ ∈ Finset.range M := (Finset.mem_filter.mp hk₁_mem).1
        have hk₁_le : t k₁ ≤ 1 / 2 := (Finset.mem_filter.mp hk₁_mem).2
        have hlow : (1 / 2 : ℝ) * (t k₁) ^ 3 ≤ bumpH B (t k₁) :=
          (bumpH_small_bounds hB (ht_pos k₁).le hk₁_le).1
        have hterm : ∀ k ∈ S₁, bumpH B (t k) ≤ 4 * (t k₁) ^ 3 * (1 / 2 : ℝ) ^ (k - k₁) := by
          intro k hk
          have hk_le : t k ≤ 1 / 2 := (Finset.mem_filter.mp hk).2
          have hk_ge : k₁ ≤ k := Finset.min'_le S₁ k hk
          have hup : bumpH B (t k) ≤ 4 * (t k) ^ 3 :=
            (bumpH_small_bounds hB (ht_pos k).le hk_le).2
          have htk : t k = t k₁ / B ^ (k - k₁) := by
            simp only [t]
            have hpow : B ^ k = B ^ k₁ * B ^ (k - k₁) := by
              rw [← pow_add, Nat.add_sub_cancel' hk_ge]
            rw [hpow]
            field_simp [hBpos.ne', hR₀.ne']
          have htk3 : (t k) ^ 3 ≤ (t k₁) ^ 3 * (1 / 2 : ℝ) ^ (k - k₁) := by
            rw [htk, div_pow, ← pow_mul]
            have hBpow : (2 : ℝ) ^ (k - k₁) ≤ B ^ ((k - k₁) * 3) := by
              calc (2 : ℝ) ^ (k - k₁) ≤ B ^ (k - k₁) := pow_le_pow_left₀ (by norm_num) hB _
                _ ≤ B ^ ((k - k₁) * 3) := pow_le_pow_right₀ (by linarith) (by omega)
            rw [one_div, inv_pow, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ (by positivity) hBpow) (pow_nonneg (ht_pos k₁).le 3)
          linarith
        have hsum_img : ∑ k ∈ S₁, ((1 / 2 : ℝ) ^ (k - k₁)) ≤ 2 := by
          have hinj : Set.InjOn (fun k => k - k₁) (S₁ : Set ℕ) := by
            intro u hu v hv huv
            dsimp only at huv
            have hu' : k₁ ≤ u := Finset.min'_le S₁ u hu
            have hv' : k₁ ≤ v := Finset.min'_le S₁ v hv
            omega
          rw [← Finset.sum_image (f := fun j => (1 / 2 : ℝ) ^ j) (by simpa using hinj)]
          exact sum_geom_half_le_two _
        calc ∑ k ∈ S₁, bumpH B (t k)
            ≤ ∑ k ∈ S₁, (4 * (t k₁) ^ 3 * (1 / 2 : ℝ) ^ (k - k₁)) := Finset.sum_le_sum hterm
          _ = 4 * (t k₁) ^ 3 * ∑ k ∈ S₁, ((1 / 2 : ℝ) ^ (k - k₁)) := (Finset.mul_sum _ _ _).symm
          _ ≤ 4 * (t k₁) ^ 3 * 2 := mul_le_mul_of_nonneg_left hsum_img (by positivity)
          _ = 16 * ((1 / 2 : ℝ) * (t k₁) ^ 3) := by ring
          _ ≤ 16 * bumpH B (t k₁) := by linarith
          _ ≤ 16 * bumpH B (t kmax) := by linarith [hmax_h k₁ hk₁_rng]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne₁, Finset.sum_empty]
        exact mul_nonneg (by norm_num) (bumpH_nonneg hB (ht_pos kmax).le)
    have hS₂ : ∑ k ∈ S₂, bumpH B (t k) ≤ 2 * bumpH B (t kmax) := by
      have hcard : S₂.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        have hne₂ : S₂.Nonempty := Finset.card_pos.mp (by omega)
        set kmin := S₂.min' hne₂
        set kmax₂ := S₂.max' hne₂
        have hdiff : kmin + 2 ≤ kmax₂ := by
          have hsub : S₂ ⊆ Finset.Icc kmin kmax₂ := fun k hk =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le S₂ k hk, Finset.le_max' S₂ k hk⟩
          have hle := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hle
          omega
        have hmin_lt : t kmin < B := (Finset.mem_filter.mp (Finset.min'_mem S₂ hne₂)).2.2
        have hmax_gt : 1 / 2 < t kmax₂ := (Finset.mem_filter.mp (Finset.max'_mem S₂ hne₂)).2.1
        have hrel : t kmin = B ^ (kmax₂ - kmin) * t kmax₂ := by
          simp only [t]
          have hpow : B ^ kmax₂ = B ^ kmin * B ^ (kmax₂ - kmin) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow]
          field_simp [hBpos.ne', hR₀.ne']
        have hBpow : B ^ 2 ≤ B ^ (kmax₂ - kmin) := pow_le_pow_right₀ (by linarith) (by omega)
        have : B ≤ t kmin := by
          rw [hrel]
          have h1 : B ^ 2 * (1 / 2 : ℝ) ≤ B ^ (kmax₂ - kmin) * t kmax₂ :=
            mul_le_mul hBpow hmax_gt.le (by norm_num) (by positivity)
          nlinarith
        linarith
      calc ∑ k ∈ S₂, bumpH B (t k)
          ≤ ∑ _ ∈ S₂, bumpH B (t kmax) :=
            Finset.sum_le_sum fun k hk => hmax_h k (Finset.mem_filter.mp hk).1
        _ = (S₂.card : ℝ) * bumpH B (t kmax) := by simp
        _ ≤ 2 * bumpH B (t kmax) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (bumpH_nonneg hB (ht_pos kmax).le)
    have hS₃ : ∑ k ∈ S₃, bumpH B (t k) ≤ 2 * bumpH B (t kmax) := by
      by_cases hne₃ : S₃.Nonempty
      · set k₂ := S₃.max' hne₃
        have hk₂_mem : k₂ ∈ S₃ := Finset.max'_mem S₃ hne₃
        have hk₂_rng : k₂ ∈ Finset.range M := (Finset.mem_filter.mp hk₂_mem).1
        have hk₂_ge : B ≤ t k₂ := (Finset.mem_filter.mp hk₂_mem).2
        have hstep_ind : ∀ j : ℕ, bumpH B (B ^ j * t k₂) ≤ (1 / 2 : ℝ) ^ j * bumpH B (t k₂) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            have hge : B ≤ B ^ j * t k₂ := by
              have h1 : (1 : ℝ) ≤ B ^ j := one_le_pow₀ (by linarith)
              nlinarith
            calc bumpH B (B ^ (j + 1) * t k₂)
                = bumpH B (B * (B ^ j * t k₂)) := by rw [pow_succ']; ring_nf
              _ ≤ (1 / 2 : ℝ) * bumpH B (B ^ j * t k₂) := bumpH_large_step hB hge
              _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * bumpH B (t k₂)) :=
                  mul_le_mul_of_nonneg_left ih (by norm_num)
              _ = (1 / 2 : ℝ) ^ (j + 1) * bumpH B (t k₂) := by rw [pow_succ']; ring
        have hterm : ∀ k ∈ S₃, bumpH B (t k) ≤ bumpH B (t k₂) * (1 / 2 : ℝ) ^ (k₂ - k) := by
          intro k hk
          have hk_le : k ≤ k₂ := Finset.le_max' S₃ k hk
          have htk : t k = B ^ (k₂ - k) * t k₂ := by
            simp only [t]
            have hpow : B ^ k₂ = B ^ k * B ^ (k₂ - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hk_le]
            rw [hpow]
            field_simp [hBpos.ne', hR₀.ne']
          rw [htk, mul_comm (bumpH B (t k₂))]
          exact hstep_ind (k₂ - k)
        have hsum_img : ∑ k ∈ S₃, ((1 / 2 : ℝ) ^ (k₂ - k)) ≤ 2 := by
          have hinj : Set.InjOn (fun k => k₂ - k) (S₃ : Set ℕ) := by
            intro u hu v hv huv
            dsimp only at huv
            have hu' : u ≤ k₂ := Finset.le_max' S₃ u hu
            have hv' : v ≤ k₂ := Finset.le_max' S₃ v hv
            omega
          rw [← Finset.sum_image (f := fun j => (1 / 2 : ℝ) ^ j) (by simpa using hinj)]
          exact sum_geom_half_le_two _
        calc ∑ k ∈ S₃, bumpH B (t k)
            ≤ ∑ k ∈ S₃, (bumpH B (t k₂) * (1 / 2 : ℝ) ^ (k₂ - k)) := Finset.sum_le_sum hterm
          _ = bumpH B (t k₂) * ∑ k ∈ S₃, ((1 / 2 : ℝ) ^ (k₂ - k)) := (Finset.mul_sum _ _ _).symm
          _ ≤ bumpH B (t k₂) * 2 :=
              mul_le_mul_of_nonneg_left hsum_img (bumpH_nonneg hB (ht_pos k₂).le)
          _ ≤ 2 * bumpH B (t kmax) := by linarith [hmax_h k₂ hk₂_rng]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne₃, Finset.sum_empty]
        exact mul_nonneg (by norm_num) (bumpH_nonneg hB (ht_pos kmax).le)
    linarith
  calc (∑ k ∈ Finset.range M, a k) ^ p
      ≤ (20 * a kmax) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => ha_nn k) hsum_le (by linarith)
    _ = (20 : ℝ) ^ p * (a kmax) ^ p := Real.mul_rpow (by norm_num) (ha_nn kmax)
    _ ≤ (20 : ℝ) ^ p * ∑ k ∈ Finset.range M, (a k) ^ p :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (ha_nn k) p) hkmax_mem)
          (by positivity)

/-! Part 5: Contradictions in both regimes (`2 ≤ p` and `2n/(n+1) ≤ p < 2`) -/

private lemma contradiction_ge_two {n : ℕ} {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    {Φ : Space (n - 1) → Space n} {B : Set (Space (n - 1))}
    {A C₁ c₁ R₀ : ℝ} (hA : 0 ≤ A) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hR₀ : 0 < R₀)
    (hK_cont : Continuous (kernel Φ B)) (hK_bdd : ∀ x, ‖kernel Φ B x‖ ≤ A)
    (hDual : ∀ w : Space n → ℝ, Continuous w → (∀ x, 0 ≤ w x) → Integrable w volume →
      ENNReal.ofReal (∫ x, ‖kernel Φ B x‖ ^ 2 * w x) ≤
        ENNReal.ofReal C₁ *
          eLpNorm (fun x => starRingEnd ℂ (kernel Φ B x) * (w x : ℂ)) p volume)
    (hE_ge : ∀ R ≥ R₀, c₁ * R ≤ energy Φ B R) : False := by
  have hbound : ∀ R ≥ R₀,
      ENNReal.ofReal (energy Φ B R) ≤
        ENNReal.ofReal C₁ *
          eLpNorm (fun x : Space n => starRingEnd ℂ (kernel Φ B x) *
            (Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) : ℂ)) p volume := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR
    have hw_cont : Continuous (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) := by
      fun_prop
    have hw_int : Integrable (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) volume := by
      have : (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) =
          (fun x : Space n => Real.exp (-(Real.pi / R ^ 2) * ‖x‖ ^ 2)) := by
        ext x; congr 1; ring
      rw [this]
      exact integrable_gaussian_real (by positivity)
    exact hDual _ hw_cont (fun _ => (Real.exp_pos _).le) hw_int
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · set R : ℝ := max R₀ ((C₁ * A + 1) / c₁)
    have hR_ge : R₀ ≤ R := le_max_left _ _
    have hlp : eLpNorm (fun x : Space n => starRingEnd ℂ (kernel Φ B x) *
          (Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) : ℂ)) ⊤ volume ≤ ENNReal.ofReal A := by
      refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x => ?_)
      simp only [norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ Real.pi * ‖x‖ ^ 2 / R ^ 2 := by positivity
          have heq : -Real.pi * ‖x‖ ^ 2 / R ^ 2 = -(Real.pi * ‖x‖ ^ 2 / R ^ 2) := by ring
          rw [heq]; linarith)
      exact (mul_le_of_le_one_right (norm_nonneg _) hexp).trans (hK_bdd x)
    have h1 : ENNReal.ofReal (energy Φ B R) ≤ ENNReal.ofReal C₁ * ENNReal.ofReal A :=
      (hbound R hR_ge).trans (by gcongr)
    rw [← ENNReal.ofReal_mul hC₁.le] at h1
    have h2 : energy Φ B R ≤ C₁ * A :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁.le hA)).mp h1
    have h3 : c₁ * R ≤ C₁ * A := (hE_ge R hR_ge).trans h2
    have h4 : (C₁ * A + 1) / c₁ ≤ R := le_max_right _ _
    have h5 : C₁ * A + 1 ≤ c₁ * R := by
      have := (div_le_iff₀ hc₁).mp h4
      linarith
    linarith
  · set pr : ℝ := p.toReal
    have hpr_ge2 : 2 ≤ pr := by
      simpa [pr] using ENNReal.toReal_mono hp_top hp2
    have hpr_pos : 0 < pr := by linarith
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0] at hp2; norm_num at hp2
    have hE_upper : ∀ R ≥ R₀, energy Φ B R ≤ C₁ * (A + 1) ^ (1 - 2 / pr) * (energy Φ B R) ^ (1 / pr) := by
      intro R hR
      have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR
      have hE_pos : 0 < energy Φ B R := lt_of_lt_of_le (by positivity) (hE_ge R hR)
      let fR : Space n → ℂ := fun x =>
        starRingEnd ℂ (kernel Φ B x) * (Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) : ℂ)
      have hpw : ∀ x : Space n, ‖fR x‖ ^ pr ≤
          (A + 1) ^ (pr - 2) * (‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) := by
        intro x
        set w := Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)
        have hw_pos : 0 < w := Real.exp_pos _
        have hw_le1 : w ≤ 1 := Real.exp_le_one_iff.mpr (by
          have : 0 ≤ Real.pi * ‖x‖ ^ 2 / R ^ 2 := by positivity
          have heq : -Real.pi * ‖x‖ ^ 2 / R ^ 2 = -(Real.pi * ‖x‖ ^ 2 / R ^ 2) := by ring
          rw [heq]; linarith)
        have hnf : ‖fR x‖ = ‖kernel Φ B x‖ * w := by
          dsimp only [fR, w]
          rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        rw [hnf, Real.mul_rpow (norm_nonneg _) hw_pos.le]
        have hK_pow : ‖kernel Φ B x‖ ^ pr ≤ (A + 1) ^ (pr - 2) * ‖kernel Φ B x‖ ^ 2 := by
          have hsplit : pr = (pr - 2) + 2 := by ring
          by_cases hK0 : ‖kernel Φ B x‖ = 0
          · rw [hK0, Real.zero_rpow hpr_pos.ne']
            positivity
          · have hKpos : 0 < ‖kernel Φ B x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hK0)
            conv_lhs => rw [hsplit, Real.rpow_add hKpos, Real.rpow_two]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hKpos.le (by linarith [hK_bdd x]) (by linarith))
              (sq_nonneg _)
        have hw_pow : w ^ pr ≤ w := by
          calc w ^ pr ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le1 (by linarith)
            _ = w := Real.rpow_one w
        calc ‖kernel Φ B x‖ ^ pr * w ^ pr
            ≤ ((A + 1) ^ (pr - 2) * ‖kernel Φ B x‖ ^ 2) * w :=
              mul_le_mul hK_pow hw_pow (Real.rpow_nonneg hw_pos.le _) (by positivity)
          _ = (A + 1) ^ (pr - 2) * (‖kernel Φ B x‖ ^ 2 * w) := by ring
      have hKw_int : Integrable (fun x : Space n =>
          ‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) volume := by
        have hw_int : Integrable (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) volume := by
          have : (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) =
              (fun x : Space n => Real.exp (-(Real.pi / R ^ 2) * ‖x‖ ^ 2)) := by
            ext x; congr 1; ring
          rw [this]; exact integrable_gaussian_real (by positivity)
        refine Integrable.mono' (hw_int.const_mul (A ^ 2))
          ((hK_cont.norm.pow 2).mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg (kernel Φ B x), hK_bdd x]) (hK_bdd x))
          (Real.exp_pos _).le
      have hfR_cont : Continuous fR :=
        (Complex.continuous_conj.comp hK_cont).mul (Complex.continuous_ofReal.comp (by fun_prop))
      have hfR_int : Integrable (fun x => ‖fR x‖ ^ pr) volume := by
        refine Integrable.mono' (hKw_int.const_mul ((A + 1) ^ (pr - 2)))
          (hfR_cont.norm.rpow_const fun _ => Or.inr hpr_pos.le).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hpw x
      have hint_le : ∫ x, ‖fR x‖ ^ pr ≤ (A + 1) ^ (pr - 2) * energy Φ B R := by
        calc ∫ x, ‖fR x‖ ^ pr
            ≤ ∫ x, (A + 1) ^ (pr - 2) *
                (‖kernel Φ B x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) :=
              integral_mono hfR_int (hKw_int.const_mul _) hpw
          _ = (A + 1) ^ (pr - 2) * energy Φ B R := integral_const_mul _ _
      have hlp_eq : eLpNorm fR p volume = ENNReal.ofReal ((∫ x, ‖fR x‖ ^ pr) ^ (1 / pr)) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
        have hlint : (∫⁻ x, ‖fR x‖ₑ ^ pr) = ENNReal.ofReal (∫ x, ‖fR x‖ ^ pr) := by
          have hcongr : ∀ x, ‖fR x‖ₑ ^ pr = ENNReal.ofReal (‖fR x‖ ^ pr) := fun x => by
            rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr_pos.le]
          simp_rw [hcongr]
          exact (ofReal_integral_eq_lintegral_ofReal hfR_int
            (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
        rw [hlint, ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
      have h1 := hbound R hR
      change ENNReal.ofReal (energy Φ B R) ≤ ENNReal.ofReal C₁ * eLpNorm fR p volume at h1
      rw [hlp_eq, ← ENNReal.ofReal_mul hC₁.le] at h1
      have h2 : energy Φ B R ≤ C₁ * (∫ x, ‖fR x‖ ^ pr) ^ (1 / pr) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      have h3 : (∫ x, ‖fR x‖ ^ pr) ^ (1 / pr) ≤ (A + 1) ^ (1 - 2 / pr) * (energy Φ B R) ^ (1 / pr) := by
        calc (∫ x, ‖fR x‖ ^ pr) ^ (1 / pr)
            ≤ ((A + 1) ^ (pr - 2) * energy Φ B R) ^ (1 / pr) :=
              Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
                hint_le (by positivity)
          _ = ((A + 1) ^ (pr - 2)) ^ (1 / pr) * (energy Φ B R) ^ (1 / pr) :=
              Real.mul_rpow (by positivity) hE_pos.le
          _ = (A + 1) ^ (1 - 2 / pr) * (energy Φ B R) ^ (1 / pr) := by
              rw [← Real.rpow_mul (by linarith)]
              congr 2; field_simp [hpr_pos.ne']
      calc energy Φ B R
          ≤ C₁ * (∫ x, ‖fR x‖ ^ pr) ^ (1 / pr) := h2
        _ ≤ C₁ * ((A + 1) ^ (1 - 2 / pr) * (energy Φ B R) ^ (1 / pr)) :=
            mul_le_mul_of_nonneg_left h3 hC₁.le
        _ = C₁ * (A + 1) ^ (1 - 2 / pr) * (energy Φ B R) ^ (1 / pr) := by ring
    set M_const : ℝ := C₁ * (A + 1) ^ (1 - 2 / pr)
    have hM_nn : 0 ≤ M_const := by positivity
    set R : ℝ := max R₀ (((M_const + 1) ^ 2 + 1) / c₁)
    have hR_ge : R₀ ≤ R := le_max_left _ _
    have hE_ge1 : 1 ≤ energy Φ B R := by
      have h1 : ((M_const + 1) ^ 2 + 1) / c₁ ≤ R := le_max_right _ _
      have h2 : (M_const + 1) ^ 2 + 1 ≤ c₁ * R := by rwa [div_le_iff₀ hc₁, mul_comm] at h1
      have := hE_ge R hR_ge
      nlinarith
    have hE_pos : 0 < energy Φ B R := by linarith
    have hpow_le : (energy Φ B R) ^ (1 / pr) ≤ (energy Φ B R) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hE_ge1 (one_div_le_one_div_of_le (by norm_num) hpr_ge2)
    have hE_le : energy Φ B R ≤ M_const * (energy Φ B R) ^ (1 / 2 : ℝ) :=
      (hE_upper R hR_ge).trans (mul_le_mul_of_nonneg_left hpow_le hM_nn)
    have hsqrt : (energy Φ B R) ^ (1 / 2 : ℝ) * (energy Φ B R) ^ (1 / 2 : ℝ) = energy Φ B R := by
      rw [← Real.rpow_add hE_pos]; norm_num
    have hle_M : (energy Φ B R) ^ (1 / 2 : ℝ) ≤ M_const := by
      have hpos_half : 0 < (energy Φ B R) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hE_pos _
      nlinarith
    have hE_le_sq : energy Φ B R ≤ M_const ^ 2 := by
      rw [← hsqrt, sq]
      exact mul_le_mul hle_M hle_M (Real.rpow_nonneg hE_pos.le _) hM_nn
    have h1 : ((M_const + 1) ^ 2 + 1) / c₁ ≤ R := le_max_right _ _
    have h2 : (M_const + 1) ^ 2 + 1 ≤ c₁ * R := by rwa [div_le_iff₀ hc₁, mul_comm] at h1
    have h3 := hE_ge R hR_ge
    nlinarith

private lemma contradiction_lt_two {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞}
    (hp_lo : (2 * (n : ℝ≥0∞)) / ((n : ℝ≥0∞) + 1) ≤ p) (hp_hi : p < 2)
    {Φ : Space (n - 1) → Space n} {Bset : Set (Space (n - 1))}
    {A C₁ c₁ c₂ R₀ : ℝ} (hA : 0 ≤ A) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀ : 1 ≤ R₀)
    (hK_cont : Continuous (kernel Φ Bset)) (hK_bdd : ∀ x, ‖kernel Φ Bset x‖ ≤ A)
    (hDual : ∀ w : Space n → ℝ, Continuous w → (∀ x, 0 ≤ w x) → Integrable w volume →
      ENNReal.ofReal (∫ x, ‖kernel Φ Bset x‖ ^ 2 * w x) ≤
        ENNReal.ofReal C₁ *
          eLpNorm (fun x => starRingEnd ℂ (kernel Φ Bset x) * (w x : ℂ)) p volume)
    (hE_le : ∀ R > 0, energy Φ Bset R ≤ c₂ * R)
    (hE_ge : ∀ R ≥ R₀, c₁ * R ≤ energy Φ Bset R) : False := by
  have hp_top : p ≠ ⊤ := (lt_of_lt_of_le hp_hi (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).ne
  set pr : ℝ := p.toReal
  have hpr_lt2 : pr < 2 := by
    have := ENNReal.toReal_strict_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp_hi
    simpa [pr] using this
  have hpr_lo : (2 * (n : ℝ)) / ((n : ℝ) + 1) ≤ pr := by
    have hto := ENNReal.toReal_mono hp_top hp_lo
    have hlhs : ((2 * (n : ℝ≥0∞)) / ((n : ℝ≥0∞) + 1)).toReal = (2 * (n : ℝ)) / ((n : ℝ) + 1) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top n)
        ENNReal.one_ne_top]
      simp
    rwa [hlhs] at hto
  have hpr_gt1 : 1 < pr := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) < (2 * (n : ℝ)) / ((n : ℝ) + 1) := by
      rw [one_lt_div (by linarith)]
      linarith
    linarith
  have hpr_pos : 0 < pr := by linarith
  have hp0 : p ≠ 0 := by
    intro h0; simp [pr, h0] at hpr_pos
  have hexp_nonpos : (n : ℝ) - ((n : ℝ) + 1) * pr / 2 ≤ 0 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 * (n : ℝ) ≤ pr * ((n : ℝ) + 1) := (div_le_iff₀ hn_pos).mp hpr_lo
    linarith
  set B : ℝ := max 2 ((c₁ + c₂) / c₁)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith
  have hBc₁ : c₁ + c₂ ≤ c₁ * B := by
    have h1 : (c₁ + c₂) / c₁ ≤ B := le_max_right _ _
    have h2 : c₁ + c₂ ≤ B * c₁ := (div_le_iff₀ hc₁).mp h1
    linarith
  let Rseq : ℕ → ℝ := fun k => B ^ k * R₀
  have hRseq_ge : ∀ k, R₀ ≤ Rseq k := fun k => by
    have : (1 : ℝ) ≤ B ^ k := one_le_pow₀ (by linarith)
    dsimp only [Rseq]; nlinarith
  have hRseq_ge1 : ∀ k, 1 ≤ Rseq k := fun k => hR₀.trans (hRseq_ge k)
  have hRseq_pos : ∀ k, 0 < Rseq k := fun k => by linarith [hRseq_ge1 k]
  let wk : ℕ → Space n → ℝ := fun k x =>
    Real.exp (-Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2) -
      Real.exp (-Real.pi * ‖x‖ ^ 2 / (Rseq k) ^ 2)
  have hwk_nn : ∀ k x, 0 ≤ wk k x := by
    intro k x
    dsimp only [wk]
    refine sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
    have hRk := hRseq_pos k
    have h1 : (Rseq k) ^ 2 ≤ (B * Rseq k) ^ 2 := by
      have hB1 : 1 ≤ B ^ 2 := by nlinarith
      rw [mul_pow]; nlinarith [sq_nonneg (Rseq k)]
    have h2 : Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2 ≤ Real.pi * ‖x‖ ^ 2 / (Rseq k) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    have heq1 : -Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2 =
        -(Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2) := by ring
    have heq2 : -Real.pi * ‖x‖ ^ 2 / (Rseq k) ^ 2 = -(Real.pi * ‖x‖ ^ 2 / (Rseq k) ^ 2) := by ring
    rw [heq1, heq2]; linarith
  have hwk_le : ∀ k x, wk k x ≤ Real.exp (-Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2) := fun k x => by
    dsimp only [wk]; linarith [Real.exp_pos (-Real.pi * ‖x‖ ^ 2 / (Rseq k) ^ 2)]
  have hwk_cont : ∀ k, Continuous (wk k) := fun k => by
    dsimp only [wk]; fun_prop
  have hgauss_int : ∀ s : ℝ, 0 < s →
      Integrable (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)) volume := by
    intro s hs
    have : (fun x : Space n => Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)) =
        (fun x : Space n => Real.exp (-(Real.pi / s ^ 2) * ‖x‖ ^ 2)) := by
      ext x; congr 1; ring
    rw [this]; exact integrable_gaussian_real (by positivity)
  have hwk_int : ∀ k, Integrable (wk k) volume := fun k =>
    (hgauss_int (B * Rseq k) (by positivity)).sub (hgauss_int (Rseq k) (hRseq_pos k))
  have hKw_int : ∀ k, Integrable (fun x => ‖kernel Φ Bset x‖ ^ 2 * wk k x) volume := fun k => by
    refine Integrable.mono' ((hwk_int k).const_mul (A ^ 2))
      ((hK_cont.norm.pow 2).mul (hwk_cont k)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hwk_nn k x))]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (kernel Φ Bset x), hK_bdd x]) (hK_bdd x))
      (hwk_nn k x)
  have hKgauss_int : ∀ s : ℝ, 0 < s →
      Integrable (fun x : Space n => ‖kernel Φ Bset x‖ ^ 2 *
        Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)) volume := by
    intro s hs
    refine Integrable.mono' ((hgauss_int s hs).const_mul (A ^ 2))
      ((hK_cont.norm.pow 2).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (kernel Φ Bset x), hK_bdd x]) (hK_bdd x))
      (Real.exp_pos _).le
  have hwk_energy : ∀ k, ∫ x, ‖kernel Φ Bset x‖ ^ 2 * wk k x =
      energy Φ Bset (B * Rseq k) - energy Φ Bset (Rseq k) := by
    intro k
    have heq : (fun x => ‖kernel Φ Bset x‖ ^ 2 * wk k x) =
        (fun x => ‖kernel Φ Bset x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2) -
          ‖kernel Φ Bset x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2 / (Rseq k) ^ 2)) := by
      ext x; dsimp only [wk]; ring
    rw [heq, integral_sub (hKgauss_int (B * Rseq k) (by positivity))
      (hKgauss_int (Rseq k) (hRseq_pos k))]
    rfl
  -- Bound each term R_k^(-pr) * ∫ ‖K x‖^pr * wk(x)^pr by a uniform constant C_term
  set α : ℝ := 2 / pr
  set β : ℝ := 2 / (2 - pr)
  have hHolder : α.HolderConjugate β := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hpr_pos]; exact hpr_lt2
    · simp only [α, β]
      field_simp [hpr_pos.ne', (sub_pos.mpr hpr_lt2).ne']
      ring
  set γ : ℝ := pr / (2 - pr)
  have hγ_pos : 0 < γ := div_pos hpr_pos (sub_pos.mpr hpr_lt2)
  set C_term : ℝ := (c₂ * B) ^ (pr / 2) *
    (((1 / γ) ^ ((n : ℝ) / 2) * B ^ n) ^ (1 - pr / 2))
  have hC_term_pos : 0 < C_term := by positivity
  have hterm_bound : ∀ k : ℕ,
      (Rseq k) ^ (-pr) * ∫ x, ‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr ≤ C_term := by
    intro k
    have hRk_pos := hRseq_pos k
    have hRk_ge1 := hRseq_ge1 k
    let f₁ : Space n → ℝ := fun x => (‖kernel Φ Bset x‖ ^ 2 * wk k x) ^ (pr / 2)
    let f₂ : Space n → ℝ := fun x => (wk k x) ^ (pr / 2)
    have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x => Real.rpow_nonneg (mul_nonneg (sq_nonneg _) (hwk_nn k x)) _
    have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x => Real.rpow_nonneg (hwk_nn k x) _
    have hprod_eq : ∀ x, ‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr = f₁ x * f₂ x := by
      intro x
      dsimp only [f₁, f₂]
      rw [Real.mul_rpow (sq_nonneg _) (hwk_nn k x),
        ← Real.rpow_natCast ‖kernel Φ Bset x‖ 2,
        ← Real.rpow_mul (norm_nonneg _), mul_assoc,
        ← Real.rpow_add' (hwk_nn k x) (by linarith)]
      have h1 : ((2 : ℕ) : ℝ) * (pr / 2) = pr := by push_cast; ring
      have h2 : pr / 2 + pr / 2 = pr := by ring
      rw [h1, h2]
    have hf₁_pow : ∀ x, (f₁ x) ^ α = ‖kernel Φ Bset x‖ ^ 2 * wk k x := by
      intro x
      dsimp only [f₁]
      rw [← Real.rpow_mul (mul_nonneg (sq_nonneg _) (hwk_nn k x))]
      have : (pr / 2) * α = 1 := by simp only [α]; field_simp [hpr_pos.ne']
      rw [this, Real.rpow_one]
    have hf₂_pow : ∀ x, (f₂ x) ^ β = (wk k x) ^ γ := by
      intro x
      dsimp only [f₂]
      rw [← Real.rpow_mul (hwk_nn k x)]
      congr 1
      simp only [β, γ]; field_simp [(sub_pos.mpr hpr_lt2).ne']
    have hf₂_gauss_le : ∀ x, (wk k x) ^ γ ≤
        Real.exp (-(Real.pi * γ / (B * Rseq k) ^ 2) * ‖x‖ ^ 2) := by
      intro x
      calc (wk k x) ^ γ
          ≤ (Real.exp (-Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2)) ^ γ :=
            Real.rpow_le_rpow (hwk_nn k x) (hwk_le k x) hγ_pos.le
        _ = Real.exp ((-Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2) * γ) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(Real.pi * γ / (B * Rseq k) ^ 2) * ‖x‖ ^ 2) := by congr 1; ring
    have hf₂_int : Integrable (fun x => (wk k x) ^ γ) volume := by
      refine Integrable.mono' (integrable_gaussian_real (a := Real.pi * γ / (B * Rseq k) ^ 2)
        (by positivity)) ((hwk_cont k).rpow_const fun _ => Or.inr hγ_pos.le).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hwk_nn k x) _)]
      exact hf₂_gauss_le x
    have hf₁_memLp : MemLp f₁ (ENNReal.ofReal α) volume := by
      have hα_pos : 0 < α := by positivity
      have hmeas : AEStronglyMeasurable f₁ volume :=
        (((hK_cont.norm.pow 2).mul (hwk_cont k)).rpow_const
          fun _ => Or.inr (by positivity)).aestronglyMeasurable
      have hint : Integrable (fun x => ‖f₁ x‖ ^ α) volume := by
        refine (hKw_int k).congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (hf₁_nn x), hf₁_pow x]
      refine ⟨hmeas, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hα_pos)
        ENNReal.ofReal_ne_top]
      simp only [ENNReal.toReal_ofReal hα_pos.le]
      have hlint : (∫⁻ x, ‖f₁ x‖ₑ ^ α) = ENNReal.ofReal (∫ x, ‖f₁ x‖ ^ α) := by
        have hcongr : ∀ x, ‖f₁ x‖ₑ ^ α = ENNReal.ofReal (‖f₁ x‖ ^ α) := fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα_pos.le]
        simp_rw [hcongr]
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
      rw [hlint]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hf₂_memLp : MemLp f₂ (ENNReal.ofReal β) volume := by
      have hβ_pos : 0 < β := div_pos zero_lt_two (sub_pos.mpr hpr_lt2)
      have hmeas : AEStronglyMeasurable f₂ volume :=
        ((hwk_cont k).rpow_const fun _ => Or.inr (by positivity)).aestronglyMeasurable
      have hint : Integrable (fun x => ‖f₂ x‖ ^ β) volume := by
        refine hf₂_int.congr (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (hf₂_nn x), hf₂_pow x]
      refine ⟨hmeas, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hβ_pos)
        ENNReal.ofReal_ne_top]
      simp only [ENNReal.toReal_ofReal hβ_pos.le]
      have hlint : (∫⁻ x, ‖f₂ x‖ₑ ^ β) = ENNReal.ofReal (∫ x, ‖f₂ x‖ ^ β) := by
        have hcongr : ∀ x, ‖f₂ x‖ₑ ^ β = ENNReal.ofReal (‖f₂ x‖ ^ β) := fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hβ_pos.le]
        simp_rw [hcongr]
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
      rw [hlint]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg hHolder
      (Filter.Eventually.of_forall hf₁_nn) (Filter.Eventually.of_forall hf₂_nn)
      hf₁_memLp hf₂_memLp
    simp_rw [← hprod_eq, hf₁_pow, hf₂_pow] at hHold
    have hI₁_le : ∫ x, ‖kernel Φ Bset x‖ ^ 2 * wk k x ≤ c₂ * B * Rseq k := by
      rw [hwk_energy k]
      have h1 : energy Φ Bset (B * Rseq k) ≤ c₂ * (B * Rseq k) := hE_le _ (by positivity)
      have h2 : 0 ≤ energy Φ Bset (Rseq k) :=
        integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      linarith
    have hI₂_le : ∫ x, (wk k x) ^ γ ≤ (1 / γ) ^ ((n : ℝ) / 2) * B ^ n * (Rseq k) ^ n := by
      calc ∫ x, (wk k x) ^ γ
          ≤ ∫ x : Space n, Real.exp (-(Real.pi * γ / (B * Rseq k) ^ 2) * ‖x‖ ^ 2) :=
            integral_mono hf₂_int (integrable_gaussian_real (by positivity)) hf₂_gauss_le
        _ = (Real.pi / (Real.pi * γ / (B * Rseq k) ^ 2)) ^ ((n : ℝ) / 2) := by
            rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
              finrank_euclideanSpace_fin]
        _ = ((1 / γ) * (B * Rseq k) ^ 2) ^ ((n : ℝ) / 2) := by
            congr 1; field_simp [Real.pi_ne_zero, hγ_pos.ne', hBpos.ne', hRk_pos.ne']
        _ = (1 / γ) ^ ((n : ℝ) / 2) * ((B * Rseq k) ^ 2) ^ ((n : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (1 / γ) ^ ((n : ℝ) / 2) * B ^ n * (Rseq k) ^ n := by
            rw [← Real.rpow_natCast (B * Rseq k) 2, ← Real.rpow_mul (by positivity)]
            have hexp : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by push_cast; ring
            rw [hexp, Real.rpow_natCast, mul_pow]
            ring
    have h1α : 1 / α = pr / 2 := by simp only [α]; field_simp [hpr_pos.ne']
    have h1β : 1 / β = 1 - pr / 2 := by simp only [β]; field_simp [(sub_pos.mpr hpr_lt2).ne']
    rw [h1α, h1β] at hHold
    have hbound1 : (∫ x, ‖kernel Φ Bset x‖ ^ 2 * wk k x) ^ (pr / 2) ≤
        (c₂ * B) ^ (pr / 2) * (Rseq k) ^ (pr / 2) := by
      calc (∫ x, ‖kernel Φ Bset x‖ ^ 2 * wk k x) ^ (pr / 2)
          ≤ (c₂ * B * Rseq k) ^ (pr / 2) :=
            Real.rpow_le_rpow (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hwk_nn k x))
              hI₁_le (by positivity)
        _ = (c₂ * B) ^ (pr / 2) * (Rseq k) ^ (pr / 2) :=
            Real.mul_rpow (by positivity) hRk_pos.le
    have hbound2 : (∫ x, (wk k x) ^ γ) ^ (1 - pr / 2) ≤
        (((1 / γ) ^ ((n : ℝ) / 2) * B ^ n) ^ (1 - pr / 2)) *
          (Rseq k) ^ ((n : ℝ) * (1 - pr / 2)) := by
      have h1sub : 0 ≤ 1 - pr / 2 := by linarith
      calc (∫ x, (wk k x) ^ γ) ^ (1 - pr / 2)
          ≤ (((1 / γ) ^ ((n : ℝ) / 2) * B ^ n) * (Rseq k) ^ n) ^ (1 - pr / 2) :=
            Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hwk_nn k x) _)
              hI₂_le h1sub
        _ = (((1 / γ) ^ ((n : ℝ) / 2) * B ^ n) ^ (1 - pr / 2)) *
              ((Rseq k) ^ n) ^ (1 - pr / 2) := Real.mul_rpow (by positivity) (by positivity)
        _ = (((1 / γ) ^ ((n : ℝ) / 2) * B ^ n) ^ (1 - pr / 2)) *
              (Rseq k) ^ ((n : ℝ) * (1 - pr / 2)) := by
            rw [← Real.rpow_natCast (Rseq k) n, ← Real.rpow_mul hRk_pos.le]
    have hRpow_le1 : (Rseq k) ^ (-pr) * (Rseq k) ^ (pr / 2) *
        (Rseq k) ^ ((n : ℝ) * (1 - pr / 2)) ≤ 1 := by
      rw [← Real.rpow_add hRk_pos, ← Real.rpow_add hRk_pos]
      have hexp : -pr + pr / 2 + (n : ℝ) * (1 - pr / 2) = (n : ℝ) - ((n : ℝ) + 1) * pr / 2 := by
        ring
      rw [hexp]
      exact Real.rpow_le_one_of_one_le_of_nonpos hRk_ge1 hexp_nonpos
    calc (Rseq k) ^ (-pr) * ∫ x, ‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr
        ≤ (Rseq k) ^ (-pr) *
            (((c₂ * B) ^ (pr / 2) * (Rseq k) ^ (pr / 2)) *
              ((((1 / γ) ^ ((n : ℝ) / 2) * B ^ n) ^ (1 - pr / 2)) *
                (Rseq k) ^ ((n : ℝ) * (1 - pr / 2)))) :=
          mul_le_mul_of_nonneg_left
            (hHold.trans (mul_le_mul hbound1 hbound2
              (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hwk_nn k x) _) _)
              (by positivity)))
            (by positivity)
      _ = C_term * ((Rseq k) ^ (-pr) * (Rseq k) ^ (pr / 2) *
            (Rseq k) ^ ((n : ℝ) * (1 - pr / 2))) := by simp only [C_term]; ring
      _ ≤ C_term * 1 := mul_le_mul_of_nonneg_left hRpow_le1 hC_term_pos.le
      _ = C_term := mul_one _
  -- Now apply hDual to W_M for large M
  have hM_bound : ∀ M : ℕ, 0 < M →
      c₁ * (M : ℝ) ≤ C₁ * (20 * C_term ^ (1 / pr)) * (M : ℝ) ^ (1 / pr) := by
    intro M hMpos
    let W : Space n → ℝ := fun x => ∑ k ∈ Finset.range M, (Rseq k)⁻¹ * wk k x
    have hW_cont : Continuous W := continuous_finsetSum _ fun k _ =>
      continuous_const.mul (hwk_cont k)
    have hW_nn : ∀ x, 0 ≤ W x := fun x =>
      Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (hRseq_pos k).le) (hwk_nn k x)
    have hW_int : Integrable W volume :=
      integrable_finsetSum _ fun k _ => (hwk_int k).const_mul _
    -- LHS lower bound: c₁ * M ≤ ∫ ‖K x‖^2 * W x
    have hLHS : c₁ * (M : ℝ) ≤ ∫ x, ‖kernel Φ Bset x‖ ^ 2 * W x := by
      have heq : (fun x => ‖kernel Φ Bset x‖ ^ 2 * W x) =
          (fun x => ∑ k ∈ Finset.range M, (Rseq k)⁻¹ * (‖kernel Φ Bset x‖ ^ 2 * wk k x)) := by
        ext x; simp only [W, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq, integral_finsetSum _ fun k _ => (hKw_int k).const_mul _]
      calc c₁ * (M : ℝ) = ∑ _ ∈ Finset.range M, c₁ := by simp [mul_comm]
        _ ≤ ∑ k ∈ Finset.range M, ∫ x, (Rseq k)⁻¹ * (‖kernel Φ Bset x‖ ^ 2 * wk k x) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [integral_const_mul, hwk_energy k]
            have h1 : c₁ * (B * Rseq k) ≤ energy Φ Bset (B * Rseq k) :=
              hE_ge (B * Rseq k) (by nlinarith [hRseq_ge k])
            have h2 : energy Φ Bset (Rseq k) ≤ c₂ * Rseq k := hE_le (Rseq k) (hRseq_pos k)
            have h3 : c₁ * Rseq k ≤ energy Φ Bset (B * Rseq k) - energy Φ Bset (Rseq k) := by
              have h4 : (c₁ + c₂) * Rseq k ≤ (c₁ * B) * Rseq k :=
                mul_le_mul_of_nonneg_right hBc₁ (hRseq_pos k).le
              linarith
            rw [← div_eq_inv_mul, le_div_iff₀ (hRseq_pos k)]
            exact h3
    -- RHS upper bound: ∫ ‖conj K x * W x‖^pr ≤ 20^pr * C_term * M
    let fM : Space n → ℂ := fun x => starRingEnd ℂ (kernel Φ Bset x) * (W x : ℂ)
    have hfM_cont : Continuous fM :=
      (Complex.continuous_conj.comp hK_cont).mul (Complex.continuous_ofReal.comp hW_cont)
    have hterm_int : ∀ k, Integrable (fun x => (Rseq k) ^ (-pr) *
        (‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr)) volume := by
      intro k
      have hpw_k : ∀ x, ‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr ≤
          A ^ pr * (wk k x) ^ pr := fun x =>
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hK_bdd x) hpr_pos.le)
          (Real.rpow_nonneg (hwk_nn k x) _)
      have hwk_pr_int : Integrable (fun x => (wk k x) ^ pr) volume := by
        refine Integrable.mono' (integrable_gaussian_real
          (a := Real.pi * pr / (B * Rseq k) ^ 2) (by positivity))
          ((hwk_cont k).rpow_const fun _ => Or.inr hpr_pos.le).aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hwk_nn k x) _)]
        calc (wk k x) ^ pr
            ≤ (Real.exp (-Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2)) ^ pr :=
              Real.rpow_le_rpow (hwk_nn k x) (hwk_le k x) hpr_pos.le
          _ = Real.exp ((-Real.pi * ‖x‖ ^ 2 / (B * Rseq k) ^ 2) * pr) := (Real.exp_mul _ _).symm
          _ = Real.exp (-(Real.pi * pr / (B * Rseq k) ^ 2) * ‖x‖ ^ 2) := by congr 1; ring
      refine Integrable.mono' ((hwk_pr_int.const_mul (A ^ pr)).const_mul ((Rseq k) ^ (-pr)))
        (by
          have : Continuous (fun x => (Rseq k) ^ (-pr) *
              (‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr)) :=
            continuous_const.mul ((hK_cont.norm.rpow_const fun _ => Or.inr hpr_pos.le).mul
              ((hwk_cont k).rpow_const fun _ => Or.inr hpr_pos.le))
          exact this.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by
        exact mul_nonneg (Real.rpow_nonneg (hRseq_pos k).le _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hwk_nn k x) _)))]
      exact mul_le_mul_of_nonneg_left (hpw_k x) (Real.rpow_nonneg (hRseq_pos k).le _)
    have hpw_M : ∀ x : Space n, ‖fM x‖ ^ pr ≤
        (20 : ℝ) ^ pr * ∑ k ∈ Finset.range M,
          (Rseq k) ^ (-pr) * (‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr) := by
      intro x
      have hnf : ‖fM x‖ = ‖kernel Φ Bset x‖ * W x := by
        simp [fM, Complex.norm_real, Real.norm_of_nonneg (hW_nn x)]
      rw [hnf, Real.mul_rpow (norm_nonneg _) (hW_nn x)]
      have hdyad := dyadic_sum_rpow_le hB2 (by linarith : 0 < R₀) hpr_gt1.le M ‖x‖ (norm_nonneg x)
      calc ‖kernel Φ Bset x‖ ^ pr * (W x) ^ pr
          ≤ ‖kernel Φ Bset x‖ ^ pr * ((20 : ℝ) ^ pr * ∑ k ∈ Finset.range M,
              ((Rseq k)⁻¹ * wk k x) ^ pr) :=
            mul_le_mul_of_nonneg_left hdyad (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (20 : ℝ) ^ pr * ∑ k ∈ Finset.range M,
              (Rseq k) ^ (-pr) * (‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr) := by
            rw [← mul_assoc, mul_comm (‖kernel Φ Bset x‖ ^ pr) ((20 : ℝ) ^ pr), mul_assoc,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Real.mul_rpow (inv_nonneg.mpr (hRseq_pos k).le) (hwk_nn k x),
              Real.inv_rpow (hRseq_pos k).le, ← Real.rpow_neg (hRseq_pos k).le]
            ring
    have hfM_int : Integrable (fun x => ‖fM x‖ ^ pr) volume := by
      refine Integrable.mono'
        ((integrable_finsetSum (Finset.range M) fun k _ => hterm_int k).const_mul ((20 : ℝ) ^ pr))
        (hfM_cont.norm.rpow_const fun _ => Or.inr hpr_pos.le).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpw_M x
    have hRHS_int : ∫ x, ‖fM x‖ ^ pr ≤ (20 : ℝ) ^ pr * (C_term * (M : ℝ)) := by
      calc ∫ x, ‖fM x‖ ^ pr
          ≤ ∫ x, (20 : ℝ) ^ pr * ∑ k ∈ Finset.range M,
              (Rseq k) ^ (-pr) * (‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr) :=
            integral_mono hfM_int
              ((integrable_finsetSum (Finset.range M) fun k _ => hterm_int k).const_mul _) hpw_M
        _ = (20 : ℝ) ^ pr * ∑ k ∈ Finset.range M,
              (Rseq k) ^ (-pr) * ∫ x, ‖kernel Φ Bset x‖ ^ pr * (wk k x) ^ pr := by
            rw [integral_const_mul, integral_finsetSum (Finset.range M) fun k _ => hterm_int k]
            congr 1
            refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        _ ≤ (20 : ℝ) ^ pr * ∑ _ ∈ Finset.range M, C_term :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm_bound k) (by positivity)
        _ = (20 : ℝ) ^ pr * (C_term * (M : ℝ)) := by simp [mul_comm]
    have hlp_eq : eLpNorm fM p volume = ENNReal.ofReal ((∫ x, ‖fM x‖ ^ pr) ^ (1 / pr)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
      have hlint : (∫⁻ x, ‖fM x‖ₑ ^ pr) = ENNReal.ofReal (∫ x, ‖fM x‖ ^ pr) := by
        have hcongr : ∀ x, ‖fM x‖ₑ ^ pr = ENNReal.ofReal (‖fM x‖ ^ pr) := fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr_pos.le]
        simp_rw [hcongr]
        exact (ofReal_integral_eq_lintegral_ofReal hfM_int
          (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
      rw [hlint, ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
    have hdual := hDual W hW_cont hW_nn hW_int
    change ENNReal.ofReal (∫ x, ‖kernel Φ Bset x‖ ^ 2 * W x) ≤
      ENNReal.ofReal C₁ * eLpNorm fM p volume at hdual
    rw [hlp_eq, ← ENNReal.ofReal_mul hC₁.le] at hdual
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdual
    have hrpow : (∫ x, ‖fM x‖ ^ pr) ^ (1 / pr) ≤ 20 * C_term ^ (1 / pr) * (M : ℝ) ^ (1 / pr) := by
      calc (∫ x, ‖fM x‖ ^ pr) ^ (1 / pr)
          ≤ ((20 : ℝ) ^ pr * (C_term * (M : ℝ))) ^ (1 / pr) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
              hRHS_int (by positivity)
        _ = ((20 : ℝ) ^ pr) ^ (1 / pr) * (C_term * (M : ℝ)) ^ (1 / pr) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = 20 * (C_term ^ (1 / pr) * (M : ℝ) ^ (1 / pr)) := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hpr_pos.ne', Real.rpow_one,
              Real.mul_rpow hC_term_pos.le (Nat.cast_nonneg M)]
        _ = 20 * C_term ^ (1 / pr) * (M : ℝ) ^ (1 / pr) := by ring
    exact hLHS.trans (hreal.trans (by
      calc C₁ * (∫ x, ‖fM x‖ ^ pr) ^ (1 / pr)
          ≤ C₁ * (20 * C_term ^ (1 / pr) * (M : ℝ) ^ (1 / pr)) :=
            mul_le_mul_of_nonneg_left hrpow hC₁.le
        _ = C₁ * (20 * C_term ^ (1 / pr)) * (M : ℝ) ^ (1 / pr) := by ring))
  -- Contradict c₁ * M ≤ K * M^(1/pr) since 1 - 1/pr > 0
  set Kconst : ℝ := C₁ * (20 * C_term ^ (1 / pr)) / c₁
  have hK_pos : 0 < Kconst := by positivity
  have hexp_pos : 0 < 1 - 1 / pr := by
    rw [sub_pos, div_lt_one hpr_pos]
    exact hpr_gt1
  obtain ⟨M, hM⟩ := exists_nat_gt ((Kconst + 1) ^ ((1 - 1 / pr)⁻¹))
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    subst hM0
    have : (0 : ℝ) < (Kconst + 1) ^ ((1 - 1 / pr)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ineq := hM_bound M hM_pos
  have hdiv : (M : ℝ) ^ (1 - 1 / pr) ≤ Kconst := by
    have h1 : (M : ℝ) ≤ Kconst * (M : ℝ) ^ (1 / pr) := by
      have hKc : Kconst * c₁ = C₁ * (20 * C_term ^ (1 / pr)) := by
        simp only [Kconst]; field_simp [hc₁.ne']
      rw [← hKc] at hM_ineq
      exact (mul_le_mul_iff_right₀ hc₁).mp (by linarith)
    have h2 : (M : ℝ) = (M : ℝ) ^ (1 - 1 / pr) * (M : ℝ) ^ (1 / pr) := by
      rw [← Real.rpow_add hM_real_pos]; norm_num
    have hMp : 0 < (M : ℝ) ^ (1 / pr) := Real.rpow_pos_of_pos hM_real_pos _
    have h1' : (M : ℝ) ^ (1 - 1 / pr) * (M : ℝ) ^ (1 / pr) ≤ Kconst * (M : ℝ) ^ (1 / pr) := by
      linarith
    exact (mul_le_mul_iff_left₀ hMp).mp h1'
  have hM_gt : Kconst + 1 < (M : ℝ) ^ (1 - 1 / pr) := by
    have h1 : ((Kconst + 1) ^ ((1 - 1 / pr)⁻¹)) ^ (1 - 1 / pr) < (M : ℝ) ^ (1 - 1 / pr) :=
      Real.rpow_lt_rpow (by positivity) hM hexp_pos
    rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one] at h1
    exact h1
  linarith

end OMA.P_mo_294500_R1_H3

open OMA.S_mo_294500 OMA.P_mo_294500_R1_H3 MeasureTheory Metric in
open scoped ENNReal in
theorem OMA.solution : OMA.R_mo_294500_R1.H3 := by
  intro n hn p q hp hq S hS hEst
  obtain ⟨Φ, π, u₀, r, hr, hΦ_meas, _, hπ_lip, hΦS, hπΦ, hΦ_lip⟩ :=
    exists_graph_patch hn hS
  set B := ball u₀ r
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ := measure_ball_lt_top
  have hB_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume u₀ hr).ne' hB_fin.ne
  obtain ⟨C₁, hC₁, hSch⟩ := dual_bound_schwartz hn hq hEst hr hΦ_meas hπ_lip hΦS hπΦ
  have hp1 : 1 ≤ p := by
    have h1 : (1 : ℝ≥0∞) ≤ (2 * (n : ℝ≥0∞)) / ((n : ℝ≥0∞) + 1) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩))]
      rw [one_mul]
      have : (n : ℝ≥0∞) + 1 ≤ (n : ℝ≥0∞) + (n : ℝ≥0∞) := by
        gcongr
        exact_mod_cast (by omega : 1 ≤ n)
      rwa [← two_mul] at this
    exact h1.trans hp
  have hK_cont : Continuous (kernel Φ B) := continuous_kernel hΦ_meas hB_fin
  have hK_bdd : ∀ x, ‖kernel Φ B x‖ ≤ (volume B).toReal := fun x => norm_kernel_le x
  have hComp := dual_bound_compact hp1 ENNReal.toReal_nonneg hC₁ hK_cont hK_bdd hSch
  have hDual : ∀ w : Space n → ℝ, Continuous w → (∀ x, 0 ≤ w x) → Integrable w volume →
      ENNReal.ofReal (∫ x, ‖kernel Φ B x‖ ^ 2 * w x) ≤
        ENNReal.ofReal C₁ *
          eLpNorm (fun x => starRingEnd ℂ (kernel Φ B x) * (w x : ℂ)) p volume :=
    fun w hw_cont hw_nn hw_int =>
      dual_bound_weighted ENNReal.toReal_nonneg hK_cont hK_bdd hComp hw_cont hw_nn hw_int
  obtain ⟨c₁, hc₁, hE_ge⟩ := energy_ge hn hr hΦ_meas hΦ_lip
  have hE_le : ∀ R > 0, energy Φ B R ≤ (volume B).toReal * R :=
    fun R hR => energy_le hn hB_meas hΦ_meas hB_fin hπ_lip hπΦ hR
  by_cases hp2 : 2 ≤ p
  · exact contradiction_ge_two hp2 ENNReal.toReal_nonneg hC₁ hc₁
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / r)))
      hK_cont hK_bdd hDual hE_ge
  · push Not at hp2
    exact contradiction_lt_two hn hp hp2 ENNReal.toReal_nonneg hC₁ hc₁ hB_pos
      (le_max_left 1 (1 / r)) hK_cont hK_bdd hDual hE_le hE_ge

