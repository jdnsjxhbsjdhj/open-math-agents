import OMAReductions.R_mo_294500_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H2

open OMA.S_mo_294500 MeasureTheory
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

/-- Every `CurvedHypersurface` contains an interior point where `S` is locally
defined solely by `F y = 0` with `fderiv ℝ F x₀ ≠ 0`. -/
private lemma exists_interior_defining_fun {n : ℕ} {S : Set (Space n)}
    (hS : CurvedHypersurface S) :
    ∃ (x₀ : Space n) (U₀ : Set (Space n)) (F : Space n → ℝ),
      x₀ ∈ S ∧ IsOpen U₀ ∧ x₀ ∈ U₀ ∧ ContDiffOn ℝ ∞ F U₀ ∧
      (∀ y ∈ U₀, y ∈ S ↔ F y = 0) ∧ fderiv ℝ F x₀ ≠ 0 := by
  obtain ⟨⟨x, hxS⟩, _, hSloc⟩ := hS
  obtain ⟨U, F, G, hU, hxU, hFU, hGU, hSchar, ⟨hDF_ne, _⟩, hGbdy⟩ := hSloc x hxS
  have hFx : F x = 0 := ((hSchar x hxU).mp hxS).1
  have hGx : 0 ≤ G x := ((hSchar x hxU).mp hxS).2
  rcases hGx.lt_or_eq with hGx_pos | hGx_zero
  · have hG_cont : ContinuousAt G x := hGU.continuousOn.continuousAt (hU.mem_nhds hxU)
    have h_ev : ∀ᶠ y in nhds x, y ∈ U ∧ 0 < G y :=
      Filter.Eventually.and (hU.mem_nhds hxU)
        (hG_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hGx_pos))
    obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp h_ev
    refine ⟨x, U₀, F, hxS, hU₀_open, hxU₀, hFU.mono (fun y hy => (hU₀_sub hy).1), ?_, hDF_ne⟩
    intro y hy
    have ⟨hyU, hyG⟩ := hU₀_sub hy
    rw [hSchar y hyU]
    exact ⟨fun h => h.1, fun h => ⟨h, hyG.le⟩⟩
  · obtain ⟨v₀, hv₀F, hv₀G⟩ := hGbdy hGx_zero.symm
    obtain ⟨v, hvF, hvG⟩ : ∃ v : Space n, fderiv ℝ F x v = 0 ∧ 0 < fderiv ℝ G x v := by
      rcases lt_or_gt_of_ne hv₀G with hlt | hgt
      · refine ⟨-v₀, by simp [hv₀F], ?_⟩
        simp only [map_neg]
        linarith
      · exact ⟨v₀, hv₀F, hgt⟩
    set f' : Space n →L[ℝ] ℝ := fderiv ℝ F x
    have hF_at : ContDiffAt ℝ ∞ F x := hFU.contDiffAt (hU.mem_nhds hxU)
    have hf_strict : HasStrictFDerivAt F f' x := hF_at.hasStrictFDerivAt (by simp)
    have hf'_range : LinearMap.range f'.toLinearMap = ⊤ := by
      rw [Submodule.eq_top_iff']
      have hw_ex : ∃ w : Space n, f' w ≠ 0 := by
        by_contra h
        push Not at h
        exact hDF_ne (ContinuousLinearMap.ext h)
      obtain ⟨w, hw⟩ := hw_ex
      intro r
      refine ⟨(r / f' w) • w, ?_⟩
      simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
    let vker : f'.ker := ⟨v, hvF⟩
    let γ : ℝ → Space n := fun t => hf_strict.implicitFunction F f' hf'_range (F x) (t • vker)
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ_deriv : HasDerivAt γ v 0 := by
      have h1 : HasFDerivAt (hf_strict.implicitFunction F f' hf'_range (F x)) f'.ker.subtypeL
          ((0 : ℝ) • vker) := by
        simpa using (hf_strict.to_implicitFunction hf'_range).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t • vker) vker 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const vker
      exact h1.comp_hasDerivAt 0 h2
    have hG_at : HasFDerivAt G (fderiv ℝ G x) (γ 0) := by
      rw [hγ0]
      exact ((hGU.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    have hGγ_deriv : HasDerivAt (G ∘ γ) (fderiv ℝ G x v) 0 := by
      simpa using hG_at.comp_hasDerivAt 0 hγ_deriv
    have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
    have h_tendsto_γ : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
      rw [← hγ0]
      exact hγ_cont.tendsto.mono_left nhdsWithin_le_nhds
    have h_ev_U : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), γ t ∈ U :=
      h_tendsto_γ.eventually (hU.mem_nhds hxU)
    have h_ev_F : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), F (γ t) = 0 := by
      have hpair : Filter.Tendsto (fun t : ℝ => (F x, t • vker))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (F x, (0 : f'.ker))) := by
        refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
        have hcont : Continuous (fun t : ℝ => t • vker) := continuous_id.smul continuous_const
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hpair.eventually (hf_strict.map_implicitFunction_eq hf'_range)] with t ht
      dsimp only [γ]
      rw [ht, hFx]
    have h_ev_DF : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), fderiv ℝ F (γ t) ≠ 0 := by
      have hDF_cont : ContinuousAt (fderiv ℝ F) x :=
        (hF_at.fderiv_right (m := 1) (by
          change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr le_top)).continuousAt
      have hne_mem : {L : Space n →L[ℝ] ℝ | L ≠ 0} ∈ nhds (fderiv ℝ F x) :=
        isOpen_ne.mem_nhds hDF_ne
      exact (hDF_cont.tendsto.comp h_tendsto_γ).eventually hne_mem
    have h_ev_G : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < G (γ t) := by
      have hslope := hGγ_deriv.tendsto_slope_zero_right
      have hpos := hslope.eventually (isOpen_Ioi.mem_nhds hvG)
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
      simp only [Set.mem_Ioi, Function.comp_apply, zero_add, hγ0, ← hGx_zero, sub_zero,
        smul_eq_mul] at ht ht0
      have hmul : 0 < t * (t⁻¹ * G (γ t)) := mul_pos ht0 ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
    have h_all := h_ev_U.and (h_ev_F.and (h_ev_DF.and h_ev_G))
    obtain ⟨t, htU, htF, htDF, htG⟩ := h_all.exists
    set x₀ : Space n := γ t
    have hx₀S : x₀ ∈ S := (hSchar x₀ htU).mpr ⟨htF, htG.le⟩
    have hG_cont₀ : ContinuousAt G x₀ := hGU.continuousOn.continuousAt (hU.mem_nhds htU)
    have h_ev₀ : ∀ᶠ y in nhds x₀, y ∈ U ∧ 0 < G y :=
      Filter.Eventually.and (hU.mem_nhds htU)
        (hG_cont₀.preimage_mem_nhds (isOpen_Ioi.mem_nhds htG))
    obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀U₀⟩ := mem_nhds_iff.mp h_ev₀
    refine ⟨x₀, U₀, F, hx₀S, hU₀_open, hx₀U₀, hFU.mono (fun y hy => (hU₀_sub hy).1), ?_, htDF⟩
    intro y hy
    have ⟨hyU, hyG⟩ := hU₀_sub hy
    rw [hSchar y hyU]
    exact ⟨fun h => h.1, fun h => ⟨h, hyG.le⟩⟩

/-- Quadratic Taylor bound: if `F` is smooth near `x₀` and `F y = F x₀`, then
`|fderiv ℝ F x₀ (y - x₀)| ≤ L * ‖y - x₀‖ ^ 2` for `y` near `x₀`. -/
private lemma exists_quadratic_taylor_bound {n : ℕ} {x₀ : Space n} {U₀ : Set (Space n)}
    {F : Space n → ℝ} (hU₀ : IsOpen U₀) (hx₀U₀ : x₀ ∈ U₀) (hFU₀ : ContDiffOn ℝ ∞ F U₀) :
    ∃ (L : ℝ) (r₁ : ℝ), 0 ≤ L ∧ 0 < r₁ ∧ Metric.ball x₀ r₁ ⊆ U₀ ∧
      ∀ y ∈ Metric.ball x₀ r₁, F y = F x₀ →
        |fderiv ℝ F x₀ (y - x₀)| ≤ L * ‖y - x₀‖ ^ 2 := by
  have hF_at : ContDiffAt ℝ ∞ F x₀ := hFU₀.contDiffAt (hU₀.mem_nhds hx₀U₀)
  have hDF_c1 : ContDiffAt ℝ 1 (fderiv ℝ F) x₀ :=
    hF_at.fderiv_right (m := 1) (by
      change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨Ldf, s_df, hs_df, hLdf⟩ := hDF_c1.exists_lipschitzOnWith
  have hs_inter : U₀ ∩ s_df ∈ nhds x₀ := Filter.inter_mem (hU₀.mem_nhds hx₀U₀) hs_df
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_inter
  refine ⟨(Ldf : ℝ), r₁, NNReal.coe_nonneg Ldf, hr₁_pos,
    hr₁_sub.trans Set.inter_subset_left, ?_⟩
  intro y hy hFy
  set f' : Space n →L[ℝ] ℝ := fderiv ℝ F x₀
  have hcb_sub : Metric.closedBall x₀ ‖y - x₀‖ ⊆ Metric.ball x₀ r₁ := by
    have hlt : ‖y - x₀‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact Metric.closedBall_subset_ball hlt
  let h : Space n → ℝ := fun z => F z - f' z
  have h_diff : ∀ z ∈ Metric.closedBall x₀ ‖y - x₀‖,
      HasFDerivWithinAt h (fderiv ℝ F z - f') (Metric.closedBall x₀ ‖y - x₀‖) z := by
    intro z hz
    have hzU₀ : z ∈ U₀ := (hr₁_sub (hcb_sub hz)).1
    have hFz : HasFDerivAt F (fderiv ℝ F z) z :=
      ((hFU₀.contDiffAt (hU₀.mem_nhds hzU₀)).differentiableAt (by simp)).hasFDerivAt
    exact (hFz.sub f'.hasFDerivAt).hasFDerivWithinAt
  have h_bound : ∀ z ∈ Metric.closedBall x₀ ‖y - x₀‖,
      ‖fderiv ℝ F z - f'‖ ≤ (Ldf : ℝ) * ‖y - x₀‖ := by
    intro z hz
    have hzs : z ∈ s_df := (hr₁_sub (hcb_sub hz)).2
    have hx₀s : x₀ ∈ s_df := mem_of_mem_nhds hs_df
    calc ‖fderiv ℝ F z - f'‖ = dist (fderiv ℝ F z) (fderiv ℝ F x₀) := by rw [dist_eq_norm]
      _ ≤ (Ldf : ℝ) * dist z x₀ := hLdf.dist_le_mul z hzs x₀ hx₀s
      _ ≤ (Ldf : ℝ) * ‖y - x₀‖ :=
          mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) (NNReal.coe_nonneg Ldf)
  have hmvt := (convex_closedBall x₀ ‖y - x₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (x := x₀) (y := y) h_diff h_bound (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall, dist_eq_norm])
  have hh_eq : h y - h x₀ = -f' (y - x₀) := by
    simp only [h, hFy, map_sub]
    ring
  rw [hh_eq, norm_neg, Real.norm_eq_abs] at hmvt
  calc |f' (y - x₀)| ≤ (Ldf : ℝ) * ‖y - x₀‖ * ‖y - x₀‖ := hmvt
    _ = (Ldf : ℝ) * ‖y - x₀‖ ^ 2 := by ring

private lemma local_antilipschitz_of_hasStrictFDerivAt_subtype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Submodule ℝ E} {φ : K → E}
    (hφ : HasStrictFDerivAt φ K.subtypeL 0) :
    ∃ r > 0, ∀ w₁ ∈ Metric.ball (0 : K) r, ∀ w₂ ∈ Metric.ball (0 : K) r,
      ‖w₁ - w₂‖ ≤ 2 * ‖φ w₁ - φ w₂‖ := by
  have h_ev : ∀ᶠ p : K × K in nhds (0, 0),
      ‖φ p.1 - φ p.2 - K.subtypeL (p.1 - p.2)‖ ≤ (1 / 2 : ℝ) * ‖p.1 - p.2‖ := by
    have h := hφ.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h] with p hp
    simpa [Real.norm_eq_abs] using hp
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp h_ev
  refine ⟨r, hr_pos, ?_⟩
  intro w₁ hw₁ w₂ hw₂
  have hp : (w₁, w₂) ∈ Metric.ball ((0 : K), (0 : K)) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hw₁, Metric.mem_ball.mp hw₂⟩
  have hbd : ‖φ w₁ - φ w₂ - K.subtypeL (w₁ - w₂)‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := hr_sub hp
  have htri : ‖K.subtypeL (w₁ - w₂)‖ - ‖φ w₁ - φ w₂‖ ≤
      ‖φ w₁ - φ w₂ - K.subtypeL (w₁ - w₂)‖ := by
    have h := norm_sub_norm_le (K.subtypeL (w₁ - w₂)) (φ w₁ - φ w₂)
    rwa [norm_sub_rev (K.subtypeL (w₁ - w₂)) (φ w₁ - φ w₂)] at h
  have hnorm_sub : ‖K.subtypeL (w₁ - w₂)‖ = ‖w₁ - w₂‖ := rfl
  rw [hnorm_sub] at htri
  linarith

/-- Quadratic cap geometry and Hausdorff measure lower bound near an interior point. -/
private lemma exists_knapp_cap {n : ℕ} (hn : 1 ≤ n) {S : Set (Space n)}
    {x₀ : Space n} {U₀ : Set (Space n)} {F : Space n → ℝ}
    (hx₀S : x₀ ∈ S) (hU₀ : IsOpen U₀) (hx₀U₀ : x₀ ∈ U₀)
    (hFU₀ : ContDiffOn ℝ ∞ F U₀) (hSchar : ∀ y ∈ U₀, y ∈ S ↔ F y = 0)
    (hDF_ne : fderiv ℝ F x₀ ≠ 0) :
    ∃ (u₀ : Space n) (_ : ‖u₀‖ = 1) (δ₀ M₀ : ℝ) (_ : 0 < δ₀) (_ : 0 < M₀)
      (c_cap : ℝ≥0∞) (_ : 0 < c_cap) (_ : c_cap ≠ ⊤),
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ E : Set (Space n), E ⊆ S ∧
          (∀ ξ ∈ E, ‖ξ - x₀‖ ≤ M₀ * δ ∧ |inner ℝ u₀ (ξ - x₀)| ≤ M₀ * δ ^ 2) ∧
          c_cap * ENNReal.ofReal (δ ^ (n - 1)) ≤ Measure.hausdorffMeasure ((n : ℝ) - 1) E := by
  set f' : Space n →L[ℝ] ℝ := fderiv ℝ F x₀
  have hFx₀ : F x₀ = 0 := (hSchar x₀ hx₀U₀).mp hx₀S
  have hF_at : ContDiffAt ℝ ∞ F x₀ := hFU₀.contDiffAt (hU₀.mem_nhds hx₀U₀)
  have hf_strict : HasStrictFDerivAt F f' x₀ := hF_at.hasStrictFDerivAt (by simp)
  set g : Space n := (InnerProductSpace.toDual ℝ (Space n)).symm f'
  have hg_inner : ∀ v : Space n, inner ℝ g v = f' v := fun v => by
    change InnerProductSpace.toDual ℝ (Space n) g v = f' v
    simp [g]
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hDF_ne
    ext v
    rw [← hg_inner v, hg0, inner_zero_left]
    rfl
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  set u₀ : Space n := ‖g‖⁻¹ • g
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ hgn_pos.ne']
  have hu₀_inner : ∀ v : Space n, f' v = ‖g‖ * inner ℝ u₀ v := by
    intro v
    rw [← hg_inner v]
    simp [u₀, inner_smul_left, mul_inv_cancel_left₀ hgn_pos.ne']
  have hf'_range : LinearMap.range f'.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / ‖g‖) • u₀, ?_⟩
    rw [ContinuousLinearMap.coe_coe, hu₀_inner, inner_smul_right, real_inner_self_eq_norm_sq, hu₀]
    field_simp [hgn_pos.ne']
  obtain ⟨Ldf, r₁, hLdf_nonneg, hr₁_pos, hr₁_U₀, hTaylor⟩ :=
    exists_quadratic_taylor_bound hU₀ hx₀U₀ hFU₀
  obtain ⟨φ, hφ0, hφ_strict, h_F_zero⟩ :
      ∃ φ : f'.ker → Space n,
        φ 0 = x₀ ∧ HasStrictFDerivAt φ f'.ker.subtypeL 0 ∧
        (∀ᶠ w in nhds (0 : f'.ker), F (φ w) = 0) := by
    refine ⟨hf_strict.implicitFunction F f' hf'_range (F x₀),
      hf_strict.implicitFunction_apply_image hf'_range,
      hf_strict.to_implicitFunction hf'_range, ?_⟩
    have hpair : Filter.Tendsto (fun w : f'.ker => (F x₀, w))
        (nhds (0 : f'.ker)) (nhds (F x₀, (0 : f'.ker))) :=
      tendsto_const_nhds.prodMk_nhds Filter.tendsto_id
    filter_upwards [hpair.eventually (hf_strict.map_implicitFunction_eq hf'_range)] with w hw
    rw [hw, hFx₀]
  obtain ⟨K₁, t_lip, ht_lip, hK₁⟩ := hφ_strict.exists_lipschitzOnWith
  obtain ⟨r_anti, hr_anti_pos, h_anti_all⟩ :=
    local_antilipschitz_of_hasStrictFDerivAt_subtype hφ_strict
  have hφ_cont : ContinuousAt φ 0 := hφ_strict.continuousAt
  have h_in_r₁ : ∀ᶠ w in nhds (0 : f'.ker), φ w ∈ Metric.ball x₀ r₁ := by
    have : Metric.ball x₀ r₁ ∈ nhds (φ 0) := by rw [hφ0]; exact Metric.ball_mem_nhds x₀ hr₁_pos
    exact hφ_cont.preimage_mem_nhds this
  have h_good : ∀ᶠ w in nhds (0 : f'.ker),
      w ∈ t_lip ∧ φ w ∈ Metric.ball x₀ r₁ ∧ F (φ w) = 0 :=
    Filter.Eventually.and ht_lip (h_in_r₁.and h_F_zero)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp h_good
  set δ₀ : ℝ := min r₂ r_anti
  have hδ₀_pos : 0 < δ₀ := lt_min hr₂_pos hr_anti_pos
  set M₀ : ℝ := max ((K₁ : ℝ) + 1) ((Ldf * (K₁ : ℝ) ^ 2) / ‖g‖ + 1)
  have hM₀_pos : 0 < M₀ := by
    have : (0 : ℝ) < (K₁ : ℝ) + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hfinrank : Module.finrank ℝ f'.ker = n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f'.toLinearMap
    have hrange_dim : Module.finrank ℝ (LinearMap.range f'.toLinearMap) = 1 := by
      rw [hf'_range, finrank_top, Module.finrank_self]
    have hdom_dim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    omega
  have hd_eq : ((n : ℝ) - 1) = (Module.finrank ℝ f'.ker : ℝ) := by
    rw [hfinrank, Nat.cast_sub hn, Nat.cast_one]
  have hd_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by rw [hd_eq]; exact Nat.cast_nonneg _
  have : (Measure.hausdorffMeasure (Module.finrank ℝ f'.ker : ℝ) :
      Measure f'.ker).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := f'.ker)
  set μK : Measure f'.ker := Measure.hausdorffMeasure (Module.finrank ℝ f'.ker : ℝ)
  have hball1_pos : 0 < μK (Metric.ball (0 : f'.ker) 1) :=
    pos_iff_ne_zero.mpr
      (Measure.IsOpenPosMeasure.open_pos _ Metric.isOpen_ball (Metric.nonempty_ball.mpr zero_lt_one))
  have hball1_lt : μK (Metric.ball (0 : f'.ker) 1) < ⊤ :=
    MeasureTheory.measure_ball_lt_top
  set c2 : ℝ≥0∞ := (2 : ℝ≥0∞) ^ ((n : ℝ) - 1)
  have hc2_pos : 0 < c2 := ENNReal.rpow_pos (by norm_num) (by norm_num)
  have hc2_ne_top : c2 ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hd_nonneg (by norm_num)).ne
  set c_cap : ℝ≥0∞ := μK (Metric.ball (0 : f'.ker) 1) / c2
  have hc_cap_pos : 0 < c_cap := ENNReal.div_pos hball1_pos.ne' hc2_ne_top
  have hc_cap_ne_top : c_cap ≠ ⊤ := ENNReal.div_ne_top hball1_lt.ne hc2_pos.ne'
  refine ⟨u₀, hu₀, δ₀, M₀, hδ₀_pos, hM₀_pos, c_cap, hc_cap_pos, hc_cap_ne_top, ?_⟩
  intro δ hδ_pos hδ_lt
  set Bδ : Set f'.ker := Metric.ball (0 : f'.ker) δ
  set E : Set (Space n) := φ '' Bδ
  have hBδ_r₂ : Bδ ⊆ Metric.ball (0 : f'.ker) r₂ :=
    Metric.ball_subset_ball (le_of_lt (lt_of_lt_of_le hδ_lt (min_le_left _ _)))
  have hBδ_anti : Bδ ⊆ Metric.ball (0 : f'.ker) r_anti :=
    Metric.ball_subset_ball (le_of_lt (lt_of_lt_of_le hδ_lt (min_le_right _ _)))
  have h_anti : ∀ w₁ ∈ Bδ, ∀ w₂ ∈ Bδ, ‖w₁ - w₂‖ ≤ 2 * ‖φ w₁ - φ w₂‖ :=
    fun w₁ hw₁ w₂ hw₂ => h_anti_all w₁ (hBδ_anti hw₁) w₂ (hBδ_anti hw₂)
  refine ⟨E, ?_, ?_, ?_⟩
  · rintro ξ ⟨w, hw, rfl⟩
    obtain ⟨_, hφ_r₁, hF0⟩ := hr₂_sub (hBδ_r₂ hw)
    exact (hSchar (φ w) (hr₁_U₀ hφ_r₁)).mpr hF0
  · rintro ξ ⟨w, hw, rfl⟩
    have hw_norm : ‖w‖ < δ := by simpa [Bδ, Metric.mem_ball] using hw
    obtain ⟨hw_lip, hφ_r₁, hF0⟩ := hr₂_sub (hBδ_r₂ hw)
    have h0_lip : (0 : f'.ker) ∈ t_lip := mem_of_mem_nhds ht_lip
    have hnorm_le : ‖φ w - x₀‖ ≤ (K₁ : ℝ) * δ := by
      calc ‖φ w - x₀‖ = dist (φ w) (φ 0) := by rw [hφ0, dist_eq_norm]
        _ ≤ (K₁ : ℝ) * dist w 0 := hK₁.dist_le_mul w hw_lip 0 h0_lip
        _ = (K₁ : ℝ) * ‖w‖ := by simp
        _ ≤ (K₁ : ℝ) * δ := mul_le_mul_of_nonneg_left hw_norm.le (NNReal.coe_nonneg K₁)
    have hnorm_M₀ : ‖φ w - x₀‖ ≤ M₀ * δ := by
      have hK_le : (K₁ : ℝ) ≤ M₀ := by
        have : (K₁ : ℝ) ≤ (K₁ : ℝ) + 1 := by linarith
        exact this.trans (le_max_left _ _)
      exact hnorm_le.trans (mul_le_mul_of_nonneg_right hK_le hδ_pos.le)
    refine ⟨hnorm_M₀, ?_⟩
    have htay := hTaylor (φ w) hφ_r₁ (by rw [hF0, hFx₀])
    change |f' (φ w - x₀)| ≤ Ldf * ‖φ w - x₀‖ ^ 2 at htay
    rw [hu₀_inner, abs_mul, abs_of_pos hgn_pos] at htay
    have hsq : ‖φ w - x₀‖ ^ 2 ≤ ((K₁ : ℝ) * δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h_inner_le : |inner ℝ u₀ (φ w - x₀)| ≤ (Ldf * (K₁ : ℝ) ^ 2 / ‖g‖) * δ ^ 2 := by
      have h1 : ‖g‖ * |inner ℝ u₀ (φ w - x₀)| ≤ Ldf * ((K₁ : ℝ) * δ) ^ 2 :=
        htay.trans (mul_le_mul_of_nonneg_left hsq hLdf_nonneg)
      rw [div_mul_eq_mul_div, le_div_iff₀' hgn_pos]
      linarith [show Ldf * ((K₁ : ℝ) * δ) ^ 2 = Ldf * (K₁ : ℝ) ^ 2 * δ ^ 2 by ring]
    have hM_ge : Ldf * (K₁ : ℝ) ^ 2 / ‖g‖ ≤ M₀ := by
      have : Ldf * (K₁ : ℝ) ^ 2 / ‖g‖ ≤ Ldf * (K₁ : ℝ) ^ 2 / ‖g‖ + 1 := by linarith
      exact this.trans (le_max_right _ _)
    exact h_inner_le.trans (mul_le_mul_of_nonneg_right hM_ge (sq_nonneg δ))
  · classical
    let ψ : Space n → f'.ker := fun y =>
      if h : ∃ w ∈ Bδ, φ w = y then h.choose else 0
    have hψ_φ : ∀ w ∈ Bδ, ψ (φ w) = w := by
      intro w hw
      have hex : ∃ w' ∈ Bδ, φ w' = φ w := ⟨w, hw, rfl⟩
      simp only [ψ, dif_pos hex]
      have hspec := hex.choose_spec
      have hzero := h_anti hex.choose hspec.1 w hw
      rw [hspec.2, sub_self, norm_zero, mul_zero] at hzero
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
    have hψ_lip : LipschitzOnWith 2 ψ E := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      rintro y₁ ⟨w₁, hw₁, rfl⟩ y₂ ⟨w₂, hw₂, rfl⟩
      rw [hψ_φ w₁ hw₁, hψ_φ w₂ hw₂, dist_eq_norm, dist_eq_norm]
      simpa using h_anti w₁ hw₁ w₂ hw₂
    have hBδ_sub : Bδ ⊆ ψ '' E := by
      intro w hw
      exact ⟨φ w, ⟨w, hw, rfl⟩, hψ_φ w hw⟩
    have hμ_ball : Measure.hausdorffMeasure ((n : ℝ) - 1) Bδ =
        ENNReal.ofReal (δ ^ (n - 1)) * μK (Metric.ball (0 : f'.ker) 1) := by
      rw [hd_eq]
      change μK (Metric.ball (0 : f'.ker) δ) = _
      rw [Measure.addHaar_ball_of_pos μK (0 : f'.ker) hδ_pos, hfinrank]
    have hle : Measure.hausdorffMeasure ((n : ℝ) - 1) Bδ ≤
        c2 * Measure.hausdorffMeasure ((n : ℝ) - 1) E :=
      (measure_mono hBδ_sub).trans (hψ_lip.hausdorffMeasure_image_le hd_nonneg)
    rw [hμ_ball] at hle
    calc c_cap * ENNReal.ofReal (δ ^ (n - 1))
        = (ENNReal.ofReal (δ ^ (n - 1)) * μK (Metric.ball (0 : f'.ker) 1)) / c2 := by
            simp only [c_cap, ENNReal.div_eq_inv_mul]
            ring
      _ ≤ (c2 * Measure.hausdorffMeasure ((n : ℝ) - 1) E) / c2 :=
            ENNReal.div_le_div_right hle c2
      _ = Measure.hausdorffMeasure ((n : ℝ) - 1) E := by
            rw [mul_comm, ENNReal.mul_div_cancel_right hc2_pos.ne' hc2_ne_top]

/-- Self-adjoint anisotropic scaling map `x ↦ a x + (b - a) ⟨u₀, x⟩ u₀`. -/
private noncomputable def anisoCLM {n : ℕ} (u₀ : Space n) (a b : ℝ) :
    Space n →L[ℝ] Space n :=
  a • ContinuousLinearMap.id ℝ (Space n) + (b - a) • (innerSL ℝ u₀).smulRight u₀

private lemma anisoCLM_apply {n : ℕ} (u₀ : Space n) (a b : ℝ) (x : Space n) :
    anisoCLM u₀ a b x = a • x + ((b - a) * inner ℝ u₀ x) • u₀ := by
  simp [anisoCLM, smul_smul]

private lemma anisoCLM_comp {n : ℕ} {u₀ : Space n} (hu₀ : ‖u₀‖ = 1)
    (a₁ b₁ a₂ b₂ : ℝ) (x : Space n) :
    anisoCLM u₀ a₁ b₁ (anisoCLM u₀ a₂ b₂ x) = anisoCLM u₀ (a₁ * a₂) (b₁ * b₂) x := by
  have hu₀_sq : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  simp only [anisoCLM_apply, inner_add_right, inner_smul_right, hu₀_sq, smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

private noncomputable def anisoCLE {n : ℕ} (u₀ : Space n) (hu₀ : ‖u₀‖ = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Space n ≃L[ℝ] Space n := by
  refine ContinuousLinearEquiv.equivOfInverse (anisoCLM u₀ a b) (anisoCLM u₀ a⁻¹ b⁻¹) ?_ ?_
  · intro x
    rw [anisoCLM_comp hu₀, inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne']
    simp [anisoCLM_apply]
  · intro x
    rw [anisoCLM_comp hu₀, mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne']
    simp [anisoCLM_apply]

private lemma anisoCLE_selfAdjoint {n : ℕ} (u₀ : Space n) (hu₀ : ‖u₀‖ = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x y : Space n) :
    inner ℝ (anisoCLE u₀ hu₀ a b ha hb x) y = inner ℝ x (anisoCLE u₀ hu₀ a b ha hb y) := by
  change inner ℝ (anisoCLM u₀ a b x) y = inner ℝ x (anisoCLM u₀ a b y)
  simp only [anisoCLM_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm x u₀]
  ring

private lemma anisoCLE_det {n : ℕ} (hn : 1 ≤ n) (u₀ : Space n) (hu₀ : ‖u₀‖ = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    LinearMap.det ((anisoCLE u₀ hu₀ a b ha hb : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n) =
      a ^ (n - 1) * b := by
  have hu₀_ne : u₀ ≠ 0 := by intro h; rw [h, norm_zero] at hu₀; norm_num at hu₀
  have hu₀_sq : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  set K : Submodule ℝ (Space n) := Submodule.span ℝ {u₀}
  have hcompl : IsCompl K Kᗮ := K.isCompl_orthogonal
  let e : (K × Kᗮ) ≃ₗ[ℝ] Space n := K.prodEquivOfIsCompl Kᗮ hcompl
  let A : Space n →ₗ[ℝ] Space n := (anisoCLE u₀ hu₀ a b ha hb : Space n →L[ℝ] Space n)
  let D : K × Kᗮ →ₗ[ℝ] K × Kᗮ := LinearMap.prodMap (b • LinearMap.id) (a • LinearMap.id)
  have hconj : e.symm.toLinearMap ∘ₗ A ∘ₗ e.toLinearMap = D := by
    apply LinearMap.ext
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    have hAe : e (⟨p, hp⟩, ⟨q, hq⟩) = p + q := rfl
    have hDe : e (D (⟨p, hp⟩, ⟨q, hq⟩)) = b • p + a • q := rfl
    rw [hAe, hDe]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    have hq_orth : inner ℝ u₀ q = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hq
    change anisoCLM u₀ a b (c • u₀ + q) = b • (c • u₀) + a • q
    simp only [anisoCLM_apply, inner_add_right, inner_smul_right, hu₀_sq, hq_orth,
      smul_add, smul_smul]
    rw [add_right_comm, ← add_smul]
    congr 2
    ring
  have hdet_eq : LinearMap.det A = LinearMap.det D := by
    rw [← hconj]
    exact (LinearMap.det_conj A e.symm).symm
  rw [hdet_eq, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul]
  simp only [LinearMap.det_id, mul_one]
  have hdimK : Module.finrank ℝ K = 1 := finrank_span_singleton hu₀_ne
  have hdimK_orth : Module.finrank ℝ Kᗮ = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    have hdom : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    omega
  rw [hdimK, hdimK_orth, pow_one, mul_comm]

private lemma anisoCLE_symm_norm_le_one {n : ℕ} (u₀ : Space n) (hu₀ : ‖u₀‖ = 1)
    {M₀ δ : ℝ} (hM₀ : 0 < M₀) (hδ : 0 < δ) {v : Space n}
    (hv_norm : ‖v‖ ≤ M₀ * δ) (hv_inner : |inner ℝ u₀ v| ≤ M₀ * δ ^ 2) :
    ‖(anisoCLE u₀ hu₀ (2 * M₀ * δ) (2 * M₀ * δ ^ 2) (by positivity) (by positivity)).symm v‖ ≤ 1 := by
  set a : ℝ := 2 * M₀ * δ
  set b : ℝ := 2 * M₀ * δ ^ 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hu₀_sq : inner ℝ u₀ u₀ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
  set c : ℝ := inner ℝ u₀ v
  set vp : Space n := v - c • u₀
  have hvp_orth : inner ℝ vp u₀ = 0 := by
    simp [vp, c, inner_sub_left, inner_smul_left, real_inner_comm, hu₀]
  have hv_split : v = vp + c • u₀ := by simp [vp]
  have hvp_norm_sq : ‖vp‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hpyth : ‖v‖ ^ 2 = ‖vp‖ ^ 2 + ‖c • u₀‖ ^ 2 := by
      conv_lhs => rw [hv_split]
      rw [norm_add_sq_real, inner_smul_right, hvp_orth, mul_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖c • u₀‖]
  have hsymm_eq : (anisoCLE u₀ hu₀ a b ha hb).symm v = a⁻¹ • vp + (b⁻¹ * c) • u₀ := by
    change anisoCLM u₀ a⁻¹ b⁻¹ v = _
    simp only [anisoCLM_apply, vp, c]
    module
  have hnorm_sq : ‖(anisoCLE u₀ hu₀ a b ha hb).symm v‖ ^ 2 ≤ 1 := by
    rw [hsymm_eq, norm_add_sq_real, inner_smul_left, inner_smul_right, hvp_orth,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, hu₀, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow]
    have h1 : (a⁻¹) ^ 2 * ‖vp‖ ^ 2 ≤ 1 / 4 := by
      have hvp2 : ‖vp‖ ^ 2 ≤ (M₀ * δ) ^ 2 :=
        hvp_norm_sq.trans (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2)
      calc (a⁻¹) ^ 2 * ‖vp‖ ^ 2
          ≤ (a⁻¹) ^ 2 * (M₀ * δ) ^ 2 := mul_le_mul_of_nonneg_left hvp2 (sq_nonneg _)
        _ = 1 / 4 := by simp only [a]; field_simp [hM₀.ne', hδ.ne']; ring
    have h2 : (b⁻¹) ^ 2 * c ^ 2 ≤ 1 / 4 := by
      have hc2 : c ^ 2 ≤ (M₀ * δ ^ 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hv_inner 2
      calc (b⁻¹) ^ 2 * c ^ 2
          ≤ (b⁻¹) ^ 2 * (M₀ * δ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
        _ = 1 / 4 := by simp only [b]; field_simp [hM₀.ne', hδ.ne']; ring
    linarith
  nlinarith [norm_nonneg ((anisoCLE u₀ hu₀ a b ha hb).symm v)]

/-- Change of variables for `eLpNorm` of `𝓕⁻ (h₀ ∘ A⁻¹(· - x₀))`. -/
private lemma eLpNorm_fourierInv_aniso {n : ℕ} (h₀ : SchwartzMap (Space n) ℂ)
    (A : Space n ≃L[ℝ] Space n)
    (hA_sa : ∀ x y : Space n, inner ℝ (A x) y = inner ℝ x (A y))
    (hA_det_pos : 0 < LinearMap.det ((A : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n))
    (x₀ : Space n) (hA : SchwartzMap (Space n) ℂ)
    (hhA : ∀ ξ : Space n, hA ξ = h₀ (A.symm (ξ - x₀)))
    {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm ((𝓕⁻ hA : SchwartzMap (Space n) ℂ) : Space n → ℂ) p volume =
      ENNReal.ofReal (LinearMap.det ((A : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n)) ^
          (1 - p⁻¹).toReal *
        eLpNorm ((𝓕⁻ h₀ : SchwartzMap (Space n) ℂ) : Space n → ℂ) p volume := by
  set d : ℝ := LinearMap.det ((A : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n)
  have hd_ne : d ≠ 0 := hA_det_pos.ne'
  have hdet_symm : LinearMap.det ((A.symm : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n) = d⁻¹ := by
    exact LinearEquiv.det_coe_symm A.toLinearEquiv
  have hmap_A : Measure.map A volume = ENNReal.ofReal |d⁻¹| • volume := by
    simpa [d] using Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space n)))
      (f := ((A : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n)) hd_ne
  have hmap_Asymm : Measure.map A.symm volume = ENNReal.ofReal |d| • volume := by
    have hdet_symm' : LinearMap.det (A.symm.toLinearEquiv : Space n →ₗ[ℝ] Space n) = d⁻¹ :=
      hdet_symm
    have hdet_symm_ne : LinearMap.det (A.symm.toLinearEquiv : Space n →ₗ[ℝ] Space n) ≠ 0 := by
      rw [hdet_symm']; exact inv_ne_zero hd_ne
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Space n)))
      (f := (A.symm.toLinearEquiv : Space n →ₗ[ℝ] Space n)) hdet_symm_ne
    rw [hdet_symm', inv_inv] at h
    exact h
  -- Pointwise norm identity: ‖(𝓕⁻ hA) x‖ = d * ‖(𝓕⁻ h₀) (A x)‖
  have hnorm_pt : ∀ x : Space n,
      ‖((𝓕⁻ hA : SchwartzMap (Space n) ℂ) : Space n → ℂ) x‖ =
        ‖d • ((𝓕⁻ h₀ : SchwartzMap (Space n) ℂ) : Space n → ℂ) (A x)‖ := by
    intro x
    have hLHS : ((𝓕⁻ hA : SchwartzMap (Space n) ℂ) : Space n → ℂ) x =
        ∫ ξ : Space n, Real.fourierChar (inner ℝ ξ x) • h₀ (A.symm (ξ - x₀)) := by
      have hcoe := congrFun (SchwartzMap.fourierInv_coe hA) x
      rw [hcoe, Real.fourierInv_eq]
      congr 1; ext ξ; rw [hhA ξ]
    have hRHS : ((𝓕⁻ h₀ : SchwartzMap (Space n) ℂ) : Space n → ℂ) (A x) =
        ∫ η : Space n, Real.fourierChar (inner ℝ η (A x)) • h₀ η := by
      have hcoe := congrFun (SchwartzMap.fourierInv_coe h₀) (A x)
      rw [hcoe, Real.fourierInv_eq]
    rw [hLHS, hRHS]
    -- Translate ξ = y + x₀
    have htrans : ∫ ξ : Space n, Real.fourierChar (inner ℝ ξ x) • h₀ (A.symm (ξ - x₀)) =
        Real.fourierChar (inner ℝ x₀ x) •
          ∫ y : Space n, Real.fourierChar (inner ℝ y x) • h₀ (A.symm y) := by
      rw [← integral_add_right_eq_self
        (fun ξ : Space n => Real.fourierChar (inner ℝ ξ x) • h₀ (A.symm (ξ - x₀))) x₀]
      simp only [add_sub_cancel_right, Circle.smul_def, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; ext y
      rw [inner_add_left, AddChar.map_add_eq_mul, Circle.coe_mul,
        mul_comm (↑(Real.fourierChar (inner ℝ y x)) : ℂ), mul_assoc]
    -- Linear change of variables η = A.symm y
    let G : Space n → ℂ := fun η => Real.fourierChar (inner ℝ η (A x)) • h₀ η
    have hcomp_eq : ∀ y : Space n,
        Real.fourierChar (inner ℝ y x) • h₀ (A.symm y) = G (A.symm y) := by
      intro y
      simp only [G]
      rw [← hA_sa (A.symm y) x, A.apply_symm_apply]
    have hlin : ∫ y : Space n, Real.fourierChar (inner ℝ y x) • h₀ (A.symm y) =
        d • ∫ η : Space n, G η := by
      simp_rw [hcomp_eq]
      have hmeas_emb : MeasurableEmbedding (A.symm : Space n → Space n) :=
        A.symm.toHomeomorph.measurableEmbedding
      have h1 : ∫ y : Space n, G (A.symm y) ∂volume =
          ∫ η : Space n, G η ∂(Measure.map A.symm volume) :=
        (hmeas_emb.integral_map G).symm
      rw [h1, hmap_Asymm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg d),
        abs_of_pos hA_det_pos]
    rw [htrans, hlin, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  -- Now compute eLpNorm
  have hcong : eLpNorm ((𝓕⁻ hA : SchwartzMap (Space n) ℂ) : Space n → ℂ) p volume =
      eLpNorm (d • (((𝓕⁻ h₀ : SchwartzMap (Space n) ℂ) : Space n → ℂ) ∘ A)) p volume :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hnorm_pt)
  rw [hcong, eLpNorm_const_smul]
  have hmp : MeasurePreserving A volume (Measure.map A volume) := ⟨A.continuous.measurable, rfl⟩
  have hcomp_lp : eLpNorm (((𝓕⁻ h₀ : SchwartzMap (Space n) ℂ) : Space n → ℂ) ∘ A) p volume =
      eLpNorm ((𝓕⁻ h₀ : SchwartzMap (Space n) ℂ) : Space n → ℂ) p (Measure.map A volume) :=
    eLpNorm_comp_measurePreserving (𝓕⁻ h₀).continuous.aestronglyMeasurable hmp
  rw [Real.enorm_eq_ofReal_abs, abs_of_pos hA_det_pos, hcomp_lp, hmap_A,
    eLpNorm_smul_measure_of_ne_zero (by simp [hd_ne]),
    smul_eq_mul, ← mul_assoc]
  congr 1
  rw [abs_of_pos (inv_pos.mpr hA_det_pos),
    ENNReal.ofReal_inv_of_pos hA_det_pos, ENNReal.inv_rpow]
  have hsub_eq : (1 - p⁻¹).toReal = 1 - (1 / p).toReal := by
    rw [one_div, ENNReal.toReal_sub_of_le (ENNReal.inv_lt_one.mpr hp).le ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hsub_eq, ENNReal.rpow_sub _ _ (ENNReal.ofReal_pos.mpr hA_det_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.rpow_one, ← div_eq_mul_inv]

theorem main : OMA.R_mo_294500_R1.H2 := by
  intro n hn p q hp hq hknapp S hS hEst
  obtain ⟨C, hC_pos, hC_bound⟩ := hEst
  obtain ⟨x₀, U₀, F, hx₀S, hU₀, hx₀U₀, hFU₀, hSchar, hDF_ne⟩ := exists_interior_defining_fun hS
  obtain ⟨u₀, hu₀, δ₀, M₀, hδ₀_pos, hM₀_pos, c_cap, hc_cap_pos, hc_cap_ne_top, hcap⟩ :=
    exists_knapp_cap hn hx₀S hU₀ hx₀U₀ hFU₀ hSchar hDF_ne
  -- Build smooth bump h₀ = 1 on closedBall 0 1
  let b₀ : ContDiffBump (0 : Space n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let h₀_fun : Space n → ℂ := fun η => (b₀ η : ℂ)
  have hh₀_supp : HasCompactSupport h₀_fun := b₀.hasCompactSupport.comp_left Complex.ofReal_zero
  have hh₀_smooth : ContDiff ℝ ∞ h₀_fun := Complex.ofRealCLM.contDiff.comp b₀.contDiff
  let h₀ : SchwartzMap (Space n) ℂ := hh₀_supp.toSchwartzMap hh₀_smooth
  -- Exponents α < β in ℝ
  have hLHS_ne_top : ((n : ℝ≥0∞) - 1) * q⁻¹ ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) tsub_le_self
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hq)
  have hRHS_ne_top : ((n : ℝ≥0∞) + 1) * (1 - p⁻¹) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hαβ : (((n : ℝ≥0∞) - 1) * q⁻¹).toReal < (((n : ℝ≥0∞) + 1) * (1 - p⁻¹)).toReal :=
    ENNReal.toReal_strict_mono hRHS_ne_top hknapp
  set α : ℝ := ((n - 1 : ℕ) : ℝ) * (1 / q.toReal)
  set β : ℝ := ((n + 1 : ℕ) : ℝ) * (1 - p⁻¹).toReal
  have hα_eq : (((n : ℝ≥0∞) - 1) * q⁻¹).toReal = α := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (by exact_mod_cast hn) (ENNReal.natCast_ne_top n),
      ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_inv, ← one_div]
    simp [α, Nat.cast_sub hn]
  have hβ_eq : (((n : ℝ≥0∞) + 1) * (1 - p⁻¹)).toReal = β := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
    simp [β]
  rw [hα_eq, hβ_eq] at hαβ
  -- Finite constant B independent of δ
  set N₀ : ℝ≥0∞ := eLpNorm ((𝓕⁻ h₀ : SchwartzMap (Space n) ℂ) : Space n → ℂ) p volume
  have hN₀_lt : N₀ < ⊤ := ((𝓕⁻ h₀).memLp p volume).eLpNorm_lt_top
  set c_cap_q : ℝ≥0∞ := c_cap ^ (1 / q.toReal)
  have hc_cap_q_pos : 0 < c_cap_q := ENNReal.rpow_pos hc_cap_pos hc_cap_ne_top
  have hc_cap_q_ne_top : c_cap_q ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc_cap_ne_top).ne
  set B_enn : ℝ≥0∞ :=
    (ENNReal.ofReal C * ENNReal.ofReal ((2 * M₀) ^ n) ^ (1 - p⁻¹).toReal * N₀) / c_cap_q
  have hB_lt : B_enn < ⊤ := by
    refine ENNReal.div_lt_top ?_ hc_cap_q_pos.ne'
    refine (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) hN₀_lt).ne
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  set B : ℝ := B_enn.toReal
  have hB_nonneg : 0 ≤ B := ENNReal.toReal_nonneg
  -- Choose δ ∈ (0, min δ₀ 1) small enough that (B + 1) * δ^(β - α) < 1
  have hβα_pos : 0 < β - α := sub_pos.mpr hαβ
  set δ : ℝ := min (δ₀ / 2) ((B + 1) ^ (-(β - α)⁻¹) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos (Real.rpow_pos_of_pos (by linarith) _))
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  -- Apply restriction estimate to f_δ = 𝓕⁻ h_δ
  obtain ⟨E, hES, hE_bd, hE_meas⟩ := hcap δ hδ_pos hδ_lt
  set a : ℝ := 2 * M₀ * δ
  set b : ℝ := 2 * M₀ * δ ^ 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  let A : Space n ≃L[ℝ] Space n := anisoCLE u₀ hu₀ a b ha hb
  have hA_det : LinearMap.det ((A : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n) =
      (2 * M₀) ^ n * δ ^ (n + 1) := by
    rw [anisoCLE_det hn u₀ hu₀ a b ha hb]
    have hpow : (2 * M₀) ^ (n - 1) * (2 * M₀) = (2 * M₀) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hδpow : δ ^ (n - 1) * δ ^ 2 = δ ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    calc a ^ (n - 1) * b
        = ((2 * M₀) ^ (n - 1) * δ ^ (n - 1)) * (2 * M₀ * δ ^ 2) := by
            simp only [a, b, mul_pow]
      _ = ((2 * M₀) ^ (n - 1) * (2 * M₀)) * (δ ^ (n - 1) * δ ^ 2) := by ring
      _ = (2 * M₀) ^ n * δ ^ (n + 1) := by rw [hpow, hδpow]
  have hA_det_pos : 0 < LinearMap.det ((A : Space n →L[ℝ] Space n) : Space n →ₗ[ℝ] Space n) := by
    rw [hA_det]; positivity
  let φ_aff : Space n ≃ₜ Space n := (Homeomorph.subRight x₀).trans A.symm.toHomeomorph
  let hA_fun : Space n → ℂ := h₀_fun ∘ φ_aff
  have hhA_supp : HasCompactSupport hA_fun := hh₀_supp.comp_homeomorph φ_aff
  have hhA_smooth : ContDiff ℝ ∞ hA_fun :=
    hh₀_smooth.comp (A.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  let hA : SchwartzMap (Space n) ℂ := hhA_supp.toSchwartzMap hhA_smooth
  have hhA_apply : ∀ ξ : Space n, hA ξ = h₀ (A.symm (ξ - x₀)) := fun _ => rfl
  let fA : SchwartzMap (Space n) ℂ := 𝓕⁻ hA
  have h_est := hC_bound fA
  -- Compute LHS lower bound
  have hFfA : 𝓕 (fA : Space n → ℂ) = (hA : Space n → ℂ) := by
    rw [← SchwartzMap.fourier_coe fA]
    exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq hA)
  set μS : Measure (Space n) := (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S
  set B_set : Set (Space n) := S ∩ {ξ : Space n | ‖A.symm (ξ - x₀)‖ ≤ 1}
  have hB_meas : MeasurableSet B_set := by
    refine hS.2.1.isClosed.measurableSet.inter ?_
    exact isClosed_le (continuous_norm.comp (A.symm.continuous.comp (continuous_id.sub continuous_const)))
      continuous_const |>.measurableSet
  have hE_sub_B : E ⊆ B_set := by
    intro ξ hξ
    refine ⟨hES hξ, ?_⟩
    exact anisoCLE_symm_norm_le_one u₀ hu₀ hM₀_pos hδ_pos (hE_bd ξ hξ).1 (hE_bd ξ hξ).2
  have hμB_ge : c_cap * ENNReal.ofReal (δ ^ (n - 1)) ≤ μS B_set := by
    have hB_inter : B_set ∩ S = B_set := Set.inter_eq_left.mpr Set.inter_subset_left
    rw [Measure.restrict_apply hB_meas, hB_inter]
    exact hE_meas.trans (measure_mono hE_sub_B)
  have hμB_ne_zero : μS B_set ≠ 0 := by
    have hpos : 0 < c_cap * ENNReal.ofReal (δ ^ (n - 1)) :=
      ENNReal.mul_pos hc_cap_pos.ne' (ENNReal.ofReal_pos.mpr (pow_pos hδ_pos _)).ne'
    exact (lt_of_lt_of_le hpos hμB_ge).ne'
  have hind_le : ∀ ξ : Space n, ‖B_set.indicator (fun _ => (1 : ℂ)) ξ‖ ≤ ‖hA ξ‖ := by
    intro ξ
    by_cases hξ : ξ ∈ B_set
    · rw [Set.indicator_of_mem hξ, norm_one, hhA_apply]
      have hmem : A.symm (ξ - x₀) ∈ Metric.closedBall (0 : Space n) b₀.rIn := by
        simpa [b₀, Metric.mem_closedBall] using hξ.2
      change 1 ≤ ‖(b₀ (A.symm (ξ - x₀)) : ℂ)‖
      rw [b₀.one_of_mem_closedBall hmem, Complex.ofReal_one, norm_one]
    · rw [Set.indicator_of_notMem hξ, norm_zero]
      exact norm_nonneg _
  have hq_ne_zero : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hLHS_ge : c_cap_q * ENNReal.ofReal (δ ^ α) ≤ eLpNorm (𝓕 (fA : Space n → ℂ)) q μS := by
    rw [hFfA]
    have h1 : eLpNorm (B_set.indicator (fun _ => (1 : ℂ))) q μS ≤ eLpNorm (hA : Space n → ℂ) q μS :=
      eLpNorm_mono hind_le
    rw [eLpNorm_indicator_const' hB_meas hμB_ne_zero hq_ne_zero] at h1
    simp only [enorm_one, one_mul] at h1
    have h2 : (c_cap * ENNReal.ofReal (δ ^ (n - 1))) ^ (1 / q.toReal) ≤
        μS B_set ^ (1 / q.toReal) :=
      ENNReal.rpow_le_rpow hμB_ge (by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (pow_pos hδ_pos _),
      ← Real.rpow_natCast δ (n - 1), ← Real.rpow_mul hδ_pos.le] at h2
    exact h2.trans h1
  -- Compute RHS upper bound
  have hRHS_eq : ENNReal.ofReal C * eLpNorm (fA : Space n → ℂ) p volume =
      ENNReal.ofReal C * ENNReal.ofReal ((2 * M₀) ^ n) ^ (1 - p⁻¹).toReal * N₀ *
        ENNReal.ofReal (δ ^ β) := by
    rw [eLpNorm_fourierInv_aniso h₀ A (anisoCLE_selfAdjoint u₀ hu₀ a b ha hb) hA_det_pos x₀ hA
      hhA_apply hp, hA_det, ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_rpow_of_pos (pow_pos hδ_pos _),
      ← Real.rpow_natCast δ (n + 1), ← Real.rpow_mul hδ_pos.le]
    ring
  -- Combine LHS ≤ RHS and derive contradiction with δ
  have hcomb : ENNReal.ofReal (δ ^ α) ≤ B_enn * ENNReal.ofReal (δ ^ β) := by
    have hle : c_cap_q * ENNReal.ofReal (δ ^ α) ≤
        ENNReal.ofReal C * ENNReal.ofReal ((2 * M₀) ^ n) ^ (1 - p⁻¹).toReal * N₀ *
          ENNReal.ofReal (δ ^ β) := by
      rw [← hRHS_eq]
      exact hLHS_ge.trans h_est
    calc ENNReal.ofReal (δ ^ α)
        = (c_cap_q * ENNReal.ofReal (δ ^ α)) / c_cap_q := by
            rw [mul_comm, ENNReal.mul_div_cancel_right hc_cap_q_pos.ne' hc_cap_q_ne_top]
      _ ≤ (ENNReal.ofReal C * ENNReal.ofReal ((2 * M₀) ^ n) ^ (1 - p⁻¹).toReal * N₀ *
            ENNReal.ofReal (δ ^ β)) / c_cap_q := ENNReal.div_le_div_right hle c_cap_q
      _ = B_enn * ENNReal.ofReal (δ ^ β) := by
            simp only [B_enn]
            rw [ENNReal.mul_div_right_comm]
  have hreal : δ ^ α ≤ B * δ ^ β := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB_lt.ne ENNReal.ofReal_ne_top) hcomb
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hδ_pos.le _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ_pos.le _)] at h1
    exact h1
  have hδ_lt_pow : δ < (B + 1) ^ (-(β - α)⁻¹) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (Real.rpow_pos_of_pos (by linarith) _))
  have hpow_lt : δ ^ (β - α) < (B + 1)⁻¹ := by
    have h1 : δ ^ (β - α) < ((B + 1) ^ (-(β - α)⁻¹)) ^ (β - α) :=
      Real.rpow_lt_rpow hδ_pos.le hδ_lt_pow hβα_pos
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ B + 1), neg_mul,
      inv_mul_cancel₀ hβα_pos.ne', Real.rpow_neg_one] at h1
    exact h1
  have hmul_lt : (B + 1) * δ ^ (β - α) < 1 := by
    have h1 := mul_lt_mul_of_pos_left hpow_lt (by linarith : 0 < B + 1)
    rwa [mul_inv_cancel₀ (by linarith : B + 1 ≠ 0)] at h1
  have hcontra : 1 ≤ B * δ ^ (β - α) := by
    have hδα_pos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ_pos α
    have hdiv : δ ^ β = δ ^ α * δ ^ (β - α) := by
      rw [← Real.rpow_add hδ_pos]; congr 1; ring
    rw [hdiv] at hreal
    nlinarith [Real.rpow_pos_of_pos hδ_pos (β - α)]
  nlinarith [Real.rpow_pos_of_pos hδ_pos (β - α)]

end OMA.P_mo_294500_R1_H2

theorem OMA.solution : OMA.R_mo_294500_R1.H2 := OMA.P_mo_294500_R1_H2.main
