import OMAReductions.R_mo_294500_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H1

open OMA.S_mo_294500 MeasureTheory
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

private lemma local_hausdorffMeasure_lt_top {n : ℕ} (hn : 1 ≤ n) {S : Set (Space n)}
    (hS : CurvedHypersurface S) {x : Space n} (hx : x ∈ S) :
    ∃ W : Set (Space n), IsOpen W ∧ x ∈ W ∧
      Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ W) < ⊤ := by
  obtain ⟨_, _, hSloc⟩ := hS
  obtain ⟨U, F, G, hU, hxU, hFU, _, hSchar, ⟨hDF_ne, _⟩, _⟩ := hSloc x hx
  set f' : Space n →L[ℝ] ℝ := fderiv ℝ F x
  have hF_at : ContDiffAt ℝ ∞ F x := hFU.contDiffAt (hU.mem_nhds hxU)
  have hf_strict : HasStrictFDerivAt F f' x := hF_at.hasStrictFDerivAt (by simp)
  have hf'_range : LinearMap.range f'.toLinearMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    have hv_ex : ∃ v : Space n, f' v ≠ 0 := by
      by_contra h
      push Not at h
      exact hDF_ne (ContinuousLinearMap.ext h)
    obtain ⟨v, hv⟩ := hv_ex
    intro r
    refine ⟨(r / f' v) • v, ?_⟩
    simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have hFx : F x = 0 := ((hSchar x hxU).mp hx).1
  set φ : f'.ker → Space n := hf_strict.implicitFunction F f' hf'_range (F x)
  have hφ_deriv : HasStrictFDerivAt φ f'.ker.subtypeL 0 :=
    hf_strict.to_implicitFunction hf'_range
  obtain ⟨K, t, ht_nhds, hK⟩ := hφ_deriv.exists_lipschitzOnWith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hK_ball : LipschitzOnWith K φ (Metric.closedBall (0 : f'.ker) (r / 2)) :=
    hK.mono ((Metric.closedBall_subset_ball (by linarith)).trans hr_sub)
  set e := hf_strict.implicitToOpenPartialHomeomorph F f' hf'_range
  have h_eq : ∀ᶠ y in nhds x,
      hf_strict.implicitFunction F f' hf'_range (F y) (e y).snd = y :=
    hf_strict.eq_implicitFunction hf'_range
  have he_cont : ContinuousAt (fun y => (e y).snd) x :=
    continuous_snd.continuousAt.comp
      (e.continuousAt (hf_strict.mem_implicitToOpenPartialHomeomorph_source hf'_range))
  have he_zero : (e x).snd = 0 := by simp [e]
  have h_ball : ∀ᶠ y in nhds x, (e y).snd ∈ Metric.closedBall (0 : f'.ker) (r / 2) := by
    have hmem : Metric.closedBall (0 : f'.ker) (r / 2) ∈ nhds ((e x).snd) := by
      rw [he_zero]
      exact Metric.closedBall_mem_nhds 0 hr2_pos
    exact he_cont.preimage_mem_nhds hmem
  have h_all : ∀ᶠ y in nhds x,
      y ∈ U ∧ hf_strict.implicitFunction F f' hf'_range (F y) (e y).snd = y ∧
        (e y).snd ∈ Metric.closedBall (0 : f'.ker) (r / 2) :=
    Filter.Eventually.and (hU.mem_nhds hxU) (h_eq.and h_ball)
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := mem_nhds_iff.mp h_all
  refine ⟨W, hW_open, hxW, ?_⟩
  have hsub : S ∩ W ⊆ φ '' Metric.closedBall (0 : f'.ker) (r / 2) := by
    rintro y ⟨hyS, hyW⟩
    obtain ⟨hyU, hy_eq, hy_ball⟩ := hW_sub hyW
    refine ⟨(e y).snd, hy_ball, ?_⟩
    have hFy : F y = 0 := ((hSchar y hyU).mp hyS).1
    dsimp only [φ]
    rw [hFx, ← hFy]
    exact hy_eq
  have hfinrank : Module.finrank ℝ f'.ker = n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f'.toLinearMap
    have hrange_dim : Module.finrank ℝ (LinearMap.range f'.toLinearMap) = 1 := by
      rw [hf'_range, finrank_top, Module.finrank_self]
    have hdom_dim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    omega
  have hd_eq : ((n : ℝ) - 1) = (Module.finrank ℝ f'.ker : ℝ) := by
    rw [hfinrank, Nat.cast_sub hn, Nat.cast_one]
  have hd_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    rw [hd_eq]
    exact Nat.cast_nonneg _
  have hball_lt : Measure.hausdorffMeasure ((n : ℝ) - 1)
      (Metric.closedBall (0 : f'.ker) (r / 2)) < ⊤ := by
    rw [hd_eq]
    have : (Measure.hausdorffMeasure (Module.finrank ℝ f'.ker : ℝ) :
        Measure f'.ker).IsAddHaarMeasure :=
      MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := f'.ker)
    exact (isCompact_closedBall (0 : f'.ker) (r / 2)).measure_lt_top
  have hle : Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ W) ≤
      (K : ℝ≥0∞) ^ ((n : ℝ) - 1) *
        Measure.hausdorffMeasure ((n : ℝ) - 1) (Metric.closedBall (0 : f'.ker) (r / 2)) :=
    (measure_mono hsub).trans (hK_ball.hausdorffMeasure_image_le hd_nonneg)
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd_nonneg ENNReal.coe_ne_top) hball_lt)

private lemma curvedHypersurface_hausdorffMeasure_lt_top {n : ℕ} (hn : 1 ≤ n)
    {S : Set (Space n)} (hS : CurvedHypersurface S) :
    Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤ := by
  have hScomp : IsCompact S := hS.2.1
  choose W hW_open hxW hW_lt using fun x : S => local_hausdorffMeasure_lt_top hn hS x.2
  obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover (fun x : S => W x) (fun x => hW_open x)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  have hsub : S ⊆ ⋃ x ∈ t, S ∩ W x := by
    intro y hy
    obtain ⟨x, hx, hyW⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hy, hyW⟩
  calc Measure.hausdorffMeasure ((n : ℝ) - 1) S
      ≤ Measure.hausdorffMeasure ((n : ℝ) - 1) (⋃ x ∈ t, S ∩ W x) := measure_mono hsub
    _ ≤ ∑ x ∈ t, Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ W x) :=
        measure_biUnion_finset_le t _
    _ < ⊤ := ENNReal.sum_lt_top.mpr (fun x _ => hW_lt x)

private lemma norm_fourier_le_integral_norm {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    (ξ : Space n) :
    ‖𝓕 (f : Space n → ℂ) ξ‖ ≤ ∫ x : Space n, ‖f x‖ := by
  calc ‖𝓕 (f : Space n → ℂ) ξ‖
      = ‖∫ x : Space n, Real.fourierChar (-inner ℝ x ξ) • f x‖ := by
          rw [Real.fourier_eq]
    _ ≤ ∫ x : Space n, ‖Real.fourierChar (-inner ℝ x ξ) • f x‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ x : Space n, ‖f x‖ := by
          simp

theorem main : OMA.R_mo_294500_R1.H1 := by
  intro n hn q hq S hS
  set μ : Measure (Space n) := (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S
  have hμ_univ : μ Set.univ < ⊤ := by
    simpa [μ] using curvedHypersurface_hausdorffMeasure_lt_top hn hS
  set M : ℝ≥0∞ := μ Set.univ ^ q.toReal⁻¹
  have hM_lt : M < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hμ_univ.ne
  refine ⟨M.toReal + 1, by positivity, ?_⟩
  have hM_le : M ≤ ENNReal.ofReal (M.toReal + 1) := by
    calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_lt.ne).symm
      _ ≤ ENNReal.ofReal (M.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  intro f
  have hbound : ∀ᵐ ξ ∂μ, ‖𝓕 (f : Space n → ℂ) ξ‖ ≤ ∫ x : Space n, ‖f x‖ :=
    Filter.Eventually.of_forall (norm_fourier_le_integral_norm f)
  have h1 : eLpNorm (𝓕 (f : Space n → ℂ)) q μ ≤
      M * ENNReal.ofReal (∫ x : Space n, ‖f x‖) :=
    MeasureTheory.eLpNorm_le_of_ae_bound hbound
  have h2 : ENNReal.ofReal (∫ x : Space n, ‖f x‖) = eLpNorm (f : Space n → ℂ) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ofReal_integral_norm_eq_lintegral_enorm (f.integrable)]
  rw [h2] at h1
  exact h1.trans (by gcongr)

end OMA.P_mo_294500_R1_H1

theorem OMA.solution : OMA.R_mo_294500_R1.H1 := OMA.P_mo_294500_R1_H1.main
