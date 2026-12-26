import OMAReductions.R_mo_294500_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H1

open OMA.S_mo_294500 MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

private lemma hausdorffMeasure_ball_ker_lt_top {n : ℕ} (hn : 2 ≤ n)
    {f' : Space n →L[ℝ] ℝ} (hf'_range : LinearMap.range (f' : Space n →ₗ[ℝ] ℝ) = ⊤)
    (r : ℝ) :
    Measure.hausdorffMeasure ((n : ℝ) - 1)
      (Metric.ball (0 : LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) r) < ⊤ := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (f' : Space n →ₗ[ℝ] ℝ)
  rw [hf'_range, finrank_top, Module.finrank_self] at hrank
  have hdim_space : Module.finrank ℝ (Space n) = n := by
    simp [Space]
  have hdim_ker : Module.finrank ℝ (LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) = n - 1 := by
    omega
  have hdim_eq :
      Module.finrank ℝ (Fin (n - 1) → ℝ) =
        Module.finrank ℝ (LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) := by
    rw [Module.finrank_fin_fun, hdim_ker]
  let e : (Fin (n - 1) → ℝ) ≃L[ℝ] LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq hdim_eq
  have hbdd :
      Bornology.IsBounded
        (e.symm '' Metric.ball (0 : LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) r) :=
    e.symm.lipschitz.isBounded_image Metric.isBounded_ball
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Fin (n - 1) → ℝ)).mp hbdd
  have hsub :
      Metric.ball (0 : LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) r ⊆
        e '' Metric.ball (0 : Fin (n - 1) → ℝ) R := by
    intro y hy
    exact ⟨e.symm y, hR ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  have hd : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpi :
      (Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (Fin (n - 1) → ℝ)) = volume := by
    have hcard : ((Fintype.card (Fin (n - 1)) : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simp [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [← hcard]
    exact hausdorffMeasure_pi_real
  calc Measure.hausdorffMeasure ((n : ℝ) - 1)
        (Metric.ball (0 : LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) r)
      ≤ Measure.hausdorffMeasure ((n : ℝ) - 1)
          (e '' Metric.ball (0 : Fin (n - 1) → ℝ) R) := measure_mono hsub
    _ ≤ (‖(e : (Fin (n - 1) → ℝ) →L[ℝ] LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ))‖₊ : ℝ≥0∞) ^
          ((n : ℝ) - 1) *
          Measure.hausdorffMeasure ((n : ℝ) - 1)
            (Metric.ball (0 : Fin (n - 1) → ℝ) R) :=
        e.lipschitz.hausdorffMeasure_image_le hd _
    _ < ⊤ := by
        rw [hpi]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top)
          measure_ball_lt_top

private lemma exists_open_nhds_hausdorffMeasure_lt_top {n : ℕ} (hn : 2 ≤ n)
    {S : Set (Space n)} (hS : CurvedHypersurface S) {x : Space n} (hx : x ∈ S) :
    ∃ V : Set (Space n), IsOpen V ∧ x ∈ V ∧
      Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V) < ⊤ := by
  obtain ⟨U, F, G, hU, hxU, hF, _hG, hFG, hcurv, _hbdry⟩ := hS.2.2 x hx
  have hF_at : ContDiffAt ℝ ∞ F x := hF.contDiffAt (hU.mem_nhds hxU)
  let f' : Space n →L[ℝ] ℝ := fderiv ℝ F x
  have hf : HasStrictFDerivAt F f' x := hF_at.hasStrictFDerivAt (by simp)
  have hf'_ne : f' ≠ 0 := hcurv.1
  have hf'_range : LinearMap.range (f' : Space n →ₗ[ℝ] ℝ) = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v : Space n, f' v ≠ 0 := by
      by_contra h
      push Not at h
      exact hf'_ne (ContinuousLinearMap.ext h)
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
    exact ⟨(y / f' v) • v, by simp [hv]⟩
  have hker : (LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)).ClosedComplemented := by
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ))
    exact Submodule.ClosedComplemented.of_isCompl_isClosed hq
      (Submodule.closed_of_finiteDimensional _)
      (Submodule.closed_of_finiteDimensional _)
  let φ := hf.implicitFunctionDataOfComplemented F f' hf'_range hker
  obtain ⟨K, s, hs_nhds, hlip⟩ := φ.hasStrictFDerivAt_implicitFunction_fderiv.exists_lipschitzOnWith
  have hright_pt : φ.rightFun φ.pt = 0 := by
    change Classical.choose hker (x - x) = 0
    simp
  rw [hright_pt] at hs_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hlip_ball : LipschitzOnWith K (φ.implicitFunction (F x)) (Metric.ball 0 r) :=
    hlip.mono hr_sub
  let V : Set (Space n) :=
    U ∩ φ.toOpenPartialHomeomorph.source ∩ φ.rightFun ⁻¹' Metric.ball 0 r
  have hright_cont : Continuous φ.rightFun := by
    change Continuous (fun y : Space n => Classical.choose hker (y - x))
    exact (Classical.choose hker).continuous.comp (continuous_id.sub continuous_const)
  have hV_open : IsOpen V :=
    (hU.inter φ.toOpenPartialHomeomorph.open_source).inter
      (Metric.isOpen_ball.preimage hright_cont)
  have hxV : x ∈ V := by
    refine ⟨⟨hxU, φ.pt_mem_toOpenPartialHomeomorph_source⟩, ?_⟩
    change φ.rightFun φ.pt ∈ Metric.ball 0 r
    simp [hright_pt, hr_pos]
  have hFx : F x = 0 := ((hFG x hxU).mp hx).1
  have hsub : S ∩ V ⊆ φ.implicitFunction (F x) '' Metric.ball 0 r := by
    intro y ⟨hyS, ⟨hyU, hy_src⟩, hy_ball⟩
    have hFy : F y = F x := by
      rw [((hFG y hyU).mp hyS).1, hFx]
    refine ⟨φ.rightFun y, hy_ball, ?_⟩
    rw [ImplicitFunctionData.implicitFunction_apply, ← hFy]
    exact φ.toOpenPartialHomeomorph.left_inv hy_src
  have hd : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmeas : Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V) < ⊤ := by
    calc Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V)
        ≤ Measure.hausdorffMeasure ((n : ℝ) - 1)
            (φ.implicitFunction (F x) '' Metric.ball 0 r) := measure_mono hsub
      _ ≤ (K : ℝ≥0∞) ^ ((n : ℝ) - 1) *
            Measure.hausdorffMeasure ((n : ℝ) - 1)
              (Metric.ball (0 : LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) r) :=
          hlip_ball.hausdorffMeasure_image_le hd
      _ < ⊤ :=
          ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top)
            (hausdorffMeasure_ball_ker_lt_top hn hf'_range r)
  exact ⟨V, hV_open, hxV, hmeas⟩

end OMA.P_mo_294500_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1.H1 := by
  intro n hn S hS
  classical
  have hloc : ∀ x ∈ S, ∃ V : Set (OMA.S_mo_294500.Space n),
      IsOpen V ∧ x ∈ V ∧ MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V) < ⊤ :=
    fun x hx => OMA.P_mo_294500_R1_H4_R1_H1.exists_open_nhds_hausdorffMeasure_lt_top hn hS hx
  choose V hV_open hV_mem hV_fin using hloc
  have hcov : S ⊆ ⋃ x : S, V x.1 x.2 := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem x hx⟩
  obtain ⟨t, ht⟩ := hS.2.1.elim_finite_subcover (fun x : S => V x.1 x.2)
    (fun x => hV_open x.1 x.2) hcov
  have hsub : S ⊆ ⋃ x ∈ t, (S ∩ V x.1 x.2) := by
    intro y hy
    obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, hy, hyV⟩
  calc MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1) S
      ≤ MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1) (⋃ x ∈ t, (S ∩ V x.1 x.2)) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ x ∈ t, MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V x.1 x.2) :=
        MeasureTheory.measure_biUnion_finset_le t (fun x => S ∩ V x.1 x.2)
    _ < ⊤ := ENNReal.sum_lt_top.mpr (fun x _ => hV_fin x.1 x.2)
