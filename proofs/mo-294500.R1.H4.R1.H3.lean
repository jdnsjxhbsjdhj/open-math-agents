import OMAReductions.R_mo_294500_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H3

open OMA.S_mo_294500 MeasureTheory Complex Function
open scoped ContDiff ENNReal NNReal Topology FourierTransform

/-! Part 1: Finite Hausdorff measure of a compact curved hypersurface. -/

private lemma hausdorffMeasure_ball_ker_lt_top {n : ℕ} (hn : 2 ≤ n)
    {f' : Space n →L[ℝ] ℝ} (hf'_range : LinearMap.range (f' : Space n →ₗ[ℝ] ℝ) = ⊤)
    (r : ℝ) :
    Measure.hausdorffMeasure ((n : ℝ) - 1)
      (Metric.ball (0 : LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) r) < ⊤ := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (f' : Space n →ₗ[ℝ] ℝ)
  rw [hf'_range, finrank_top, Module.finrank_self] at hrank
  have hdim_space : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hdim_ker : Module.finrank ℝ (LinearMap.ker (f' : Space n →ₗ[ℝ] ℝ)) = n - 1 := by omega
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

private lemma hausdorffMeasure_curvedHypersurface_lt_top {n : ℕ} (hn : 2 ≤ n)
    {S : Set (Space n)} (hS : CurvedHypersurface S) :
    Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤ := by
  classical
  have hloc : ∀ x ∈ S, ∃ V : Set (Space n),
      IsOpen V ∧ x ∈ V ∧ Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V) < ⊤ := by
    intro x hx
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
      have hFy : F y = F x := by rw [((hFG y hyU).mp hyS).1, hFx]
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
  choose V hV_open hV_mem hV_fin using hloc
  have hcov : S ⊆ ⋃ x : S, V x.1 x.2 := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem x hx⟩
  obtain ⟨t, ht⟩ := hS.2.1.elim_finite_subcover (fun x : S => V x.1 x.2)
    (fun x => hV_open x.1 x.2) hcov
  have hsub : S ⊆ ⋃ x ∈ t, (S ∩ V x.1 x.2) := by
    intro y hy
    obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, hy, hyV⟩
  calc Measure.hausdorffMeasure ((n : ℝ) - 1) S
      ≤ Measure.hausdorffMeasure ((n : ℝ) - 1) (⋃ x ∈ t, (S ∩ V x.1 x.2)) := measure_mono hsub
    _ ≤ ∑ x ∈ t, Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V x.1 x.2) :=
        measure_biUnion_finset_le t (fun x => S ∩ V x.1 x.2)
    _ < ⊤ := ENNReal.sum_lt_top.mpr (fun x _ => hV_fin x.1 x.2)

/-! Part 2: Simultaneous `L^1` and `L^r` Schwartz approximation of finite-measure simple sums. -/

private lemma eLpNorm_indicator_const_le_ofReal {n : ℕ} {A : Set (Space n)} (hA : MeasurableSet A)
    (c : ℂ) {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r < ⊤) :
    eLpNorm (A.indicator (fun _ => c)) r volume ≤
      ENNReal.ofReal ‖c‖ * (volume A) ^ (1 / r.toReal) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  rw [eLpNorm_indicator_const hA hr0 hrtop.ne, ← ofReal_norm]

private lemma exists_schwartz_approx_indicator {n : ℕ} {E : Set (Space n)}
    (hE : MeasurableSet E) (hE_fin : volume E < ⊤) (c : ℂ)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (E.indicator (fun _ => c) - (g : Space n → ℂ)) 1 volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (E.indicator (fun _ => c) - (g : Space n → ℂ)) r volume ≤ ENNReal.ofReal ε := by
  by_cases hc : c = 0
  · subst hc
    refine ⟨0, ?_, ?_⟩
    · simp
    · simp
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop.ne
  let η : ℝ := min (ε / (4 * ‖c‖)) ((ε / (2 * ‖c‖)) ^ r.toReal / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_ne : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨K, hKE, hK_comp, hEK_lt⟩ := hE.exists_isCompact_sdiff_lt hE_fin.ne hη_ne
  have hK_fin : volume K ≠ ⊤ := ne_top_of_le_ne_top hE_fin.ne (measure_mono hKE)
  obtain ⟨V₀, hKV₀, hV₀_open, _hV₀_fin, hV₀K_lt⟩ :=
    hK_comp.isClosed.measurableSet.exists_isOpen_sdiff_lt hK_fin hη_ne
  obtain ⟨V₁, hV₁_open, hKV₁, hV₁_comp⟩ := exists_isOpen_superset_and_isCompact_closure hK_comp
  let V : Set (Space n) := V₀ ∩ V₁
  have hKV : K ⊆ V := Set.subset_inter hKV₀ hKV₁
  have hV_open : IsOpen V := hV₀_open.inter hV₁_open
  have hV_cl_comp : IsCompact (closure V) :=
    hV₁_comp.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_right)
  have hV_cl_fin : volume (closure V) < ⊤ := hV_cl_comp.measure_lt_top
  have hVK_lt : volume (V \ K) < ENNReal.ofReal η :=
    (measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)).trans_lt hV₀K_lt
  obtain ⟨χ, hχV, hχK, hχ01⟩ :=
    exists_continuous_zero_one_of_isClosed hV_open.isClosed_compl hK_comp.isClosed
      (disjoint_compl_left_iff.mpr hKV)
  have hχ_supp_sub : Function.support χ ⊆ V := by
    intro x hx
    by_contra hxV
    exact hx (hχV hxV)
  have hχ_comp : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hV_cl_comp (hχ_supp_sub.trans subset_closure)
  let M : ℝ := (volume (closure V)).toReal + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (ε / (2 * ‖c‖ * M)) (ε / (2 * ‖c‖ * M ^ (1 / r.toReal)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨χs, hχs_smooth, hχs_approx, hχs_supp⟩ :=
    χ.continuous.exists_contDiff_approx ⊤ (ε := fun _ => δ) continuous_const (fun _ => hδ_pos)
  let gf : Space n → ℂ := fun x => (χs x : ℂ) * c
  have hgf_supp_sub : Function.support gf ⊆ closure V := by
    intro x hx
    have hx' : χs x ≠ 0 := by
      intro h0
      exact hx (by simp [gf, h0])
    exact subset_closure (hχ_supp_sub (hχs_supp hx'))
  have hgf_comp : HasCompactSupport gf :=
    HasCompactSupport.of_support_subset_isCompact hV_cl_comp hgf_supp_sub
  have hgf_smooth : ContDiff ℝ ∞ gf :=
    ((Complex.ofRealCLM.contDiff.comp hχs_smooth).mul contDiff_const)
  let g : SchwartzMap (Space n) ℂ := hgf_comp.toSchwartzMap hgf_smooth
  let A : Set (Space n) := (E \ K) ∪ (V \ K)
  have hA_meas : MeasurableSet A :=
    (hE.diff hK_comp.isClosed.measurableSet).union
      (hV_open.measurableSet.diff hK_comp.isClosed.measurableSet)
  have hA_vol : volume A ≤ ENNReal.ofReal (2 * η) := by
    calc volume A ≤ volume (E \ K) + volume (V \ K) := measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hEK_lt.le hVK_lt.le
      _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le, two_mul]
  let χc : Space n → ℂ := fun x => (χ x : ℂ) * c
  have hdiff1 : ∀ x, ‖E.indicator (fun _ => c) x - χc x‖ ≤ ‖A.indicator (fun _ => c) x‖ := by
    intro x
    by_cases hxK : x ∈ K
    · have hxE : x ∈ E := hKE hxK
      simp [hxE, χc, hχK hxK]
    · by_cases hxE : x ∈ E
      · have hxA : x ∈ A := Or.inl ⟨hxE, hxK⟩
        simp only [Set.indicator_of_mem hxE, Set.indicator_of_mem hxA, χc]
        have h1 : c - (χ x : ℂ) * c = (((1 - χ x : ℝ) : ℂ)) * c := by push_cast; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ01 x).2])]
        exact mul_le_of_le_one_left (norm_nonneg c) (by linarith [(hχ01 x).1])
      · by_cases hxV : x ∈ V
        · have hxA : x ∈ A := Or.inr ⟨hxV, hxK⟩
          simp only [Set.indicator_of_notMem hxE, Set.indicator_of_mem hxA, zero_sub, norm_neg, χc]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
          exact mul_le_of_le_one_left (norm_nonneg c) (hχ01 x).2
        · simp [Set.indicator_of_notMem hxE, χc, hχV hxV]
  have hdiff2 : ∀ x, ‖χc x - gf x‖ ≤ ‖(closure V).indicator (fun _ => (δ : ℂ) * c) x‖ := by
    intro x
    by_cases hxV : x ∈ closure V
    · simp only [Set.indicator_of_mem hxV, χc, gf]
      have h1 : (χ x : ℂ) * c - (χs x : ℂ) * c = (((χ x - χs x : ℝ) : ℂ)) * c := by push_cast; ring
      rw [h1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ_pos.le]
      have hdist : |χ x - χs x| ≤ δ := by
        simpa [Real.dist_eq, abs_sub_comm] using (hχs_approx x).le
      exact mul_le_mul_of_nonneg_right hdist (norm_nonneg c)
    · have hnotV : x ∉ V := fun h => hxV (subset_closure h)
      have hχ0 : χ x = 0 := hχV hnotV
      have hχs0 : χs x = 0 := by
        by_contra hne
        exact hnotV (hχ_supp_sub (hχs_supp hne))
      simp [χc, gf, hχ0, hχs0]
  have hbound_part : ∀ (s : ℝ≥0∞), 1 ≤ s → s < ⊤ →
      (ENNReal.ofReal ‖c‖ * (ENNReal.ofReal (2 * η)) ^ (1 / s.toReal) ≤ ENNReal.ofReal (ε / 2)) →
      (ENNReal.ofReal (δ * ‖c‖) * (volume (closure V)) ^ (1 / s.toReal) ≤ ENNReal.ofReal (ε / 2)) →
      eLpNorm (E.indicator (fun _ => c) - (g : Space n → ℂ)) s volume ≤ ENNReal.ofReal ε := by
    intro s hs1 hstop hB1 hB2
    have hsplit : E.indicator (fun _ => c) - (g : Space n → ℂ) =
        (E.indicator (fun _ => c) - χc) + (χc - gf) := by
      ext x
      simp [g, gf, χc]
    have hm1 : AEStronglyMeasurable (E.indicator (fun _ => c) - χc) volume :=
      ((aestronglyMeasurable_const.indicator hE).sub
        ((Complex.continuous_ofReal.comp χ.continuous).mul continuous_const).aestronglyMeasurable)
    have hm2 : AEStronglyMeasurable (χc - gf) volume :=
      (((Complex.continuous_ofReal.comp χ.continuous).mul continuous_const).sub
        hgf_smooth.continuous).aestronglyMeasurable
    have hs_pos : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hs1).ne' hstop.ne
    have h1 : eLpNorm (E.indicator (fun _ => c) - χc) s volume ≤ ENNReal.ofReal (ε / 2) := by
      calc eLpNorm (E.indicator (fun _ => c) - χc) s volume
          ≤ eLpNorm (A.indicator (fun _ => c)) s volume := eLpNorm_mono hdiff1
        _ ≤ ENNReal.ofReal ‖c‖ * (volume A) ^ (1 / s.toReal) :=
            eLpNorm_indicator_const_le_ofReal hA_meas c hs1 hstop
        _ ≤ ENNReal.ofReal ‖c‖ * (ENNReal.ofReal (2 * η)) ^ (1 / s.toReal) := by
            gcongr
        _ ≤ ENNReal.ofReal (ε / 2) := hB1
    have h2 : eLpNorm (χc - gf) s volume ≤ ENNReal.ofReal (ε / 2) := by
      have hnorm_δc : ‖(δ : ℂ) * c‖ = δ * ‖c‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ_pos.le]
      calc eLpNorm (χc - gf) s volume
          ≤ eLpNorm ((closure V).indicator (fun _ => (δ : ℂ) * c)) s volume := eLpNorm_mono hdiff2
        _ ≤ ENNReal.ofReal ‖(δ : ℂ) * c‖ * (volume (closure V)) ^ (1 / s.toReal) :=
            eLpNorm_indicator_const_le_ofReal isClosed_closure.measurableSet _ hs1 hstop
        _ = ENNReal.ofReal (δ * ‖c‖) * (volume (closure V)) ^ (1 / s.toReal) := by rw [hnorm_δc]
        _ ≤ ENNReal.ofReal (ε / 2) := hB2
    calc eLpNorm (E.indicator (fun _ => c) - (g : Space n → ℂ)) s volume
        = eLpNorm ((E.indicator (fun _ => c) - χc) + (χc - gf)) s volume := by rw [hsplit]
      _ ≤ eLpNorm (E.indicator (fun _ => c) - χc) s volume + eLpNorm (χc - gf) s volume :=
          eLpNorm_add_le hm1 hm2 hs1
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hvol_le_M : volume (closure V) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hV_cl_fin.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  refine ⟨g, ?_, ?_⟩
  · apply hbound_part 1 le_rfl ENNReal.one_lt_top
    · simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
      rw [← ENNReal.ofReal_mul hc_pos.le]
      apply ENNReal.ofReal_le_ofReal
      have hη1 : η ≤ ε / (4 * ‖c‖) := min_le_left _ _
      have hmul : ‖c‖ * (2 * η) ≤ ‖c‖ * (2 * (ε / (4 * ‖c‖))) := by gcongr
      have hsimp : ‖c‖ * (2 * (ε / (4 * ‖c‖))) = ε / 2 := by field_simp [hc_pos.ne']; ring
      linarith
    · simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
      calc ENNReal.ofReal (δ * ‖c‖) * volume (closure V)
          ≤ ENNReal.ofReal (δ * ‖c‖) * ENNReal.ofReal M := by gcongr
        _ = ENNReal.ofReal (δ * ‖c‖ * M) := by rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (ε / 2) := by
            apply ENNReal.ofReal_le_ofReal
            have hδ1 : δ ≤ ε / (2 * ‖c‖ * M) := min_le_left _ _
            have hmul : δ * ‖c‖ * M ≤ (ε / (2 * ‖c‖ * M)) * ‖c‖ * M := by gcongr
            have hsimp : (ε / (2 * ‖c‖ * M)) * ‖c‖ * M = ε / 2 := by
              field_simp [hc_pos.ne', hM_pos.ne']
            linarith
  · apply hbound_part r hr1 hrtop
    · rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * η),
          ← ENNReal.ofReal_mul hc_pos.le]
      apply ENNReal.ofReal_le_ofReal
      have hη2 : 2 * η ≤ (ε / (2 * ‖c‖)) ^ r.toReal := by
        have := min_le_right (ε / (4 * ‖c‖)) ((ε / (2 * ‖c‖)) ^ r.toReal / 2)
        linarith
      have hrpow : (2 * η) ^ (1 / r.toReal) ≤ ((ε / (2 * ‖c‖)) ^ r.toReal) ^ (1 / r.toReal) :=
        Real.rpow_le_rpow (by positivity) hη2 (by positivity)
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hrpow
      have hmul : ‖c‖ * (2 * η) ^ (1 / r.toReal) ≤ ‖c‖ * (ε / (2 * ‖c‖)) := by gcongr
      have hsimp : ‖c‖ * (ε / (2 * ‖c‖)) = ε / 2 := by field_simp [hc_pos.ne']
      linarith
    · calc ENNReal.ofReal (δ * ‖c‖) * (volume (closure V)) ^ (1 / r.toReal)
          ≤ ENNReal.ofReal (δ * ‖c‖) * (ENNReal.ofReal M) ^ (1 / r.toReal) := by gcongr
        _ = ENNReal.ofReal (δ * ‖c‖ * M ^ (1 / r.toReal)) := by
            rw [ENNReal.ofReal_rpow_of_pos hM_pos, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (ε / 2) := by
            apply ENNReal.ofReal_le_ofReal
            have hδ2 : δ ≤ ε / (2 * ‖c‖ * M ^ (1 / r.toReal)) := min_le_right _ _
            have hMp : 0 < M ^ (1 / r.toReal) := Real.rpow_pos_of_pos hM_pos _
            have hmul : δ * ‖c‖ * M ^ (1 / r.toReal) ≤
                (ε / (2 * ‖c‖ * M ^ (1 / r.toReal))) * ‖c‖ * M ^ (1 / r.toReal) := by gcongr
            have hsimp : (ε / (2 * ‖c‖ * M ^ (1 / r.toReal))) * ‖c‖ * M ^ (1 / r.toReal) = ε / 2 := by
              field_simp [hc_pos.ne', hMp.ne']
            linarith

private lemma restrictionEstimate_on_finite_sum {n : ℕ} {S : Set (Space n)}
    {r s : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r < ⊤) (hs1 : 1 ≤ s)
    (hfin : Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤)
    {C : ℝ} (hCpos : 0 < C)
    (hC : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (𝓕 (g : Space n → ℂ)) s ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
        ENNReal.ofReal C * eLpNorm (g : Space n → ℂ) r volume)
    {ι : Type*} [Fintype ι] {E : ι → Set (Space n)}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_fin : ∀ i, volume (E i) < ⊤)
    (a : ι → ℂ) :
    eLpNorm (𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x)) s
        ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
      ENNReal.ofReal C * eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x) r volume := by
  classical
  let f : Space n → ℂ := fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x
  change eLpNorm (𝓕 f) s ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
    ENNReal.ofReal C * eLpNorm f r volume
  let μ : Measure (Space n) := (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S
  have hμ_univ : μ Set.univ < ⊤ := by simpa [μ] using hfin
  have hf_int : Integrable f volume := by
    refine integrable_finset_sum Finset.univ fun i _ => ?_
    exact (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i)
  have hf_meas : AEStronglyMeasurable f volume := hf_int.aestronglyMeasurable
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hf_int
  have hμ_factor_lt : (if s = ⊤ then (1 : ℝ≥0∞) else (μ Set.univ) ^ (1 / s.toReal)) < ⊤ := by
    split_ifs with hst
    · exact ENNReal.one_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_univ.ne
  let Kμ : ℝ := (if s = ⊤ then (1 : ℝ≥0∞) else (μ Set.univ) ^ (1 / s.toReal)).toReal + 1
  have hKμ_pos : 0 < Kμ := by positivity
  suffices hε : ∀ ε : ℝ, 0 < ε →
      eLpNorm (𝓕 f) s μ ≤ ENNReal.ofReal C * eLpNorm f r volume + ENNReal.ofReal ε by
    by_contra hlt
    push Not at hlt
    have hRHS_ne_top : ENNReal.ofReal C * eLpNorm f r volume ≠ ⊤ := by
      have hf_mem : MemLp f r volume := by
        refine memLp_finset_sum Finset.univ fun i _ => ?_
        exact memLp_indicator_const r (hE_meas i) (a i) (Or.inr (hE_fin i).ne)
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_mem.eLpNorm_ne_top
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧
        ENNReal.ofReal C * eLpNorm f r volume + ENNReal.ofReal δ < eLpNorm (𝓕 f) s μ := by
      rcases eq_or_ne (eLpNorm (𝓕 f) s μ) ⊤ with htop | hne
      · refine ⟨1, zero_lt_one, ?_⟩
        rw [htop]
        exact ENNReal.add_lt_top.mpr ⟨hRHS_ne_top.lt_top, ENNReal.ofReal_lt_top⟩
      · have hdiff : (ENNReal.ofReal C * eLpNorm f r volume).toReal < (eLpNorm (𝓕 f) s μ).toReal :=
          ENNReal.toReal_strict_mono hne hlt
        let δ := ((eLpNorm (𝓕 f) s μ).toReal - (ENNReal.ofReal C * eLpNorm f r volume).toReal) / 2
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        refine ⟨δ, hδ_pos, ?_⟩
        rw [← ENNReal.ofReal_toReal hRHS_ne_top, ← ENNReal.ofReal_toReal hne,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := ENNReal.ofReal C * eLpNorm f r volume)])).mpr (by dsimp [δ]; linarith)
    exact (not_le_of_gt hδ_lt) (hε δ hδ_pos)
  intro ε hε
  let η : ℝ := ε / ((C + Kμ) * ((Fintype.card ι : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have hex : ∀ i : ι, ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm ((E i).indicator (fun _ => a i) - (g : Space n → ℂ)) 1 volume ≤ ENNReal.ofReal η ∧
      eLpNorm ((E i).indicator (fun _ => a i) - (g : Space n → ℂ)) r volume ≤ ENNReal.ofReal η :=
    fun i => exists_schwartz_approx_indicator (hE_meas i) (hE_fin i) (a i) hr1 hrtop hη_pos
  choose g hg1 hgr using hex
  let G : SchwartzMap (Space n) ℂ := ∑ i : ι, g i
  have hG_coe : (G : Space n → ℂ) = fun x => ∑ i : ι, (g i : Space n → ℂ) x := by
    ext x
    simp [G]
  have hdiff_eq : f - (G : Space n → ℂ) =
      fun x => ∑ i : ι, ((E i).indicator (fun _ => a i) - (g i : Space n → ℂ)) x := by
    ext x
    simp [f, hG_coe, Finset.sum_sub_distrib]
  have hsum_bound : ∀ (t : ℝ≥0∞), 1 ≤ t →
      (∀ i, eLpNorm ((E i).indicator (fun _ => a i) - (g i : Space n → ℂ)) t volume ≤ ENNReal.ofReal η) →
      eLpNorm (f - (G : Space n → ℂ)) t volume ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * η) := by
    intro t ht1 ht_i
    rw [hdiff_eq]
    have hmeas_i : ∀ i ∈ (Finset.univ : Finset ι),
        AEStronglyMeasurable ((E i).indicator (fun _ => a i) - (g i : Space n → ℂ)) volume :=
      fun i _ => (aestronglyMeasurable_const.indicator (hE_meas i)).sub (g i).continuous.aestronglyMeasurable
    have htri := eLpNorm_sum_le hmeas_i ht1
    calc eLpNorm (fun x => ∑ i : ι, ((E i).indicator (fun _ => a i) - (g i : Space n → ℂ)) x) t volume
        = eLpNorm (∑ i ∈ (Finset.univ : Finset ι), ((E i).indicator (fun _ => a i) - (g i : Space n → ℂ))) t volume := by
          congr 1; ext x; simp
      _ ≤ ∑ i ∈ (Finset.univ : Finset ι),
            eLpNorm ((E i).indicator (fun _ => a i) - (g i : Space n → ℂ)) t volume := htri
      _ ≤ ∑ _i ∈ (Finset.univ : Finset ι), ENNReal.ofReal η :=
          Finset.sum_le_sum fun i _ => ht_i i
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * η) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hFG1 : eLpNorm (f - (G : Space n → ℂ)) 1 volume ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * η) :=
    hsum_bound 1 le_rfl hg1
  have hFGr : eLpNorm (f - (G : Space n → ℂ)) r volume ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * η) :=
    hsum_bound r hr1 hgr
  have hF_unif : ∀ ξ : Space n, ‖𝓕 f ξ - 𝓕 (G : Space n → ℂ) ξ‖ ≤ (Fintype.card ι : ℝ) * η := by
    intro ξ
    have hsub_F : 𝓕 f ξ - 𝓕 (G : Space n → ℂ) ξ = 𝓕 (f - (G : Space n → ℂ)) ξ := by
      have hf_conv : Integrable (fun v : Space n => Real.fourierChar (-inner ℝ v ξ) • f v) volume :=
        (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (Space n)) Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) ξ).2 hf_int
      have hG_conv : Integrable (fun v : Space n => Real.fourierChar (-inner ℝ v ξ) • (G : Space n → ℂ) v) volume :=
        (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (Space n)) Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) ξ).2 G.integrable
      rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub hf_conv hG_conv]
      congr 1; ext x; simp [smul_sub]
    rw [hsub_F]
    have hle := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ (Space n)) (f - (G : Space n → ℂ)) ξ
    have hint : Integrable (f - (G : Space n → ℂ)) volume := hf_int.sub G.integrable
    have hnorm_eq : ENNReal.ofReal (∫ x, ‖(f - (G : Space n → ℂ)) x‖) =
        eLpNorm (f - (G : Space n → ℂ)) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm hint]
    have hle_int : ∫ x, ‖(f - (G : Space n → ℂ)) x‖ ≤ (Fintype.card ι : ℝ) * η := by
      have := hnorm_eq.symm ▸ hFG1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
    exact hle.trans hle_int
  have hFdiff_s : eLpNorm (𝓕 f - 𝓕 (G : Space n → ℂ)) s μ ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * η * Kμ) := by
    have htop_bound : eLpNorm (𝓕 f - 𝓕 (G : Space n → ℂ)) ⊤ μ ≤
        ENNReal.ofReal ((Fintype.card ι : ℝ) * η) := by
      rw [eLpNorm_exponent_top]
      refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun ξ => ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hF_unif ξ)
    rcases eq_or_ne s ⊤ with rfl | hs_ne_top
    · calc eLpNorm (𝓕 f - 𝓕 (G : Space n → ℂ)) ⊤ μ
          ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * η) := htop_bound
        _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * η * Kμ) := by
            apply ENNReal.ofReal_le_ofReal
            have hK1 : 1 ≤ Kμ := by dsimp [Kμ]; linarith [ENNReal.toReal_nonneg (a := (1 : ℝ≥0∞))]
            exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hη_pos.le) hK1
    · have hcont_G : Continuous (𝓕 (G : Space n → ℂ)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) G.integrable
      have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := s) (q := ⊤)
        le_top (hFf_cont.sub hcont_G).aestronglyMeasurable
      simp only [ENNReal.toReal_top, div_zero, sub_zero] at hmono
      have hpow_le : (μ Set.univ) ^ (1 / s.toReal) ≤ ENNReal.ofReal Kμ := by
        have hlt : (μ Set.univ) ^ (1 / s.toReal) < ⊤ :=
          ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_univ.ne
        rw [← ENNReal.ofReal_toReal hlt.ne]
        apply ENNReal.ofReal_le_ofReal
        dsimp [Kμ]
        simp [hs_ne_top]
      calc eLpNorm (𝓕 f - 𝓕 (G : Space n → ℂ)) s μ
          ≤ eLpNorm (𝓕 f - 𝓕 (G : Space n → ℂ)) ⊤ μ * (μ Set.univ) ^ (1 / s.toReal) := hmono
        _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * η) * ENNReal.ofReal Kμ :=
            mul_le_mul' htop_bound hpow_le
        _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * η * Kμ) :=
            (ENNReal.ofReal_mul (by positivity)).symm
  have hG_r_le : eLpNorm (G : Space n → ℂ) r volume ≤
      eLpNorm f r volume + ENNReal.ofReal ((Fintype.card ι : ℝ) * η) := by
    have hsplitG : (G : Space n → ℂ) = f + ((G : Space n → ℂ) - f) := by ext x; simp
    calc eLpNorm (G : Space n → ℂ) r volume
        = eLpNorm (f + ((G : Space n → ℂ) - f)) r volume := by rw [← hsplitG]
      _ ≤ eLpNorm f r volume + eLpNorm ((G : Space n → ℂ) - f) r volume :=
          eLpNorm_add_le hf_meas (G.continuous.aestronglyMeasurable.sub hf_meas) hr1
      _ = eLpNorm f r volume + eLpNorm (f - (G : Space n → ℂ)) r volume := by rw [eLpNorm_sub_comm]
      _ ≤ eLpNorm f r volume + ENNReal.ofReal ((Fintype.card ι : ℝ) * η) := by gcongr
  have hcont_G : Continuous (𝓕 (G : Space n → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) G.integrable
  have hsplitF : 𝓕 f = 𝓕 (G : Space n → ℂ) + (𝓕 f - 𝓕 (G : Space n → ℂ)) := by ext ξ; simp
  have herr_le : ENNReal.ofReal C * ENNReal.ofReal ((Fintype.card ι : ℝ) * η) +
      ENNReal.ofReal ((Fintype.card ι : ℝ) * η * Kμ) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_mul hCpos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hcard_lt : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by linarith
    have hcalc : C * ((Fintype.card ι : ℝ) * η) + (Fintype.card ι : ℝ) * η * Kμ =
        (C + Kμ) * (Fintype.card ι : ℝ) * η := by ring
    rw [hcalc]
    have hle1 : (C + Kμ) * (Fintype.card ι : ℝ) * η ≤ (C + Kμ) * ((Fintype.card ι : ℝ) + 1) * η := by
      gcongr
    have hsimp : (C + Kμ) * ((Fintype.card ι : ℝ) + 1) * η = ε := by
      dsimp [η]
      field_simp [(by positivity : C + Kμ ≠ 0), (by positivity : (Fintype.card ι : ℝ) + 1 ≠ 0)]
    linarith
  calc eLpNorm (𝓕 f) s μ
      = eLpNorm (𝓕 (G : Space n → ℂ) + (𝓕 f - 𝓕 (G : Space n → ℂ))) s μ := by rw [← hsplitF]
    _ ≤ eLpNorm (𝓕 (G : Space n → ℂ)) s μ + eLpNorm (𝓕 f - 𝓕 (G : Space n → ℂ)) s μ :=
        eLpNorm_add_le hcont_G.aestronglyMeasurable (hFf_cont.sub hcont_G).aestronglyMeasurable hs1
    _ ≤ ENNReal.ofReal C * eLpNorm (G : Space n → ℂ) r volume +
          ENNReal.ofReal ((Fintype.card ι : ℝ) * η * Kμ) := add_le_add (hC G) hFdiff_s
    _ ≤ ENNReal.ofReal C * (eLpNorm f r volume + ENNReal.ofReal ((Fintype.card ι : ℝ) * η)) +
          ENNReal.ofReal ((Fintype.card ι : ℝ) * η * Kμ) := by gcongr
    _ = ENNReal.ofReal C * eLpNorm f r volume +
          (ENNReal.ofReal C * ENNReal.ofReal ((Fintype.card ι : ℝ) * η) +
            ENNReal.ofReal ((Fintype.card ι : ℝ) * η * Kμ)) := by rw [mul_add, add_assoc]
    _ ≤ ENNReal.ofReal C * eLpNorm f r volume + ENNReal.ofReal ε := by gcongr

/-! Part 3: Disjoint simple sums, Hölder inequality, and Hadamard three-lines interpolation. -/

private lemma eLpNorm_disjoint_sum {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ι : Type*} [Fintype ι] {E : ι → Set α}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Disjoint on E))
    (a : ι → ℂ) {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hrtop : r < ⊤) :
    eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x) r ν =
      (∑ i : ι, ‖a i‖ₑ ^ r.toReal * ν (E i)) ^ (1 / r.toReal) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop.ne
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrtop.ne]
  congr 1
  have hpt : ∀ x : α,
      ‖∑ i : ι, (E i).indicator (fun _ => a i) x‖ₑ ^ r.toReal =
        ∑ i : ι, (E i).indicator (fun _ => ‖a i‖ₑ ^ r.toReal) x := by
    intro x
    by_cases hex : ∃ i, x ∈ E i
    · obtain ⟨i₀, hi₀⟩ := hex
      have hother : ∀ i, i ≠ i₀ → x ∉ E i := fun i hne hi =>
        Set.disjoint_left.mp (hE_disj hne) hi hi₀
      rw [Finset.sum_eq_single i₀
          (fun i _ hne => Set.indicator_of_notMem (hother i hne) _)
          (fun h => absurd (Finset.mem_univ i₀) h)]
      rw [Finset.sum_eq_single i₀
          (fun i _ hne => Set.indicator_of_notMem (hother i hne) _)
          (fun h => absurd (Finset.mem_univ i₀) h)]
      simp [hi₀]
    · push Not at hex
      simp [hex, ENNReal.zero_rpow_of_pos hr_pos]
  simp_rw [hpt]
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hE_meas i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const (hE_meas i)]

private lemma enorm_integral_mul_le_eLpNorm {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h g : α → ℂ} (hh : AEStronglyMeasurable h ν) (hg : AEStronglyMeasurable g ν)
    {q q' : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hconj : (q = 1 ∧ q' = ⊤) ∨ (q = ⊤ ∧ q' = 1) ∨
      (1 < q ∧ q < ⊤ ∧ 1 < q' ∧ q' < ⊤ ∧ q.toReal.HolderConjugate q'.toReal)) :
    ‖∫ x, h x * g x ∂ν‖ₑ ≤ eLpNorm h q ν * eLpNorm g q' ν := by
  calc ‖∫ x, h x * g x ∂ν‖ₑ
      ≤ ∫⁻ x, ‖h x * g x‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ∂ν := by simp_rw [enorm_mul]
    _ ≤ eLpNorm h q ν * eLpNorm g q' ν := by
        rcases hconj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq_gt1, hq_lt, hq'_gt1, hq'_lt, hhc⟩
        · rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_exponent_top]
          calc ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ∂ν
              ≤ ∫⁻ x, ‖h x‖ₑ * eLpNormEssSup g ν ∂ν := by
                refine lintegral_mono_ae ?_
                filter_upwards [enorm_ae_le_eLpNormEssSup g ν] with x hx
                gcongr
            _ = (∫⁻ x, ‖h x‖ₑ ∂ν) * eLpNormEssSup g ν := lintegral_mul_const'' _ hh.enorm
        · rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_exponent_top]
          calc ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ∂ν
              ≤ ∫⁻ x, eLpNormEssSup h ν * ‖g x‖ₑ ∂ν := by
                refine lintegral_mono_ae ?_
                filter_upwards [enorm_ae_le_eLpNormEssSup h ν] with x hx
                gcongr
            _ = eLpNormEssSup h ν * ∫⁻ x, ‖g x‖ₑ ∂ν := lintegral_const_mul'' _ hg.enorm
        · have hq0 : q ≠ 0 := (zero_lt_one.trans hq_gt1).ne'
          have hq'0 : q' ≠ 0 := (zero_lt_one.trans hq'_gt1).ne'
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_lt.ne,
              eLpNorm_eq_lintegral_rpow_enorm_toReal hq'0 hq'_lt.ne]
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν hhc hh.enorm hg.enorm

private lemma real_rpow_le_one_add {r t B : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htB : t ≤ B) :
    r ^ t ≤ 1 + r ^ B := by
  by_cases hr1 : r ≤ 1
  · have h1 : r ^ t ≤ 1 := Real.rpow_le_one hr.le hr1 ht0
    linarith [Real.rpow_nonneg hr.le B]
  · push Not at hr1
    have h2 : r ^ t ≤ r ^ B := Real.rpow_le_rpow_of_exponent_le hr1.le htB
    linarith

private lemma eLpNorm_le_of_simpleFunc_duality {n : ℕ} {μ : Measure (Space n)} [IsFiniteMeasure μ]
    {h : Space n → ℂ} (hh_cont : Continuous h) {B : ℝ} (hB_nonneg : 0 ≤ B) (hh_bdd : ∀ ξ, ‖h ξ‖ ≤ B)
    {q q' : ℝ≥0∞} (hq_gt1 : 1 < q) (hq_lt : q < ⊤) (hq'_gt1 : 1 < q') (hq'_lt : q' < ⊤)
    (hconj : q.toReal.HolderConjugate q'.toReal)
    {M : ℝ} (hM_pos : 0 < M)
    (hbilin : ∀ {κ : Type} [Fintype κ] {F : κ → Set (Space n)},
      (∀ j, MeasurableSet (F j)) → Pairwise (Disjoint on F) →
      ∀ (b : κ → ℂ), (∀ j, b j ≠ 0) →
        eLpNorm (fun ξ => ∑ j : κ, (F j).indicator (fun _ => b j) ξ) q' μ = 1 →
        ‖∫ ξ, h ξ * (∑ j : κ, (F j).indicator (fun _ => b j) ξ) ∂μ‖ ≤ M) :
    eLpNorm h q μ ≤ ENNReal.ofReal M := by
  classical
  have hq'_1 : 1 ≤ q' := hq'_gt1.le
  have hbilin_sf : ∀ g : SimpleFunc (Space n) ℂ,
      ‖∫ ξ, h ξ * g ξ ∂μ‖ ≤ M * (eLpNorm g q' μ).toReal := by
    intro g
    let s : Finset ℂ := g.range.erase 0
    let F : {c // c ∈ s} → Set (Space n) := fun c => g ⁻¹' {c.1}
    have hF_meas : ∀ c, MeasurableSet (F c) := fun c => g.measurableSet_preimage {c.1}
    have hF_disj : Pairwise (Disjoint on F) := by
      intro c₁ c₂ hne
      change Disjoint (F c₁) (F c₂)
      rw [Set.disjoint_left]
      intro ξ h1 h2
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hg_eq : (g : Space n → ℂ) = fun ξ => ∑ c : {c // c ∈ s}, (F c).indicator (fun _ => c.1) ξ := by
      ext ξ
      by_cases h0 : g ξ = 0
      · rw [h0]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        apply Set.indicator_of_notMem
        intro hmem
        have hc_ne : c.1 ≠ 0 := (Finset.mem_erase.mp c.2).1
        exact hc_ne (hmem.symm.trans h0)
      · have hmem : g ξ ∈ s := Finset.mem_erase.mpr ⟨h0, g.mem_range_self ξ⟩
        rw [Finset.sum_eq_single ⟨g ξ, hmem⟩]
        · simp [F]
        · intro c _ hne
          apply Set.indicator_of_notMem
          intro hmem'
          exact hne (Subtype.ext hmem'.symm)
        · intro h'; exact absurd (Finset.mem_univ _) h'
    by_cases hgn0 : eLpNorm g q' μ = 0
    · have hgae : (g : Space n → ℂ) =ᵐ[μ] 0 :=
        (eLpNorm_eq_zero_iff g.aestronglyMeasurable (zero_lt_one.trans hq'_gt1).ne').mp hgn0
      have h0ae : (fun ξ => h ξ * g ξ) =ᵐ[μ] (fun _ => (0 : ℂ)) :=
        hgae.mono fun ξ hξ => by simp [hξ]
      have hint0 : ∫ ξ, h ξ * g ξ ∂μ = 0 := by rw [integral_congr_ae h0ae, integral_zero]
      simp [hint0, hgn0]
    · have hgn_lt : eLpNorm g q' μ < ⊤ := by
        rw [hg_eq, eLpNorm_disjoint_sum (ν := μ) hF_meas hF_disj (fun c => c.1) hq'_1 hq'_lt]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (ENNReal.sum_lt_top.mpr fun c _ =>
            ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top)
              (measure_lt_top μ _)).ne
      let N : ℝ := (eLpNorm g q' μ).toReal
      have hN_pos : 0 < N := ENNReal.toReal_pos hgn0 hgn_lt.ne
      let b : {c // c ∈ s} → ℂ := fun c => c.1 / (N : ℂ)
      have hb_ne : ∀ c, b c ≠ 0 := fun c =>
        div_ne_zero (Finset.mem_erase.mp c.2).1 (Complex.ofReal_ne_zero.mpr hN_pos.ne')
      have hscaled_eq : (fun ξ => ∑ c : {c // c ∈ s}, (F c).indicator (fun _ => b c) ξ) =
          ((N⁻¹ : ℝ) : ℂ) • (g : Space n → ℂ) := by
        ext ξ
        simp only [Pi.smul_apply]
        rw [hg_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hξ : ξ ∈ F c
        · simp [hξ, b, div_eq_inv_mul]
        · simp [hξ]
      have hscaled_norm : eLpNorm (fun ξ => ∑ c : {c // c ∈ s}, (F c).indicator (fun _ => b c) ξ) q' μ = 1 := by
        rw [hscaled_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hN_pos), ← ENNReal.ofReal_toReal hgn_lt.ne,
            ← ENNReal.ofReal_mul (inv_pos.mpr hN_pos).le, inv_mul_cancel₀ hN_pos.ne', ENNReal.ofReal_one]
      have hres := hbilin hF_meas hF_disj b hb_ne hscaled_norm
      have hres' : ‖∫ ξ, h ξ * (((N⁻¹ : ℝ) : ℂ) • g ξ) ∂μ‖ ≤ M := by
        have hfn : (fun ξ => h ξ * ∑ c : {c // c ∈ s}, (F c).indicator (fun _ => b c) ξ) =
            fun ξ => h ξ * (((N⁻¹ : ℝ) : ℂ) • g ξ) := by
          ext ξ
          have hpt := congrFun hscaled_eq ξ
          simpa [Pi.smul_apply] using congrArg (h ξ * ·) hpt
        rwa [hfn] at hres
      have hpull : ∫ ξ, h ξ * (((N⁻¹ : ℝ) : ℂ) • g ξ) ∂μ = ((N⁻¹ : ℝ) : ℂ) * ∫ ξ, h ξ * g ξ ∂μ := by
        rw [← integral_const_mul]
        congr 1; ext ξ; simp [smul_eq_mul]; ring
      rw [hpull, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)] at hres'
      exact (inv_mul_le_iff₀ hN_pos).mp hres' |>.trans_eq (mul_comm _ _)
  have hq_r_gt1 : 1 < q.toReal := hconj.lt
  have hq_r_pos : 0 < q.toReal := hconj.pos
  have hq'_r_pos : 0 < q'.toReal := hconj.symm.pos
  let g_opt : Space n → ℂ := fun ξ =>
    if h ξ = 0 then 0 else ((‖h ξ‖ ^ (q.toReal - 1) : ℝ) : ℂ) * ((h ξ)⁻¹ * (‖h ξ‖ : ℂ))
  have hg_opt_meas : Measurable g_opt := by
    refine Measurable.ite (measurableSet_eq_fun hh_cont.measurable measurable_const)
      measurable_const ?_
    exact (Complex.continuous_ofReal.measurable.comp
      (hh_cont.measurable.norm.pow_const _)).mul
      (hh_cont.measurable.inv.mul (Complex.continuous_ofReal.measurable.comp hh_cont.measurable.norm))
  have hg_opt_norm : ∀ ξ, ‖g_opt ξ‖ = ‖h ξ‖ ^ (q.toReal - 1) := by
    intro ξ
    dsimp [g_opt]
    split_ifs with h0
    · simp [h0, Real.zero_rpow (by linarith : q.toReal - 1 ≠ 0)]
    · have hp : 0 < ‖h ξ‖ := norm_pos_iff.mpr h0
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
          abs_of_pos hp, inv_mul_cancel₀ hp.ne', mul_one]
  have hg_opt_bdd : ∀ ξ, ‖g_opt ξ‖ ≤ B ^ (q.toReal - 1) := fun ξ => by
    rw [hg_opt_norm]; exact Real.rpow_le_rpow (norm_nonneg _) (hh_bdd ξ) (by linarith)
  have hprod_opt : ∀ ξ, h ξ * g_opt ξ = ((‖h ξ‖ ^ q.toReal : ℝ) : ℂ) := by
    intro ξ
    dsimp [g_opt]
    split_ifs with h0
    · simp [h0, Real.zero_rpow hq_r_pos.ne']
    · have hp : 0 < ‖h ξ‖ := norm_pos_iff.mpr h0
      calc h ξ * (((‖h ξ‖ ^ (q.toReal - 1) : ℝ) : ℂ) * ((h ξ)⁻¹ * (‖h ξ‖ : ℂ)))
          = ((‖h ξ‖ ^ (q.toReal - 1) * ‖h ξ‖ : ℝ) : ℂ) * (h ξ * (h ξ)⁻¹) := by push_cast; ring
        _ = ((‖h ξ‖ ^ q.toReal : ℝ) : ℂ) := by
            rw [mul_inv_cancel₀ h0, mul_one, ← Real.rpow_add_one hp.ne', sub_add_cancel]
  have hexp_mul : (q.toReal - 1) * q'.toReal = q.toReal := by
    have hinv := hconj.inv_add_inv_eq_one
    have h1 : (q'.toReal)⁻¹ = 1 - (q.toReal)⁻¹ := by linarith
    have hq'_eq : q'.toReal = (1 - (q.toReal)⁻¹)⁻¹ := by rw [← h1, inv_inv]
    rw [hq'_eq]
    field_simp [hq_r_pos.ne', (by linarith : q.toReal - 1 ≠ 0)]
  have hg_opt_pow : ∀ ξ, ‖g_opt ξ‖ ^ q'.toReal = ‖h ξ‖ ^ q.toReal := by
    intro ξ
    rw [hg_opt_norm, ← Real.rpow_mul (norm_nonneg _), hexp_mul]
  let gk : ℕ → SimpleFunc (Space n) ℂ :=
    SimpleFunc.approxOn g_opt hg_opt_meas Set.univ 0 (Set.mem_univ 0)
  have hgk_bound : ∀ k ξ, ‖gk k ξ‖ ≤ 2 * B ^ (q.toReal - 1) := by
    intro k ξ
    have h1 := SimpleFunc.norm_approxOn_zero_le hg_opt_meas (Set.mem_univ (0 : ℂ)) ξ k
    linarith [hg_opt_bdd ξ]
  have hgk_tendsto : ∀ ξ, Filter.Tendsto (fun k => gk k ξ) Filter.atTop (𝓝 (g_opt ξ)) :=
    fun ξ => SimpleFunc.tendsto_approxOn hg_opt_meas (Set.mem_univ (0 : ℂ)) (by simp)
  have hLHS_lim : Filter.Tendsto (fun k => ‖∫ ξ, h ξ * gk k ξ ∂μ‖) Filter.atTop
      (𝓝 ‖∫ ξ, h ξ * g_opt ξ ∂μ‖) := by
    refine Filter.Tendsto.norm ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => B * (2 * B ^ (q.toReal - 1)))
      (fun k => hh_cont.aestronglyMeasurable.mul (gk k).aestronglyMeasurable)
      (integrable_const _)
      (fun k => Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul]; exact mul_le_mul (hh_bdd ξ) (hgk_bound k ξ) (norm_nonneg _) hB_nonneg)
      (Filter.Eventually.of_forall fun ξ => (hgk_tendsto ξ).const_mul (h ξ))
  have hRHS_lim : Filter.Tendsto (fun k => M * (eLpNorm (gk k) q' μ).toReal) Filter.atTop
      (𝓝 (M * (∫ ξ, ‖h ξ‖ ^ q.toReal ∂μ) ^ (1 / q'.toReal))) := by
    have hint_lim : Filter.Tendsto (fun k => ∫ ξ, ‖gk k ξ‖ ^ q'.toReal ∂μ) Filter.atTop
        (𝓝 (∫ ξ, ‖g_opt ξ‖ ^ q'.toReal ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * B ^ (q.toReal - 1)) ^ q'.toReal)
        (fun k => ((gk k).measurable.norm.pow_const _).aestronglyMeasurable)
        (integrable_const _)
        (fun k => Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hgk_bound k ξ) hq'_r_pos.le)
        (Filter.Eventually.of_forall fun ξ => ((hgk_tendsto ξ).norm).rpow_const (Or.inr hq'_r_pos.le))
    simp_rw [hg_opt_pow] at hint_lim
    have heq_k : ∀ k, (eLpNorm (gk k) q' μ).toReal = (∫ ξ, ‖gk k ξ‖ ^ q'.toReal ∂μ) ^ (1 / q'.toReal) := by
      intro k
      have hmem : MemLp (gk k) q' μ :=
        MemLp.of_bound (gk k).aestronglyMeasurable (2 * B ^ (q.toReal - 1))
          (Filter.Eventually.of_forall (hgk_bound k))
      rw [hmem.eLpNorm_eq_integral_rpow_norm (zero_lt_one.trans hq'_gt1).ne' hq'_lt.ne,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _),
          one_div]
    simp_rw [heq_k]
    exact (hint_lim.rpow_const (Or.inr (by positivity))).const_mul M
  have hlim_le : ‖∫ ξ, h ξ * g_opt ξ ∂μ‖ ≤ M * (∫ ξ, ‖h ξ‖ ^ q.toReal ∂μ) ^ (1 / q'.toReal) :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall fun k => hbilin_sf (gk k))
  simp_rw [hprod_opt] at hlim_le
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)] at hlim_le
  let I : ℝ := ∫ ξ, ‖h ξ‖ ^ q.toReal ∂μ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hh_mem : MemLp h q μ :=
    MemLp.of_bound hh_cont.aestronglyMeasurable B (Filter.Eventually.of_forall hh_bdd)
  rw [hh_mem.eLpNorm_eq_integral_rpow_norm (zero_lt_one.trans hq_gt1).ne' hq_lt.ne]
  apply ENNReal.ofReal_le_ofReal
  change I ^ (q.toReal)⁻¹ ≤ M
  by_cases hI0 : I = 0
  · rw [hI0, Real.zero_rpow (inv_pos.mpr hq_r_pos).ne']
    exact hM_pos.le
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI0)
    have hdiv : I / I ^ (1 / q'.toReal) ≤ M :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hI_pos _)).mpr hlim_le
    have hpow_sub : I / I ^ (1 / q'.toReal) = I ^ (q.toReal)⁻¹ := by
      nth_rw 1 [← Real.rpow_one I]
      rw [← Real.rpow_sub hI_pos, one_div]
      congr 1
      linarith [hconj.inv_add_inv_eq_one]
    linarith

private lemma three_lines_fixed_g {n : ℕ} {μ : Measure (Space n)} [IsFiniteMeasure μ]
    {α₀ α₁ θ : ℝ} (hα₀_pos : 0 < α₀) (hα₁_pos : 0 < α₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ι : Type*} [Fintype ι] {E : ι → Set (Space n)}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_fin : ∀ i, volume (E i) < ⊤)
    (a : ι → ℂ) (ha_ne : ∀ i, a i ≠ 0)
    (g : Space n → ℂ) (hg_meas : Measurable g) (hg_bdd : ∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B)
    (A₀ A₁ : ℝ)
    (hb0 : ∀ z : ℂ, z.re = 0 →
      let αθ : ℝ := (1 - θ) * α₀ + θ * α₁
      let αz : ℂ → ℂ := fun w => ((1 - w) * (α₀ : ℂ) + w * (α₁ : ℂ)) / (αθ : ℂ)
      let az : ι → ℂ → ℂ := fun i w => ((‖a i‖ : ℂ) ^ (αz w)) * (a i / (‖a i‖ : ℂ))
      ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ ≤ A₀)
    (hb1 : ∀ z : ℂ, z.re = 1 →
      let αθ : ℝ := (1 - θ) * α₀ + θ * α₁
      let αz : ℂ → ℂ := fun w => ((1 - w) * (α₀ : ℂ) + w * (α₁ : ℂ)) / (αθ : ℂ)
      let az : ι → ℂ → ℂ := fun i w => ((‖a i‖ : ℂ) ^ (αz w)) * (a i / (‖a i‖ : ℂ))
      ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ ≤ A₁) :
    ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x) ξ * g ξ ∂μ‖ ≤
      A₀ ^ (1 - θ) * A₁ ^ θ := by
  classical
  rcases hg_bdd with ⟨B, hB⟩
  let αθ : ℝ := (1 - θ) * α₀ + θ * α₁
  have hαθ_pos : 0 < αθ := add_pos (mul_pos (by linarith) hα₀_pos) (mul_pos hθ0 hα₁_pos)
  let αz (z : ℂ) : ℂ := ((1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)) / (αθ : ℂ)
  let az (i : ι) (z : ℂ) : ℂ := ((‖a i‖ : ℂ) ^ (αz z)) * (a i / (‖a i‖ : ℂ))
  have haz_θ : ∀ i, az i (θ : ℂ) = a i := by
    intro i
    have hα_at_θ : αz (θ : ℂ) = 1 := by
      dsimp [αz]
      rw [div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hαθ_pos.ne')]
      push_cast [αθ]; ring
    dsimp [az]
    rw [hα_at_θ, Complex.cpow_one]
    have hne : (‖a i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (ha_ne i)).ne'
    field_simp [hne]
  have hαz_re : ∀ z : ℂ, (αz z).re = ((1 - z.re) * α₀ + z.re * α₁) / αθ := by
    intro z; dsimp [αz]; rw [Complex.div_ofReal_re]; simp [Complex.mul_re]
  have hnorm_az : ∀ i (z : ℂ), ‖az i z‖ = ‖a i‖ ^ (αz z).re := by
    intro i z
    have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr (ha_ne i)
    dsimp [az]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hpos.ne', mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hF_fz : ∀ (z : ℂ) (ξ : Space n),
      𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ =
        ∑ i : ι, az i z * 𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ := by
    intro z ξ
    simp only [Real.fourier_eq]
    have hsmul : (fun v => Real.fourierChar (-inner ℝ v ξ) • ∑ i : ι, (E i).indicator (fun _ => az i z) v) =
        fun v => ∑ i : ι, Real.fourierChar (-inner ℝ v ξ) • (E i).indicator (fun _ => az i z) v := by
      ext v; rw [Finset.smul_sum]
    rw [hsmul, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1; ext v
      by_cases hv : v ∈ E i
      · simp [hv, Circle.smul_def]; ring
      · simp [hv]
    · intro i _
      have hint : Integrable ((E i).indicator (fun _ => az i z)) volume :=
        (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i)
      exact (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (Space n))
        Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) ξ).2 hint
  let cI (i : ι) : ℂ := ∫ ξ, 𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ * g ξ ∂μ
  let Φ (z : ℂ) : ℂ := ∑ i : ι, az i z * cI i
  have hΦ_eq : ∀ z : ℂ, Φ z = ∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ := by
    intro z
    dsimp [Φ, cI]
    have hterm_int : ∀ i : ι, Integrable (fun ξ => az i z * (𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ * g ξ)) μ := by
      intro i
      have hFi_cont : Continuous (𝓕 ((E i).indicator (fun _ => (1 : ℂ)))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ))
          ((integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
      have hFi_bdd : ∀ ξ, ‖𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ‖ ≤ (volume (E i)).toReal := by
        intro ξ
        have h1 := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
          (innerₗ (Space n)) ((E i).indicator (fun _ => (1 : ℂ))) ξ
        have h2 : ∫ x, ‖(E i).indicator (fun _ => (1 : ℂ)) x‖ = (volume (E i)).toReal := by
          have hpt : (fun x => ‖(E i).indicator (fun _ => (1 : ℂ)) x‖) = (E i).indicator (fun _ => (1 : ℝ)) := by
            ext x; by_cases hx : x ∈ E i <;> simp [hx]
          rw [hpt, integral_indicator_const _ (hE_meas i), smul_eq_mul, mul_one]; rfl
        exact h1.trans_eq h2
      refine Integrable.of_bound
        (aestronglyMeasurable_const.mul (hFi_cont.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable))
        (‖az i z‖ * ((volume (E i)).toReal * max B 0)) (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [norm_mul]
      have hB' : ‖g ξ‖ ≤ max B 0 := (hB ξ).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hFi_bdd ξ) hB' (norm_nonneg _) ENNReal.toReal_nonneg) (norm_nonneg _)
    simp_rw [hF_fz, Finset.sum_mul]
    rw [integral_finset_sum _ (fun i _ => by simpa [mul_assoc] using hterm_int i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1; ext ξ; ring
  have hΦ_diff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun i _ => ?_
    have hα_diff : Differentiable ℂ αz := by
      dsimp [αz]
      exact (((differentiable_const 1).sub differentiable_id).mul (differentiable_const _)).add
        (differentiable_id.mul (differentiable_const _)) |>.div_const _
    have hpow_diff : Differentiable ℂ (fun z => (‖a i‖ : ℂ) ^ (αz z)) :=
      hα_diff.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (ha_ne i)).ne'))
    exact (hpow_diff.mul (differentiable_const _)).mul (differentiable_const _)
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    let Bα : ℝ := max (α₀ / αθ) (α₁ / αθ)
    refine ⟨∑ i : ι, (1 + ‖a i‖ ^ Bα) * ‖cI i‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, Φ]
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hre0 : 0 ≤ (αz z).re := by
      rw [hαz_re]
      exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hα₀_pos.le) (mul_nonneg hz0 hα₁_pos.le)) hαθ_pos.le
    have hreB : (αz z).re ≤ Bα := by
      rw [hαz_re, add_div, mul_div_assoc, mul_div_assoc]
      have h1 : (1 - z.re) * (α₀ / αθ) ≤ (1 - z.re) * Bα := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have h2 : z.re * (α₁ / αθ) ≤ z.re * Bα := mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
      linarith
    calc ‖∑ i : ι, az i z * cI i‖
        ≤ ∑ i : ι, ‖az i z * cI i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖a i‖ ^ (αz z).re * ‖cI i‖ := by simp_rw [norm_mul, hnorm_az]
      _ ≤ ∑ i : ι, (1 + ‖a i‖ ^ Bα) * ‖cI i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right
            (real_rpow_le_one_add (norm_pos_iff.mpr (ha_ne i)) hre0 hreB) (norm_nonneg _)
  have h3 := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := Φ) (z := (θ : ℂ)) (a := A₀) (b := A₁) (l := 0) (u := 1)
    zero_lt_one ⟨by simp [hθ0.le], by simp [hθ1.le]⟩ hΦ_diff.diffContOnCl hΦ_bdd
    (fun z hz => by rw [hΦ_eq z]; exact hb0 z hz)
    (fun z hz => by rw [hΦ_eq z]; exact hb1 z hz)
  simp only [Complex.ofReal_re, sub_zero, div_one] at h3
  rw [hΦ_eq (θ : ℂ)] at h3
  have hf_eq : (fun x => ∑ i : ι, (E i).indicator (fun _ => az i (θ : ℂ)) x) =
      fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x := by
    ext x; simp [haz_θ]
  rwa [hf_eq] at h3

private lemma simple_bilin_interp_qmid_bilin {n : ℕ} {S : Set (Space n)}
    (hfin : Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤)
    {p₀ q₀ p₁ q₁ p q' : ℝ≥0∞}
    (hp₀1 : 1 ≤ p₀) (hp₀top : p₀ < ⊤) (hq₀1 : 1 ≤ q₀)
    (hp₁1 : 1 ≤ p₁) (hp₁top : p₁ < ⊤) (hq₁1 : 1 ≤ q₁)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {α₀ α₁ αθ β₀ β₁ βθ : ℝ}
    (hα₀_def : α₀ = (p₀.toReal)⁻¹) (hα₁_def : α₁ = (p₁.toReal)⁻¹)
    (hαθ_def : αθ = (1 - θ) * α₀ + θ * α₁) (hαθ_pos : 0 < αθ)
    (hp1 : 1 ≤ p) (hptop : p < ⊤) (hp_toReal : p.toReal = αθ⁻¹)
    (hβ₀_def : β₀ = 1 - q₀⁻¹.toReal) (hβ₁_def : β₁ = 1 - q₁⁻¹.toReal)
    (hβ_interp : βθ = (1 - θ) * β₀ + θ * β₁)
    (hβ₀_nonneg : 0 ≤ β₀) (hβ₁_nonneg : 0 ≤ β₁) (hβθ_pos : 0 < βθ)
    (hq'_1 : 1 ≤ q') (hq'_lt_top : q' < ⊤) (hq'_toReal : q'.toReal = βθ⁻¹)
    {C₀ C₁ : ℝ} (hC₀pos : 0 < C₀) (hC₁pos : 0 < C₁)
    (hC₀ : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (𝓕 (g : Space n → ℂ)) q₀ ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
        ENNReal.ofReal C₀ * eLpNorm (g : Space n → ℂ) p₀ volume)
    (hC₁ : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (𝓕 (g : Space n → ℂ)) q₁ ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
        ENNReal.ofReal C₁ * eLpNorm (g : Space n → ℂ) p₁ volume)
    {ι : Type*} [Fintype ι] {E : ι → Set (Space n)}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_fin : ∀ i, volume (E i) < ⊤)
    (hE_disj : Pairwise (Disjoint on E))
    (a : ι → ℂ) (ha_ne : ∀ i, a i ≠ 0)
    (hf_norm : eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x) p volume = 1)
    {κ : Type} [Fintype κ] {F : κ → Set (Space n)}
    (hF_meas : ∀ j, MeasurableSet (F j)) (hF_disj : Pairwise (Disjoint on F))
    (b : κ → ℂ) (hb_ne : ∀ j, b j ≠ 0)
    (hg_norm : eLpNorm (fun ξ => ∑ j : κ, (F j).indicator (fun _ => b j) ξ) q'
      ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) = 1) :
    ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x) ξ *
        (∑ j : κ, (F j).indicator (fun _ => b j) ξ) ∂((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S)‖ ≤
      C₀ ^ (1 - θ) * C₁ ^ θ := by
  classical
  let μ : Measure (Space n) := (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S
  have hμ_univ : μ Set.univ < ⊤ := by simpa [μ] using hfin
  haveI : IsFiniteMeasure μ := ⟨hμ_univ⟩
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀1).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁1).ne'
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀top.ne
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top.ne
  have hα₀_pos : 0 < α₀ := by rw [hα₀_def]; exact inv_pos.mpr hp₀_pos
  have hα₁_pos : 0 < α₁ := by rw [hα₁_def]; exact inv_pos.mpr hp₁_pos
  let αz (z : ℂ) : ℂ := ((1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)) / (αθ : ℂ)
  let az (i : ι) (z : ℂ) : ℂ := ((‖a i‖ : ℂ) ^ (αz z)) * (a i / (‖a i‖ : ℂ))
  have haz_θ : ∀ i, az i (θ : ℂ) = a i := by
    intro i
    have hα_at_θ : αz (θ : ℂ) = 1 := by
      dsimp [αz]
      rw [div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hαθ_pos.ne')]
      rw [hαθ_def]; push_cast; ring
    dsimp [az]
    rw [hα_at_θ, Complex.cpow_one]
    have hne : (‖a i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (ha_ne i)).ne'
    field_simp [hne]
  have hαz_re : ∀ z : ℂ, (αz z).re = ((1 - z.re) * α₀ + z.re * α₁) / αθ := by
    intro z; dsimp [αz]; rw [Complex.div_ofReal_re]; simp [Complex.mul_re]
  have hnorm_az : ∀ i (z : ℂ), ‖az i z‖ = ‖a i‖ ^ (αz z).re := by
    intro i z
    have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr (ha_ne i)
    dsimp [az]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hpos.ne', mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hf_sum_one : ∑ i : ι, ‖a i‖ₑ ^ p.toReal * volume (E i) = 1 := by
    have hdisj := eLpNorm_disjoint_sum (ν := volume) hE_meas hE_disj a hp1 hptop
    rw [hdisj] at hf_norm
    have h1 := congrArg (fun x : ℝ≥0∞ => x ^ p.toReal) hf_norm
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1
    exact h1
  have hfz_norm_0 : ∀ z : ℂ, z.re = 0 →
      eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) p₀ volume = 1 := by
    intro z hz
    rw [eLpNorm_disjoint_sum (ν := volume) hE_meas hE_disj (fun i => az i z) hp₀1 hp₀top]
    have hα_re : (αz z).re * p₀.toReal = p.toReal := by
      rw [hαz_re, hz, sub_zero, one_mul, zero_mul, add_zero, hp_toReal, hα₀_def]
      field_simp [hp₀_pos.ne', hαθ_pos.ne']
    have hterm : ∀ i : ι, ‖az i z‖ₑ ^ p₀.toReal = ‖a i‖ₑ ^ p.toReal := by
      intro i
      rw [← ofReal_norm, hnorm_az i z, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀_pos.le,
          ← Real.rpow_mul (norm_nonneg _), hα_re,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by rw [hp_toReal]; positivity)]
    simp_rw [hterm, hf_sum_one, ENNReal.one_rpow]
  have hfz_norm_1 : ∀ z : ℂ, z.re = 1 →
      eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) p₁ volume = 1 := by
    intro z hz
    rw [eLpNorm_disjoint_sum (ν := volume) hE_meas hE_disj (fun i => az i z) hp₁1 hp₁top]
    have hα_re : (αz z).re * p₁.toReal = p.toReal := by
      rw [hαz_re, hz, sub_self, zero_mul, zero_add, one_mul, hp_toReal, hα₁_def]
      field_simp [hp₁_pos.ne', hαθ_pos.ne']
    have hterm : ∀ i : ι, ‖az i z‖ₑ ^ p₁.toReal = ‖a i‖ₑ ^ p.toReal := by
      intro i
      rw [← ofReal_norm, hnorm_az i z, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁_pos.le,
          ← Real.rpow_mul (norm_nonneg _), hα_re,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by rw [hp_toReal]; positivity)]
    simp_rw [hterm, hf_sum_one, ENNReal.one_rpow]
  have hF_fz : ∀ (z : ℂ) (ξ : Space n),
      𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ =
        ∑ i : ι, az i z * 𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ := by
    intro z ξ
    simp only [Real.fourier_eq]
    have hsmul : (fun v => Real.fourierChar (-inner ℝ v ξ) • ∑ i : ι, (E i).indicator (fun _ => az i z) v) =
        fun v => ∑ i : ι, Real.fourierChar (-inner ℝ v ξ) • (E i).indicator (fun _ => az i z) v := by
      ext v; rw [Finset.smul_sum]
    rw [hsmul, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1; ext v
      by_cases hv : v ∈ E i
      · simp [hv, Circle.smul_def]; ring
      · simp [hv]
    · intro i _
      have hint : Integrable ((E i).indicator (fun _ => az i z)) volume :=
        (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i)
      exact (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (Space n))
        Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) ξ).2 hint
  let βz (z : ℂ) : ℂ := ((1 - z) * (β₀ : ℂ) + z * (β₁ : ℂ)) / (βθ : ℂ)
  let bz (j : κ) (z : ℂ) : ℂ := ((‖b j‖ : ℂ) ^ (βz z)) * (b j / (‖b j‖ : ℂ))
  have hbz_θ : ∀ j, bz j (θ : ℂ) = b j := by
    intro j
    have hβ_at_θ : βz (θ : ℂ) = 1 := by
      dsimp [βz]
      rw [div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hβθ_pos.ne')]
      rw [hβ_interp]; push_cast; ring
    dsimp [bz]
    rw [hβ_at_θ, Complex.cpow_one]
    have hne : (‖b j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hb_ne j)).ne'
    field_simp [hne]
  have hβz_re : ∀ z : ℂ, (βz z).re = ((1 - z.re) * β₀ + z.re * β₁) / βθ := by
    intro z; dsimp [βz]; rw [Complex.div_ofReal_re]; simp [Complex.mul_re]
  have hnorm_bz : ∀ j (z : ℂ), ‖bz j z‖ = ‖b j‖ ^ (βz z).re := by
    intro j z
    have hpos : 0 < ‖b j‖ := norm_pos_iff.mpr (hb_ne j)
    dsimp [bz]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hpos.ne', mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hg_sum_one : ∑ j : κ, ‖b j‖ₑ ^ q'.toReal * μ (F j) = 1 := by
    have hdisj := eLpNorm_disjoint_sum (ν := μ) hF_meas hF_disj b hq'_1 hq'_lt_top
    rw [hdisj] at hg_norm
    have h1 := congrArg (fun x : ℝ≥0∞ => x ^ q'.toReal) hg_norm
    have hq'_pos : 0 < q'.toReal := by rw [hq'_toReal]; positivity
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'_pos.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1
    exact h1
  have hgz_holder : ∀ (qi : ℝ≥0∞) (βi : ℝ) (z : ℂ),
      1 ≤ qi → βi = 1 - qi⁻¹.toReal → (βz z).re = βi / βθ →
      ∀ (h : Space n → ℂ), AEStronglyMeasurable h μ →
        ∀ (Ci : ℝ), 0 < Ci → eLpNorm h qi μ ≤ ENNReal.ofReal Ci →
        ‖∫ ξ, h ξ * (∑ j : κ, (F j).indicator (fun _ => bz j z) ξ) ∂μ‖ ≤ Ci := by
    intro qi βi z hqi1 hβi_def hβz_val h hh_meas Ci hCi_pos hh_bound
    let gz : Space n → ℂ := fun ξ => ∑ j : κ, (F j).indicator (fun _ => bz j z) ξ
    have hgz_meas : AEStronglyMeasurable gz μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
        aestronglyMeasurable_const.indicator (hF_meas j)
    by_cases hqi_eq1 : qi = 1
    · subst hqi_eq1
      have hβi0 : βi = 0 := by simp [hβi_def]
      have hgz_top : eLpNorm gz ⊤ μ ≤ 1 := by
        rw [eLpNorm_exponent_top]
        refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun ξ => ?_)
        by_cases hex : ∃ j, ξ ∈ F j
        · obtain ⟨j₀, hj₀⟩ := hex
          have hother : ∀ j, j ≠ j₀ → ξ ∉ F j := fun j hne hj =>
            Set.disjoint_left.mp (hF_disj hne) hj hj₀
          have hval : gz ξ = bz j₀ z := by
            dsimp [gz]
            rw [Finset.sum_eq_single j₀
              (fun j _ hne => Set.indicator_of_notMem (hother j hne) _)
              (fun h => absurd (Finset.mem_univ j₀) h), Set.indicator_of_mem hj₀]
          rw [hval, ← ofReal_norm, hnorm_bz, hβz_val, hβi0, zero_div, Real.rpow_zero, ENNReal.ofReal_one]
        · push Not at hex
          have hval : gz ξ = 0 := by dsimp [gz]; simp [hex]
          simp [hval]
      have hle := enorm_integral_mul_le_eLpNorm (ν := μ) (q := 1) (q' := ⊤)
        hh_meas hgz_meas le_rfl (Or.inl ⟨rfl, rfl⟩)
      have hle2 : ‖∫ ξ, h ξ * gz ξ ∂μ‖ₑ ≤ ENNReal.ofReal Ci := by
        calc _ ≤ eLpNorm h 1 μ * eLpNorm gz ⊤ μ := hle
          _ ≤ ENNReal.ofReal Ci * 1 := mul_le_mul' hh_bound hgz_top
          _ = ENNReal.ofReal Ci := mul_one _
      rw [← ofReal_norm] at hle2
      exact (ENNReal.ofReal_le_ofReal_iff hCi_pos.le).mp hle2
    by_cases hqi_top : qi = ⊤
    · subst hqi_top
      have hβi1 : βi = 1 := by simp [hβi_def]
      have hgz_1 : eLpNorm gz 1 μ = 1 := by
        rw [eLpNorm_disjoint_sum (ν := μ) hF_meas hF_disj (fun j => bz j z) le_rfl ENNReal.one_lt_top]
        have hre : (βz z).re * (1 : ℝ≥0∞).toReal = q'.toReal := by
          rw [hβz_val, hβi1, ENNReal.toReal_one, mul_one, hq'_toReal, one_div]
        have hterm : ∀ j : κ, ‖bz j z‖ₑ ^ (1 : ℝ≥0∞).toReal = ‖b j‖ₑ ^ q'.toReal := by
          intro j
          rw [← ofReal_norm, hnorm_bz j z, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg,
              ← Real.rpow_mul (norm_nonneg _), hre,
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by rw [hq'_toReal]; positivity)]
        simp_rw [hterm, hg_sum_one, ENNReal.one_rpow]
      have hle := enorm_integral_mul_le_eLpNorm (ν := μ) (q := ⊤) (q' := 1)
        hh_meas hgz_meas le_top (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hle2 : ‖∫ ξ, h ξ * gz ξ ∂μ‖ₑ ≤ ENNReal.ofReal Ci := by
        calc _ ≤ eLpNorm h ⊤ μ * eLpNorm gz 1 μ := hle
          _ ≤ ENNReal.ofReal Ci * 1 := mul_le_mul' hh_bound hgz_1.le
          _ = ENNReal.ofReal Ci := mul_one _
      rw [← ofReal_norm] at hle2
      exact (ENNReal.ofReal_le_ofReal_iff hCi_pos.le).mp hle2
    · have hqi_gt1 : 1 < qi := lt_of_le_of_ne hqi1 (Ne.symm hqi_eq1)
      have hqi_lt : qi < ⊤ := lt_top_iff_ne_top.mpr hqi_top
      have hqi_r_gt1 : 1 < qi.toReal := by
        rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hqi_top hqi_gt1
      have hqi_r_pos : 0 < qi.toReal := lt_trans zero_lt_one hqi_r_gt1
      have hβi_eq : βi = 1 - (qi.toReal)⁻¹ := by rw [hβi_def, ENNReal.toReal_inv]
      have hβi_pos : 0 < βi := by rw [hβi_eq, sub_pos, inv_lt_one_iff₀]; exact Or.inr hqi_r_gt1
      have hβi_lt1 : βi < 1 := by rw [hβi_eq]; linarith [inv_pos.mpr hqi_r_pos]
      let qi' : ℝ≥0∞ := ENNReal.ofReal βi⁻¹
      have hqi'_toReal : qi'.toReal = βi⁻¹ := ENNReal.toReal_ofReal (by positivity)
      have hqi'_gt1 : 1 < qi' := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (one_lt_inv₀ hβi_pos |>.mpr hβi_lt1)
      have hqi'_lt : qi' < ⊤ := ENNReal.ofReal_lt_top
      have hhc : qi.toReal.HolderConjugate qi'.toReal := by
        rw [Real.holderConjugate_iff]
        refine ⟨hqi_r_gt1, ?_⟩
        rw [hqi'_toReal, inv_inv, hβi_eq]; ring
      have hgz_norm : eLpNorm gz qi' μ = 1 := by
        rw [eLpNorm_disjoint_sum (ν := μ) hF_meas hF_disj (fun j => bz j z) hqi'_gt1.le hqi'_lt]
        have hre : (βz z).re * qi'.toReal = q'.toReal := by
          rw [hβz_val, hqi'_toReal, hq'_toReal]
          field_simp [hβi_pos.ne', hβθ_pos.ne']
        have hterm : ∀ j : κ, ‖bz j z‖ₑ ^ qi'.toReal = ‖b j‖ₑ ^ q'.toReal := by
          intro j
          rw [← ofReal_norm, hnorm_bz j z, ← ofReal_norm,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by rw [hqi'_toReal]; positivity),
              ← Real.rpow_mul (norm_nonneg _), hre,
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by rw [hq'_toReal]; positivity)]
        simp_rw [hterm, hg_sum_one, ENNReal.one_rpow]
      have hle := enorm_integral_mul_le_eLpNorm (ν := μ) (q := qi) (q' := qi')
        hh_meas hgz_meas hqi1 (Or.inr (Or.inr ⟨hqi_gt1, hqi_lt, hqi'_gt1, hqi'_lt, hhc⟩))
      have hle2 : ‖∫ ξ, h ξ * gz ξ ∂μ‖ₑ ≤ ENNReal.ofReal Ci := by
        calc _ ≤ eLpNorm h qi μ * eLpNorm gz qi' μ := hle
          _ ≤ ENNReal.ofReal Ci * 1 := mul_le_mul' hh_bound hgz_norm.le
          _ = ENNReal.ofReal Ci := mul_one _
      rw [← ofReal_norm] at hle2
      exact (ENNReal.ofReal_le_ofReal_iff hCi_pos.le).mp hle2
  let cIJ (i : ι) (j : κ) : ℂ :=
    ∫ ξ, (F j).indicator (fun ξ => 𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ) ξ ∂μ
  let Φ (z : ℂ) : ℂ := ∑ i : ι, ∑ j : κ, az i z * bz j z * cIJ i j
  have hΦ_eq : ∀ z : ℂ, Φ z =
      ∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ *
        (∑ j : κ, (F j).indicator (fun _ => bz j z) ξ) ∂μ := by
    intro z
    have hterm_int : ∀ i : ι, ∀ j : κ,
        Integrable (fun ξ => az i z * 𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ *
          (F j).indicator (fun _ => bz j z) ξ) μ := by
      intro i j
      have hFi_cont : Continuous (𝓕 ((E i).indicator (fun _ => (1 : ℂ)))) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ))
          ((integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
      have hFi_bdd : ∀ ξ, ‖𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ‖ ≤ (volume (E i)).toReal := by
        intro ξ
        have h1 := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
          (innerₗ (Space n)) ((E i).indicator (fun _ => (1 : ℂ))) ξ
        have h2 : ∫ x, ‖(E i).indicator (fun _ => (1 : ℂ)) x‖ = (volume (E i)).toReal := by
          have hpt : (fun x => ‖(E i).indicator (fun _ => (1 : ℂ)) x‖) = (E i).indicator (fun _ => (1 : ℝ)) := by
            ext x; by_cases hx : x ∈ E i <;> simp [hx]
          rw [hpt, integral_indicator_const _ (hE_meas i), smul_eq_mul, mul_one]; rfl
        exact h1.trans_eq h2
      refine Integrable.of_bound
        ((aestronglyMeasurable_const.mul hFi_cont.aestronglyMeasurable).mul
          (aestronglyMeasurable_const.indicator (hF_meas j)))
        (‖az i z‖ * (volume (E i)).toReal * ‖bz j z‖) (Filter.Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_mul]
      have hFj_le : ‖(F j).indicator (fun _ => bz j z) ξ‖ ≤ ‖bz j z‖ := by
        by_cases hξ : ξ ∈ F j <;> simp [hξ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hFi_bdd ξ) (norm_nonneg _)) hFj_le
        (norm_nonneg _) (by positivity)
    simp_rw [hF_fz, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hterm_int i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => hterm_int i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [cIJ]
    rw [← integral_const_mul]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ F j
    · simp [hξ]; ring
    · simp [hξ]
  have hΦ_diff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
    have hα_diff : Differentiable ℂ αz := by
      dsimp [αz]
      exact (((differentiable_const 1).sub differentiable_id).mul (differentiable_const _)).add
        (differentiable_id.mul (differentiable_const _)) |>.div_const _
    have hβ_diff : Differentiable ℂ βz := by
      dsimp [βz]
      exact (((differentiable_const 1).sub differentiable_id).mul (differentiable_const _)).add
        (differentiable_id.mul (differentiable_const _)) |>.div_const _
    have ha_diff : Differentiable ℂ (fun z => az i z) :=
      (hα_diff.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (ha_ne i)).ne'))).mul
        (differentiable_const _)
    have hb_diff : Differentiable ℂ (fun z => bz j z) :=
      (hβ_diff.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hb_ne j)).ne'))).mul
        (differentiable_const _)
    exact (ha_diff.mul hb_diff).mul (differentiable_const _)
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    let Bα : ℝ := max (α₀ / αθ) (α₁ / αθ)
    let Bβ : ℝ := max (β₀ / βθ) (β₁ / βθ)
    refine ⟨∑ i : ι, ∑ j : κ, (1 + ‖a i‖ ^ Bα) * (1 + ‖b j‖ ^ Bβ) * ‖cIJ i j‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, Φ]
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hreα0 : 0 ≤ (αz z).re := by
      rw [hαz_re]
      exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hα₀_pos.le) (mul_nonneg hz0 hα₁_pos.le)) hαθ_pos.le
    have hreαB : (αz z).re ≤ Bα := by
      rw [hαz_re, add_div, mul_div_assoc, mul_div_assoc]
      have h1 : (1 - z.re) * (α₀ / αθ) ≤ (1 - z.re) * Bα := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have h2 : z.re * (α₁ / αθ) ≤ z.re * Bα := mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
      linarith
    have hreβ0 : 0 ≤ (βz z).re := by
      rw [hβz_re]
      exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hβ₀_nonneg) (mul_nonneg hz0 hβ₁_nonneg)) hβθ_pos.le
    have hreβB : (βz z).re ≤ Bβ := by
      rw [hβz_re, add_div, mul_div_assoc, mul_div_assoc]
      have h1 : (1 - z.re) * (β₀ / βθ) ≤ (1 - z.re) * Bβ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have h2 : z.re * (β₁ / βθ) ≤ z.re * Bβ := mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
      linarith
    calc ‖∑ i : ι, ∑ j : κ, az i z * bz j z * cIJ i j‖
        ≤ ∑ i : ι, ‖∑ j : κ, az i z * bz j z * cIJ i j‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ j : κ, ‖az i z * bz j z * cIJ i j‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : ι, ∑ j : κ, ‖a i‖ ^ (αz z).re * ‖b j‖ ^ (βz z).re * ‖cIJ i j‖ := by
          simp_rw [norm_mul, hnorm_az, hnorm_bz]
      _ ≤ ∑ i : ι, ∑ j : κ, (1 + ‖a i‖ ^ Bα) * (1 + ‖b j‖ ^ Bβ) * ‖cIJ i j‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 := real_rpow_le_one_add (norm_pos_iff.mpr (ha_ne i)) hreα0 hreαB
          have h2 := real_rpow_le_one_add (norm_pos_iff.mpr (hb_ne j)) hreβ0 hreβB
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)) (norm_nonneg _)
  have h3 := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := Φ) (z := (θ : ℂ)) (a := C₀) (b := C₁) (l := 0) (u := 1)
    zero_lt_one ⟨by simp [hθ0.le], by simp [hθ1.le]⟩ hΦ_diff.diffContOnCl hΦ_bdd
    (fun z hz => by
      rw [hΦ_eq z]
      have hbound := restrictionEstimate_on_finite_sum hp₀1 hp₀top hq₀1 hfin hC₀pos hC₀ hE_meas hE_fin (fun i => az i z)
      rw [hfz_norm_0 z hz, mul_one] at hbound
      have hcont : Continuous (𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ))
          (integrable_finset_sum Finset.univ fun i _ =>
            (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
      exact hgz_holder q₀ β₀ z hq₀1 hβ₀_def (by rw [hβz_re, hz]; simp) _ hcont.aestronglyMeasurable C₀ hC₀pos hbound)
    (fun z hz => by
      rw [hΦ_eq z]
      have hbound := restrictionEstimate_on_finite_sum hp₁1 hp₁top hq₁1 hfin hC₁pos hC₁ hE_meas hE_fin (fun i => az i z)
      rw [hfz_norm_1 z hz, mul_one] at hbound
      have hcont : Continuous (𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ))
          (integrable_finset_sum Finset.univ fun i _ =>
            (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
      exact hgz_holder q₁ β₁ z hq₁1 hβ₁_def (by rw [hβz_re, hz]; simp) _ hcont.aestronglyMeasurable C₁ hC₁pos hbound)
  simp only [Complex.ofReal_re, sub_zero, div_one] at h3
  rw [hΦ_eq (θ : ℂ)] at h3
  have hf_eq : (fun x => ∑ i : ι, (E i).indicator (fun _ => az i (θ : ℂ)) x) =
      fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x := by
    ext x; simp [haz_θ]
  have hg_pt : ∀ ξ, (∑ j : κ, (F j).indicator (fun _ => bz j (θ : ℂ)) ξ) =
      ∑ j : κ, (F j).indicator (fun _ => b j) ξ := by
    intro ξ; simp [hbz_θ]
  simp_rw [hg_pt] at h3
  rwa [hf_eq] at h3

private lemma simple_bilin_interp {n : ℕ} {S : Set (Space n)}
    (hfin : Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤)
    {p₀ q₀ p₁ q₁ p q : ℝ≥0∞}
    (hp₀1 : 1 ≤ p₀) (hp₀top : p₀ < ⊤) (hq₀1 : 1 ≤ q₀)
    (hp₁1 : 1 ≤ p₁) (hp₁top : p₁ < ⊤) (hq₁1 : 1 ≤ q₁)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq_eq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {C₀ C₁ : ℝ} (hC₀pos : 0 < C₀) (hC₁pos : 0 < C₁)
    (hC₀ : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (𝓕 (g : Space n → ℂ)) q₀ ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
        ENNReal.ofReal C₀ * eLpNorm (g : Space n → ℂ) p₀ volume)
    (hC₁ : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (𝓕 (g : Space n → ℂ)) q₁ ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
        ENNReal.ofReal C₁ * eLpNorm (g : Space n → ℂ) p₁ volume)
    {ι : Type*} [Fintype ι] {E : ι → Set (Space n)}
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_fin : ∀ i, volume (E i) < ⊤)
    (hE_disj : Pairwise (Disjoint on E))
    (a : ι → ℂ) (ha_ne : ∀ i, a i ≠ 0)
    (hf_norm : eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x) p volume = 1) :
    let μ : Measure (Space n) := (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S
    let f : Space n → ℂ := fun x => ∑ i : ι, (E i).indicator (fun _ => a i) x
    eLpNorm (𝓕 f) q μ ≤ ENNReal.ofReal (C₀ ^ (1 - θ) * C₁ ^ θ) := by
  classical
  intro μ f
  have hμ_univ : μ Set.univ < ⊤ := by simpa [μ] using hfin
  haveI : IsFiniteMeasure μ := ⟨hμ_univ⟩
  let M : ℝ := C₀ ^ (1 - θ) * C₁ ^ θ
  have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hC₀pos _) (Real.rpow_pos_of_pos hC₁pos _)
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀1).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁1).ne'
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀top.ne
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top.ne
  have hp₀_ge1 : 1 ≤ p₀.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp₀top.ne hp₀1
  have hp₁_ge1 : 1 ≤ p₁.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp₁top.ne hp₁1
  let α₀ : ℝ := (p₀.toReal)⁻¹
  let α₁ : ℝ := (p₁.toReal)⁻¹
  let αθ : ℝ := (1 - θ) * α₀ + θ * α₁
  have hα₀_pos : 0 < α₀ := inv_pos.mpr hp₀_pos
  have hα₁_pos : 0 < α₁ := inv_pos.mpr hp₁_pos
  have hαθ_pos : 0 < αθ := add_pos (mul_pos (by linarith) hα₀_pos) (mul_pos hθ0 hα₁_pos)
  have hαθ_le1 : αθ ≤ 1 := by
    have h0 : (1 - θ) * α₀ ≤ (1 - θ) * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hp₀_ge1) (by linarith)
    have h1 : θ * α₁ ≤ θ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hp₁_ge1) hθ0.le
    dsimp [αθ]; linarith
  have hp_inv_eq : p⁻¹ = ENNReal.ofReal αθ := by
    rw [hp_eq]
    have h0 : p₀⁻¹ = ENNReal.ofReal α₀ := by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp₀0), ENNReal.toReal_inv]
    have h1 : p₁⁻¹ = ENNReal.ofReal α₁ := by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp₁0), ENNReal.toReal_inv]
    rw [h0, h1, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hθ0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hp_eq_ofReal : p = ENNReal.ofReal αθ⁻¹ := by
    rw [← inv_inv p, hp_inv_eq, ENNReal.ofReal_inv_of_pos hαθ_pos]
  have hp1 : 1 ≤ p := by
    rw [hp_eq_ofReal, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_inv₀ hαθ_pos |>.mpr hαθ_le1)
  have hptop : p < ⊤ := by rw [hp_eq_ofReal]; exact ENNReal.ofReal_lt_top
  have hp_toReal : p.toReal = αθ⁻¹ := by
    rw [hp_eq_ofReal, ENNReal.toReal_ofReal (by positivity)]
  -- Real inverse exponents for q
  let γ₀ : ℝ := q₀⁻¹.toReal
  let γ₁ : ℝ := q₁⁻¹.toReal
  let γθ : ℝ := (1 - θ) * γ₀ + θ * γ₁
  have hγ₀_nonneg : 0 ≤ γ₀ := ENNReal.toReal_nonneg
  have hγ₁_nonneg : 0 ≤ γ₁ := ENNReal.toReal_nonneg
  have hγ₀_le1 : γ₀ ≤ 1 := by
    have : q₀⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq₀1
    simpa [γ₀] using ENNReal.toReal_mono ENNReal.one_ne_top this
  have hγ₁_le1 : γ₁ ≤ 1 := by
    have : q₁⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq₁1
    simpa [γ₁] using ENNReal.toReal_mono ENNReal.one_ne_top this
  have hq_inv_eq : q⁻¹ = ENNReal.ofReal γθ := by
    rw [hq_eq]
    have h0 : q₀⁻¹ = ENNReal.ofReal γ₀ :=
      (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₀1).ne')).symm
    have h1 : q₁⁻¹ = ENNReal.ofReal γ₁ :=
      (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₁1).ne')).symm
    rw [h0, h1, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hθ0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
  let β₀ : ℝ := 1 - γ₀
  let β₁ : ℝ := 1 - γ₁
  let βθ : ℝ := 1 - γθ
  have hβ_interp : βθ = (1 - θ) * β₀ + θ * β₁ := by dsimp [βθ, β₀, β₁, γθ]; ring
  have hβ₀_nonneg : 0 ≤ β₀ := by linarith
  have hβ₁_nonneg : 0 ≤ β₁ := by linarith
  have hβθ_nonneg : 0 ≤ βθ := by
    rw [hβ_interp]
    exact add_nonneg (mul_nonneg (by linarith) hβ₀_nonneg) (mul_nonneg hθ0.le hβ₁_nonneg)
  -- Analytic family a_z i z
  let αz (z : ℂ) : ℂ := ((1 - z) * (α₀ : ℂ) + z * (α₁ : ℂ)) / (αθ : ℂ)
  let az (i : ι) (z : ℂ) : ℂ := ((‖a i‖ : ℂ) ^ (αz z)) * (a i / (‖a i‖ : ℂ))
  have haz_θ : ∀ i, az i (θ : ℂ) = a i := by
    intro i
    have hα_at_θ : αz (θ : ℂ) = 1 := by
      dsimp [αz]
      rw [div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hαθ_pos.ne')]
      push_cast [αθ]; ring
    dsimp [az]
    rw [hα_at_θ, Complex.cpow_one]
    have hne : (‖a i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (ha_ne i)).ne'
    field_simp [hne]
  have hαz_re : ∀ z : ℂ, (αz z).re = ((1 - z.re) * α₀ + z.re * α₁) / αθ := by
    intro z
    dsimp [αz]
    rw [Complex.div_ofReal_re]
    simp [Complex.mul_re]
  have hnorm_az : ∀ i (z : ℂ), ‖az i z‖ = ‖a i‖ ^ (αz z).re := by
    intro i z
    have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr (ha_ne i)
    dsimp [az]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hpos.ne', mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  -- Norm of f_z on Re(z) = 0 and Re(z) = 1
  have hf_sum_one : ∑ i : ι, ‖a i‖ₑ ^ p.toReal * volume (E i) = 1 := by
    have hdisj := eLpNorm_disjoint_sum (ν := volume) hE_meas hE_disj a hp1 hptop
    rw [hdisj] at hf_norm
    have h1 := congrArg (fun x : ℝ≥0∞ => x ^ p.toReal) hf_norm
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hptop.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h1
    exact h1
  have hfz_norm_0 : ∀ z : ℂ, z.re = 0 →
      eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) p₀ volume = 1 := by
    intro z hz
    rw [eLpNorm_disjoint_sum (ν := volume) hE_meas hE_disj (fun i => az i z) hp₀1 hp₀top]
    have hα_re : (αz z).re * p₀.toReal = p.toReal := by
      rw [hαz_re, hz, sub_zero, one_mul, zero_mul, add_zero, hp_toReal]
      dsimp [α₀]
      field_simp [hp₀_pos.ne', hαθ_pos.ne']
    have hterm : ∀ i : ι, ‖az i z‖ₑ ^ p₀.toReal = ‖a i‖ₑ ^ p.toReal := by
      intro i
      rw [← ofReal_norm, hnorm_az i z, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀_pos.le,
          ← Real.rpow_mul (norm_nonneg _), hα_re,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by rw [hp_toReal]; positivity)]
    simp_rw [hterm, hf_sum_one, ENNReal.one_rpow]
  have hfz_norm_1 : ∀ z : ℂ, z.re = 1 →
      eLpNorm (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) p₁ volume = 1 := by
    intro z hz
    rw [eLpNorm_disjoint_sum (ν := volume) hE_meas hE_disj (fun i => az i z) hp₁1 hp₁top]
    have hα_re : (αz z).re * p₁.toReal = p.toReal := by
      rw [hαz_re, hz, sub_self, zero_mul, zero_add, one_mul, hp_toReal]
      dsimp [α₁]
      field_simp [hp₁_pos.ne', hαθ_pos.ne']
    have hterm : ∀ i : ι, ‖az i z‖ₑ ^ p₁.toReal = ‖a i‖ₑ ^ p.toReal := by
      intro i
      rw [← ofReal_norm, hnorm_az i z, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁_pos.le,
          ← Real.rpow_mul (norm_nonneg _), hα_re,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by rw [hp_toReal]; positivity)]
    simp_rw [hterm, hf_sum_one, ENNReal.one_rpow]
  -- Linearity of Fourier transform on finite simple sums
  have hF_fz : ∀ (z : ℂ) (ξ : Space n),
      𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ =
        ∑ i : ι, az i z * 𝓕 ((E i).indicator (fun _ => (1 : ℂ))) ξ := by
    intro z ξ
    simp only [Real.fourier_eq]
    have hsmul : (fun v => Real.fourierChar (-inner ℝ v ξ) • ∑ i : ι, (E i).indicator (fun _ => az i z) v) =
        fun v => ∑ i : ι, Real.fourierChar (-inner ℝ v ξ) • (E i).indicator (fun _ => az i z) v := by
      ext v; rw [Finset.smul_sum]
    rw [hsmul, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      congr 1
      ext v
      by_cases hv : v ∈ E i
      · simp [hv, Circle.smul_def]; ring
      · simp [hv]
    · intro i _
      have hint : Integrable ((E i).indicator (fun _ => az i z)) volume :=
        (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i)
      exact (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (Space n))
        Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) ξ).2 hint
  -- Helper: Three-lines for a fixed bounded measurable g (used for q = 1 and q = ⊤)
  have hfixed_g : ∀ (g : Space n → ℂ), Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      ∀ (A₀ A₁ : ℝ), 0 ≤ A₀ → 0 ≤ A₁ →
        (∀ z : ℂ, z.re = 0 → ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ ≤ A₀) →
        (∀ z : ℂ, z.re = 1 → ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ ≤ A₁) →
        ‖∫ ξ, 𝓕 f ξ * g ξ ∂μ‖ ≤ A₀ ^ (1 - θ) * A₁ ^ θ :=
    fun g hg_meas hg_bdd A₀ A₁ _ _ hb0 hb1 =>
      three_lines_fixed_g hα₀_pos hα₁_pos hθ0 hθ1 hE_meas hE_fin a ha_ne g hg_meas hg_bdd A₀ A₁ hb0 hb1
  -- Split into three clean cases: q = 1, q = ⊤, and 1 < q < ⊤
  by_cases hq_eq1 : q = 1
  · -- Case 1: q = 1 forces q₀ = 1 and q₁ = 1
    subst hq_eq1
    have hγθ_eq1 : γθ = 1 := by
      have : ENNReal.ofReal γθ = ENNReal.ofReal 1 := by simpa [← hq_inv_eq]
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one).mp this
    have hγ₀_eq1 : γ₀ = 1 := by
      by_contra hne
      have hlt : γ₀ < 1 := lt_of_le_of_ne hγ₀_le1 hne
      have h1 : (1 - θ) * γ₀ < (1 - θ) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
      have h2 : θ * γ₁ ≤ θ * 1 := mul_le_mul_of_nonneg_left hγ₁_le1 hθ0.le
      dsimp [γθ] at hγθ_eq1; linarith
    have hγ₁_eq1 : γ₁ = 1 := by
      by_contra hne
      have hlt : γ₁ < 1 := lt_of_le_of_ne hγ₁_le1 hne
      have h1 : (1 - θ) * γ₀ ≤ (1 - θ) * 1 := mul_le_mul_of_nonneg_left hγ₀_le1 (by linarith)
      have h2 : θ * γ₁ < θ * 1 := mul_lt_mul_of_pos_left hlt hθ0
      dsimp [γθ] at hγθ_eq1; linarith
    have hq₀_eq1 : q₀ = 1 := by
      have h0 : q₀⁻¹ = 1 := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₀1).ne')]
        change ENNReal.ofReal γ₀ = 1
        rw [hγ₀_eq1, ENNReal.ofReal_one]
      rw [← inv_inv q₀, h0, inv_one]
    have hq₁_eq1 : q₁ = 1 := by
      have h1 : q₁⁻¹ = 1 := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₁1).ne')]
        change ENNReal.ofReal γ₁ = 1
        rw [hγ₁_eq1, ENNReal.ofReal_one]
      rw [← inv_inv q₁, h1, inv_one]
    subst hq₀_eq1; subst hq₁_eq1
    let g : Space n → ℂ := fun ξ => if 𝓕 f ξ = 0 then 0 else (𝓕 f ξ)⁻¹ * (‖𝓕 f ξ‖ : ℂ)
    have hf_int : Integrable f volume :=
      integrable_finset_sum Finset.univ fun i _ =>
        (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i)
    have hFf_cont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hf_int
    have hg_meas : Measurable g := by
      refine Measurable.ite (measurableSet_eq_fun hFf_cont.measurable measurable_const)
        measurable_const (hFf_cont.measurable.inv.mul (Complex.continuous_ofReal.measurable.comp hFf_cont.measurable.norm))
    have hg_bdd : ∀ ξ, ‖g ξ‖ ≤ 1 := by
      intro ξ
      dsimp [g]
      split_ifs with h0
      · simp
      · have hp : 0 < ‖𝓕 f ξ‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    have hres := hfixed_g g hg_meas ⟨1, hg_bdd⟩ C₀ C₁ hC₀pos.le hC₁pos.le
      (fun z hz => by
        have hbound := restrictionEstimate_on_finite_sum hp₀1 hp₀top le_rfl hfin hC₀pos hC₀ hE_meas hE_fin (fun i => az i z)
        rw [hfz_norm_0 z hz, mul_one] at hbound
        have hcont : Continuous (𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x)) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ))
            (integrable_finset_sum Finset.univ fun i _ =>
              (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
        have hholder := enorm_integral_mul_le_eLpNorm (ν := μ) (q := 1) (q' := ⊤)
          hcont.aestronglyMeasurable hg_meas.aestronglyMeasurable le_rfl (Or.inl ⟨rfl, rfl⟩)
        have hg_top : eLpNorm g ⊤ μ ≤ 1 := by
          rw [eLpNorm_exponent_top]
          refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun ξ => ?_)
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hg_bdd ξ)
        have hle : ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ₑ ≤ ENNReal.ofReal C₀ := by
          calc _ ≤ eLpNorm _ 1 μ * eLpNorm g ⊤ μ := hholder
            _ ≤ ENNReal.ofReal C₀ * 1 := mul_le_mul' hbound hg_top
            _ = ENNReal.ofReal C₀ := mul_one _
        rw [← ofReal_norm] at hle
        exact (ENNReal.ofReal_le_ofReal_iff hC₀pos.le).mp hle)
      (fun z hz => by
        have hbound := restrictionEstimate_on_finite_sum hp₁1 hp₁top le_rfl hfin hC₁pos hC₁ hE_meas hE_fin (fun i => az i z)
        rw [hfz_norm_1 z hz, mul_one] at hbound
        have hcont : Continuous (𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x)) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ))
            (integrable_finset_sum Finset.univ fun i _ =>
              (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
        have hholder := enorm_integral_mul_le_eLpNorm (ν := μ) (q := 1) (q' := ⊤)
          hcont.aestronglyMeasurable hg_meas.aestronglyMeasurable le_rfl (Or.inl ⟨rfl, rfl⟩)
        have hg_top : eLpNorm g ⊤ μ ≤ 1 := by
          rw [eLpNorm_exponent_top]
          refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun ξ => ?_)
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hg_bdd ξ)
        have hle : ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ₑ ≤ ENNReal.ofReal C₁ := by
          calc _ ≤ eLpNorm _ 1 μ * eLpNorm g ⊤ μ := hholder
            _ ≤ ENNReal.ofReal C₁ * 1 := mul_le_mul' hbound hg_top
            _ = ENNReal.ofReal C₁ := mul_one _
        rw [← ofReal_norm] at hle
        exact (ENNReal.ofReal_le_ofReal_iff hC₁pos.le).mp hle)
    have hprod_eq : ∀ ξ, 𝓕 f ξ * g ξ = (‖𝓕 f ξ‖ : ℂ) := by
      intro ξ
      dsimp [g]
      split_ifs with h0
      · simp [h0]
      · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    simp_rw [hprod_eq] at hres
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hres
    have hFf_int : Integrable (𝓕 f) μ := by
      refine Integrable.of_bound hFf_cont.aestronglyMeasurable (∫ x, ‖f x‖)
        (Filter.Eventually.of_forall fun ξ =>
          VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ (Space n)) f ξ)
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hFf_int]
    exact ENNReal.ofReal_le_ofReal hres
  by_cases hq_eq_top : q = ⊤
  · -- Case 2: q = ⊤ forces q₀ = ⊤ and q₁ = ⊤
    subst hq_eq_top
    have hγθ_eq0 : γθ = 0 := by
      have : ENNReal.ofReal γθ = ENNReal.ofReal 0 := by simpa [← hq_inv_eq]
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) le_rfl).mp this
    have hγ₀_eq0 : γ₀ = 0 := by
      by_contra hne
      have hpos : 0 < γ₀ := lt_of_le_of_ne hγ₀_nonneg (Ne.symm hne)
      have h1 : 0 < (1 - θ) * γ₀ := mul_pos (by linarith) hpos
      have h2 : 0 ≤ θ * γ₁ := mul_nonneg hθ0.le hγ₁_nonneg
      dsimp [γθ] at hγθ_eq0; linarith
    have hγ₁_eq0 : γ₁ = 0 := by
      by_contra hne
      have hpos : 0 < γ₁ := lt_of_le_of_ne hγ₁_nonneg (Ne.symm hne)
      have h1 : 0 ≤ (1 - θ) * γ₀ := mul_nonneg (by linarith) hγ₀_nonneg
      have h2 : 0 < θ * γ₁ := mul_pos hθ0 hpos
      dsimp [γθ] at hγθ_eq0; linarith
    have hq₀_top : q₀ = ⊤ := by
      have h0 : q₀⁻¹ = 0 := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₀1).ne')]
        change ENNReal.ofReal γ₀ = 0
        rw [hγ₀_eq0, ENNReal.ofReal_zero]
      exact ENNReal.inv_eq_zero.mp h0
    have hq₁_top : q₁ = ⊤ := by
      have h1 : q₁⁻¹ = 0 := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq₁1).ne')]
        change ENNReal.ofReal γ₁ = 0
        rw [hγ₁_eq0, ENNReal.ofReal_zero]
      exact ENNReal.inv_eq_zero.mp h1
    subst hq₀_top; subst hq₁_top
    have hf_int : Integrable f volume :=
      integrable_finset_sum Finset.univ fun i _ =>
        (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i)
    have hFf_cont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hf_int
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    have hae_eps : ∀ k : ℕ, ∀ᵐ ξ ∂μ, ‖𝓕 f ξ‖ ≤ M + 1 / ((k : ℝ) + 1) := by
      intro k
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      let A : Set (Space n) := {ξ | M + ε < ‖𝓕 f ξ‖}
      have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hFf_cont.measurable.norm
      let g : Space n → ℂ := fun ξ =>
        if ξ ∈ A then (if 𝓕 f ξ = 0 then 0 else (𝓕 f ξ)⁻¹ * (‖𝓕 f ξ‖ : ℂ)) else 0
      have hg_meas : Measurable g := by
        refine Measurable.ite hA_meas ?_ measurable_const
        exact Measurable.ite (measurableSet_eq_fun hFf_cont.measurable measurable_const)
          measurable_const (hFf_cont.measurable.inv.mul (Complex.continuous_ofReal.measurable.comp hFf_cont.measurable.norm))
      have hg_bdd : ∀ ξ, ‖g ξ‖ ≤ 1 := by
        intro ξ
        dsimp [g]
        split_ifs with h1 h2
        · simp
        · have hp : 0 < ‖𝓕 f ξ‖ := norm_pos_iff.mpr h2
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
        · simp
      have hg_L1 : eLpNorm g 1 μ ≤ μ A := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        calc ∫⁻ ξ, ‖g ξ‖ₑ ∂μ
            ≤ ∫⁻ ξ, A.indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂μ := by
              refine lintegral_mono fun ξ => ?_
              by_cases hξ : ξ ∈ A
              · rw [Set.indicator_of_mem hξ, ← ofReal_norm, ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (hg_bdd ξ)
              · simp [g, hξ]
          _ = μ A := by rw [lintegral_indicator_const hA_meas, one_mul]
      have hμA_fin : μ A ≠ ⊤ := measure_ne_top μ A
      have hres := hfixed_g g hg_meas ⟨1, hg_bdd⟩ (C₀ * (μ A).toReal) (C₁ * (μ A).toReal)
        (by positivity) (by positivity)
        (fun z hz => by
          have hbound := restrictionEstimate_on_finite_sum hp₀1 hp₀top le_top hfin hC₀pos hC₀ hE_meas hE_fin (fun i => az i z)
          rw [hfz_norm_0 z hz, mul_one] at hbound
          have hcont : Continuous (𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x)) :=
            VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ))
              (integrable_finset_sum Finset.univ fun i _ =>
                (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
          have hholder := enorm_integral_mul_le_eLpNorm (ν := μ) (q := ⊤) (q' := 1)
            hcont.aestronglyMeasurable hg_meas.aestronglyMeasurable le_top (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hle : ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ₑ ≤
              ENNReal.ofReal (C₀ * (μ A).toReal) := by
            calc _ ≤ eLpNorm _ ⊤ μ * eLpNorm g 1 μ := hholder
              _ ≤ ENNReal.ofReal C₀ * μ A := mul_le_mul' hbound hg_L1
              _ = ENNReal.ofReal (C₀ * (μ A).toReal) := by
                  rw [ENNReal.ofReal_mul hC₀pos.le, ENNReal.ofReal_toReal hμA_fin]
          rw [← ofReal_norm] at hle
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle)
        (fun z hz => by
          have hbound := restrictionEstimate_on_finite_sum hp₁1 hp₁top le_top hfin hC₁pos hC₁ hE_meas hE_fin (fun i => az i z)
          rw [hfz_norm_1 z hz, mul_one] at hbound
          have hcont : Continuous (𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x)) :=
            VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ))
              (integrable_finset_sum Finset.univ fun i _ =>
                (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i))
          have hholder := enorm_integral_mul_le_eLpNorm (ν := μ) (q := ⊤) (q' := 1)
            hcont.aestronglyMeasurable hg_meas.aestronglyMeasurable le_top (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hle : ‖∫ ξ, 𝓕 (fun x => ∑ i : ι, (E i).indicator (fun _ => az i z) x) ξ * g ξ ∂μ‖ₑ ≤
              ENNReal.ofReal (C₁ * (μ A).toReal) := by
            calc _ ≤ eLpNorm _ ⊤ μ * eLpNorm g 1 μ := hholder
              _ ≤ ENNReal.ofReal C₁ * μ A := mul_le_mul' hbound hg_L1
              _ = ENNReal.ofReal (C₁ * (μ A).toReal) := by
                  rw [ENNReal.ofReal_mul hC₁pos.le, ENNReal.ofReal_toReal hμA_fin]
          rw [← ofReal_norm] at hle
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle)
      have hRHS_eq : (C₀ * (μ A).toReal) ^ (1 - θ) * (C₁ * (μ A).toReal) ^ θ = M * (μ A).toReal := by
        rw [Real.mul_rpow hC₀pos.le ENNReal.toReal_nonneg,
            Real.mul_rpow hC₁pos.le ENNReal.toReal_nonneg]
        by_cases h0 : (μ A).toReal = 0
        · simp [h0, Real.zero_rpow (by linarith : 1 - θ ≠ 0), Real.zero_rpow hθ0.ne']
        · have hpos : 0 < (μ A).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
          calc C₀ ^ (1 - θ) * (μ A).toReal ^ (1 - θ) * (C₁ ^ θ * (μ A).toReal ^ θ)
              = M * ((μ A).toReal ^ (1 - θ) * (μ A).toReal ^ θ) := by dsimp [M]; ring
            _ = M * (μ A).toReal := by rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      have hprod_eq : ∀ ξ, 𝓕 f ξ * g ξ = ((A.indicator (fun ξ => ‖𝓕 f ξ‖) ξ : ℝ) : ℂ) := by
        intro ξ
        dsimp [g]
        by_cases hξ : ξ ∈ A
        · rw [if_pos hξ, Set.indicator_of_mem hξ]
          split_ifs with h0
          · simp [h0]
          · rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        · simp [hξ]
      simp_rw [hprod_eq] at hres
      rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun ξ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)] at hres
      have hFf_int : Integrable (fun ξ => ‖𝓕 f ξ‖) μ :=
        (Integrable.of_bound hFf_cont.aestronglyMeasurable (∫ x, ‖f x‖)
          (Filter.Eventually.of_forall fun ξ =>
            VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ (Space n)) f ξ)).norm
      have hlow : (M + ε) * (μ A).toReal ≤ ∫ ξ, A.indicator (fun ξ => ‖𝓕 f ξ‖) ξ ∂μ := by
        have hconst : ∫ ξ, A.indicator (fun _ => M + ε) ξ ∂μ = (M + ε) * (μ A).toReal := by
          rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm]; rfl
        rw [← hconst]
        refine integral_mono ((integrableOn_const hμA_fin).integrable_indicator hA_meas)
          (hFf_int.indicator hA_meas) (fun ξ => ?_)
        by_cases hξ : ξ ∈ A
        · simp only [Set.indicator_of_mem hξ]; exact (hξ : M + ε < ‖𝓕 f ξ‖).le
        · simp [hξ]
      have hμA_zero : μ A = 0 := by
        have htoReal : (μ A).toReal = 0 := by
          by_contra hne
          have hpos : 0 < (μ A).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
          have hlt : M * (μ A).toReal < (M + ε) * (μ A).toReal := mul_lt_mul_of_pos_right (by linarith) hpos
          linarith
        exact (ENNReal.toReal_eq_zero_iff (μ A)).mp htoReal |>.resolve_right hμA_fin
      rw [ae_iff]
      convert hμA_zero using 2
      ext ξ
      simp [A, ε]
    filter_upwards [ae_all_iff.mpr hae_eps] with ξ hξ
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    by_contra hgt
    push Not at hgt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have h1 := hξ k
    linarith
  · -- Case 3: 1 < q < ⊤
    have hγθ_pos : 0 < γθ := by
      by_contra hle
      push Not at hle
      have h0 : γθ = 0 := le_antisymm hle (by positivity)
      have hqinv0 : q⁻¹ = 0 := by rw [hq_inv_eq, h0, ENNReal.ofReal_zero]
      exact hq_eq_top (ENNReal.inv_eq_zero.mp hqinv0)
    have hγθ_lt1 : γθ < 1 := by
      by_contra hge
      push Not at hge
      have hle1 : γθ ≤ 1 := by
        have h1 : (1 - θ) * γ₀ ≤ (1 - θ) * 1 := mul_le_mul_of_nonneg_left hγ₀_le1 (by linarith)
        have h2 : θ * γ₁ ≤ θ * 1 := mul_le_mul_of_nonneg_left hγ₁_le1 hθ0.le
        dsimp [γθ]; linarith
      have h1 : γθ = 1 := le_antisymm hle1 hge
      have hqinv1 : q⁻¹ = 1 := by rw [hq_inv_eq, h1, ENNReal.ofReal_one]
      exact hq_eq1 (by rw [← inv_inv q, hqinv1, inv_one])
    have hβθ_pos : 0 < βθ := by dsimp [βθ]; linarith
    have hβθ_lt1 : βθ < 1 := by dsimp [βθ]; linarith
    have hq_eq_ofReal : q = ENNReal.ofReal γθ⁻¹ := by
      rw [← inv_inv q, hq_inv_eq, ENNReal.ofReal_inv_of_pos hγθ_pos]
    have hq_toReal : q.toReal = γθ⁻¹ := by
      rw [hq_eq_ofReal, ENNReal.toReal_ofReal (by positivity)]
    have hq_gt1 : 1 < q := by
      rw [hq_eq_ofReal, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (one_lt_inv₀ hγθ_pos |>.mpr hγθ_lt1)
    have hq_lt_top : q < ⊤ := by rw [hq_eq_ofReal]; exact ENNReal.ofReal_lt_top
    let q' : ℝ≥0∞ := ENNReal.ofReal βθ⁻¹
    have hq'_toReal : q'.toReal = βθ⁻¹ := ENNReal.toReal_ofReal (by positivity)
    have hq'_gt1 : 1 < q' := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (one_lt_inv₀ hβθ_pos |>.mpr hβθ_lt1)
    have hq'_lt_top : q' < ⊤ := ENNReal.ofReal_lt_top
    have hq'_1 : 1 ≤ q' := hq'_gt1.le
    -- Step 3a: Bilinear Three-Lines via simple_bilin_interp_qmid_bilin
    have hbilin : ∀ {κ : Type} [Fintype κ] {F : κ → Set (Space n)},
        (∀ j, MeasurableSet (F j)) → Pairwise (Disjoint on F) →
        ∀ (b : κ → ℂ), (∀ j, b j ≠ 0) →
          eLpNorm (fun ξ => ∑ j : κ, (F j).indicator (fun _ => b j) ξ) q' μ = 1 →
          ‖∫ ξ, 𝓕 f ξ * (∑ j : κ, (F j).indicator (fun _ => b j) ξ) ∂μ‖ ≤ M :=
      fun hF_meas hF_disj b hb_ne hg_norm =>
        simple_bilin_interp_qmid_bilin hfin hp₀1 hp₀top hq₀1 hp₁1 hp₁top hq₁1 hθ0 hθ1
          rfl rfl rfl hαθ_pos hp1 hptop hp_toReal rfl rfl hβ_interp hβ₀_nonneg hβ₁_nonneg hβθ_pos
          hq'_1 hq'_lt_top hq'_toReal hC₀pos hC₁pos hC₀ hC₁ hE_meas hE_fin hE_disj a ha_ne hf_norm
          hF_meas hF_disj b hb_ne hg_norm
    have hf_int : Integrable f volume :=
      integrable_finset_sum Finset.univ fun i _ =>
        (integrableOn_const (hE_fin i).ne).integrable_indicator (hE_meas i)
    have hFf_cont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) hf_int
    have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ =>
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ (Space n)) f ξ
    have hconj : q.toReal.HolderConjugate q'.toReal := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [hq_toReal]; exact one_lt_inv₀ hγθ_pos |>.mpr hγθ_lt1, ?_⟩
      rw [hq_toReal, hq'_toReal, inv_inv, inv_inv]
      dsimp [βθ]; ring
    exact eLpNorm_le_of_simpleFunc_duality hFf_cont (integral_nonneg fun _ => norm_nonneg _) hFf_bdd
      hq_gt1 hq_lt_top hq'_gt1 hq'_lt_top hconj hM_pos hbilin

private lemma riesz_thorin_h3 : OMA.R_mo_294500_R1_H4_R1.H3 := by
  intro n hn S hS p₀ q₀ p₁ q₁ p q hp₀1 hp₀top hq₀1 hp₁1 hp₁top hq₁1 θ hθ0 hθ1 hp_eq hq_eq hrest₀ hrest₁
  have hfin : Measure.hausdorffMeasure ((n : ℝ) - 1) S < ⊤ :=
    hausdorffMeasure_curvedHypersurface_lt_top hn hS
  let μ : Measure (Space n) := (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S
  have hμ_univ : μ Set.univ < ⊤ := by simpa [μ] using hfin
  rcases hrest₀ with ⟨C₀, hC₀pos, hC₀⟩
  rcases hrest₁ with ⟨C₁, hC₁pos, hC₁⟩
  let M : ℝ := C₀ ^ (1 - θ) * C₁ ^ θ
  have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hC₀pos _) (Real.rpow_pos_of_pos hC₁pos _)
  -- Establish 1 ≤ p < ⊤ and 1 ≤ q
  have hp₀0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀1).ne'
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁1).ne'
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀0 hp₀top.ne
  have hp₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos hp₁0 hp₁top.ne
  have hp₀_ge1 : 1 ≤ p₀.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp₀top.ne hp₀1
  have hp₁_ge1 : 1 ≤ p₁.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp₁top.ne hp₁1
  let αθ : ℝ := (1 - θ) * (p₀.toReal)⁻¹ + θ * (p₁.toReal)⁻¹
  have hαθ_pos : 0 < αθ := add_pos (mul_pos (by linarith) (inv_pos.mpr hp₀_pos))
    (mul_pos hθ0 (inv_pos.mpr hp₁_pos))
  have hαθ_le1 : αθ ≤ 1 := by
    have h0 : (1 - θ) * (p₀.toReal)⁻¹ ≤ (1 - θ) * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hp₀_ge1) (by linarith)
    have h1 : θ * (p₁.toReal)⁻¹ ≤ θ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hp₁_ge1) hθ0.le
    dsimp [αθ]; linarith
  have hp_eq_ofReal : p = ENNReal.ofReal αθ⁻¹ := by
    have hinv : p⁻¹ = ENNReal.ofReal αθ := by
      rw [hp_eq]
      have h0 : p₀⁻¹ = ENNReal.ofReal (p₀.toReal)⁻¹ := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp₀0), ENNReal.toReal_inv]
      have h1 : p₁⁻¹ = ENNReal.ofReal (p₁.toReal)⁻¹ := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp₁0), ENNReal.toReal_inv]
      rw [h0, h1, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hθ0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← inv_inv p, hinv, ENNReal.ofReal_inv_of_pos hαθ_pos]
  have hp1 : 1 ≤ p := by
    rw [hp_eq_ofReal, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_inv₀ hαθ_pos |>.mpr hαθ_le1)
  have hptop : p < ⊤ := by rw [hp_eq_ofReal]; exact ENNReal.ofReal_lt_top
  have hq1 : 1 ≤ q := by
    have hq_inv_le1 : q⁻¹ ≤ 1 := by
      rw [hq_eq]
      calc ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹
          ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 := by
            gcongr
            · exact ENNReal.inv_le_one.mpr hq₀1
            · exact ENNReal.inv_le_one.mpr hq₁1
        _ = 1 := by
            rw [mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hθ0.le, sub_add_cancel, ENNReal.ofReal_one]
    exact ENNReal.inv_le_one.mp hq_inv_le1
  -- Now prove RestrictionEstimate p q S with constant M
  refine ⟨M, hM_pos, fun f => ?_⟩
  classical
  -- Step 1: Bound holds for every SimpleFunc s with finite-measure support
  have hsf_bound : ∀ s : SimpleFunc (Space n) ℂ,
      (∀ c ∈ s.range.erase 0, volume (s ⁻¹' {c}) < ⊤) →
      eLpNorm (𝓕 (s : Space n → ℂ)) q μ ≤ ENNReal.ofReal M * eLpNorm (s : Space n → ℂ) p volume := by
    intro s hs_fin
    let t : Finset ℂ := s.range.erase 0
    let E : {c // c ∈ t} → Set (Space n) := fun c => s ⁻¹' {c.1}
    have hE_meas : ∀ c, MeasurableSet (E c) := fun c => s.measurableSet_preimage {c.1}
    have hE_fin : ∀ c, volume (E c) < ⊤ := fun c => hs_fin c.1 c.2
    have hE_disj : Pairwise (Disjoint on E) := by
      intro c₁ c₂ hne
      change Disjoint (E c₁) (E c₂)
      rw [Set.disjoint_left]
      intro x h1 h2
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hs_eq : (s : Space n → ℂ) = fun x => ∑ c : {c // c ∈ t}, (E c).indicator (fun _ => c.1) x := by
      ext x
      by_cases h0 : s x = 0
      · rw [h0]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        apply Set.indicator_of_notMem
        intro hmem
        exact (Finset.mem_erase.mp c.2).1 (hmem.symm.trans h0)
      · have hmem : s x ∈ t := Finset.mem_erase.mpr ⟨h0, s.mem_range_self x⟩
        rw [Finset.sum_eq_single ⟨s x, hmem⟩]
        · simp [E]
        · intro c _ hne
          apply Set.indicator_of_notMem
          intro hmem'
          exact hne (Subtype.ext hmem'.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
    by_cases hsn0 : eLpNorm (s : Space n → ℂ) p volume = 0
    · have hsae : (s : Space n → ℂ) =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff s.aestronglyMeasurable (zero_lt_one.trans_le hp1).ne').mp hsn0
      have hFs0 : 𝓕 (s : Space n → ℂ) = 0 := by
        ext ξ
        rw [Real.fourier_congr_ae hsae ξ]
        simp [Real.fourier_eq]
      simp [hFs0]
    · have hsn_lt : eLpNorm (s : Space n → ℂ) p volume < ⊤ := by
        rw [hs_eq, eLpNorm_disjoint_sum (ν := volume) hE_meas hE_disj (fun c => c.1) hp1 hptop]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (ENNReal.sum_lt_top.mpr fun c _ =>
            ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg enorm_ne_top)
              (hE_fin c)).ne
      let N : ℝ := (eLpNorm (s : Space n → ℂ) p volume).toReal
      have hN_pos : 0 < N := ENNReal.toReal_pos hsn0 hsn_lt.ne
      let a : {c // c ∈ t} → ℂ := fun c => c.1 / (N : ℂ)
      have ha_ne : ∀ c, a c ≠ 0 := fun c =>
        div_ne_zero (Finset.mem_erase.mp c.2).1 (Complex.ofReal_ne_zero.mpr hN_pos.ne')
      have hscaled_eq : (fun x => ∑ c : {c // c ∈ t}, (E c).indicator (fun _ => a c) x) =
          ((N⁻¹ : ℝ) : ℂ) • (s : Space n → ℂ) := by
        ext x
        simp only [Pi.smul_apply]
        rw [hs_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hx : x ∈ E c
        · simp [hx, a, div_eq_inv_mul]
        · simp [hx]
      have hscaled_norm : eLpNorm (fun x => ∑ c : {c // c ∈ t}, (E c).indicator (fun _ => a c) x) p volume = 1 := by
        rw [hscaled_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hN_pos), ← ENNReal.ofReal_toReal hsn_lt.ne,
            ← ENNReal.ofReal_mul (inv_pos.mpr hN_pos).le, inv_mul_cancel₀ hN_pos.ne', ENNReal.ofReal_one]
      have hres := simple_bilin_interp hfin hp₀1 hp₀top hq₀1 hp₁1 hp₁top hq₁1
        hθ0 hθ1 hp_eq hq_eq hC₀pos hC₁pos hC₀ hC₁ hE_meas hE_fin hE_disj a ha_ne hscaled_norm
      dsimp only at hres
      rw [hscaled_eq] at hres
      have hF_scale : 𝓕 (((N⁻¹ : ℝ) : ℂ) • (s : Space n → ℂ)) =
          ((N⁻¹ : ℝ) : ℂ) • 𝓕 (s : Space n → ℂ) := by
        ext ξ
        simp only [Pi.smul_apply, Real.fourier_eq]
        rw [← integral_smul]
        congr 1; ext x; rw [smul_comm]
      rw [hF_scale, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hN_pos)] at hres
      have hmul : ENNReal.ofReal N * (ENNReal.ofReal N⁻¹ * eLpNorm (𝓕 (s : Space n → ℂ)) q μ) ≤
          ENNReal.ofReal N * ENNReal.ofReal M := by
        gcongr
      rw [← mul_assoc, ← ENNReal.ofReal_mul hN_pos.le, mul_inv_cancel₀ hN_pos.ne',
          ENNReal.ofReal_one, one_mul, mul_comm, ENNReal.ofReal_toReal hsn_lt.ne] at hmul
      exact hmul
  -- Step 2: Approximate f : SchwartzMap by SimpleFunc.approxOn and pass to the limit
  let sk : ℕ → SimpleFunc (Space n) ℂ :=
    SimpleFunc.approxOn (f : Space n → ℂ) f.continuous.measurable Set.univ 0 (Set.mem_univ 0)
  have hsk_fin : ∀ k, ∀ c ∈ (sk k).range.erase 0, volume ((sk k) ⁻¹' {c}) < ⊤ := by
    intro k c hc
    have hc_ne : c ≠ 0 := (Finset.mem_erase.mp hc).1
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    have hsk_le : ∀ x, ‖sk k x‖ ≤ 2 * ‖f x‖ := fun x => by
      have := SimpleFunc.norm_approxOn_zero_le f.continuous.measurable (Set.mem_univ (0 : ℂ)) x k
      linarith
    have hsk_int : Integrable (sk k) volume :=
      Integrable.mono' (f.integrable.norm.const_mul 2) (sk k).aestronglyMeasurable
        (Filter.Eventually.of_forall hsk_le)
    have hle : ENNReal.ofReal ‖c‖ * volume ((sk k) ⁻¹' {c}) ≤ ∫⁻ x, ‖sk k x‖ₑ ∂volume := by
      rw [← lintegral_indicator_const ((sk k).measurableSet_preimage {c})]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ (sk k) ⁻¹' {c}
      · simp only [Set.indicator_of_mem hx, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
        rw [hx, ofReal_norm]
      · simp [hx]
    have hlt : ∫⁻ x, ‖sk k x‖ₑ ∂volume < ⊤ := hsk_int.hasFiniteIntegral
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hle
    exact hlt.ne (top_unique hle)
  have hsk_tendsto_1 : Filter.Tendsto (fun k => eLpNorm (⇑(sk k) - (f : Space n → ℂ)) 1 volume) Filter.atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm f.continuous.measurable (Set.mem_univ (0 : ℂ))
      ENNReal.one_ne_top (by simp)
      (by simpa [sub_zero] using (memLp_one_iff_integrable.mpr f.integrable).eLpNorm_lt_top)
  have hsk_tendsto_p : Filter.Tendsto (fun k => eLpNorm (⇑(sk k) - (f : Space n → ℂ)) p volume) Filter.atTop (𝓝 0) :=
    SimpleFunc.tendsto_approxOn_Lp_eLpNorm f.continuous.measurable (Set.mem_univ (0 : ℂ))
      hptop.ne (by simp)
      (by simpa [sub_zero] using (f.memLp p volume).eLpNorm_lt_top)
  have hFf_cont : Continuous (𝓕 (f : Space n → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) f.integrable
  have hμ_factor_lt : (if q = ⊤ then (1 : ℝ≥0∞) else (μ Set.univ) ^ (1 / q.toReal)) < ⊤ := by
    split_ifs with hqt
    · exact ENNReal.one_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_univ.ne
  let Kμ : ℝ := (if q = ⊤ then (1 : ℝ≥0∞) else (μ Set.univ) ^ (1 / q.toReal)).toReal + 1
  have hKμ_pos : 0 < Kμ := by positivity
  suffices hε : ∀ ε : ℝ, 0 < ε →
      eLpNorm (𝓕 (f : Space n → ℂ)) q μ ≤ ENNReal.ofReal M * eLpNorm (f : Space n → ℂ) p volume + ENNReal.ofReal ε by
    by_contra hlt
    push Not at hlt
    have hRHS_ne_top : ENNReal.ofReal M * eLpNorm (f : Space n → ℂ) p volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp p volume).eLpNorm_ne_top
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧
        ENNReal.ofReal M * eLpNorm (f : Space n → ℂ) p volume + ENNReal.ofReal δ < eLpNorm (𝓕 (f : Space n → ℂ)) q μ := by
      rcases eq_or_ne (eLpNorm (𝓕 (f : Space n → ℂ)) q μ) ⊤ with htop | hne
      · refine ⟨1, zero_lt_one, ?_⟩
        rw [htop]
        exact ENNReal.add_lt_top.mpr ⟨hRHS_ne_top.lt_top, ENNReal.ofReal_lt_top⟩
      · have hdiff := ENNReal.toReal_strict_mono hne hlt
        let δ := ((eLpNorm (𝓕 (f : Space n → ℂ)) q μ).toReal - (ENNReal.ofReal M * eLpNorm (f : Space n → ℂ) p volume).toReal) / 2
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        refine ⟨δ, hδ_pos, ?_⟩
        rw [← ENNReal.ofReal_toReal hRHS_ne_top, ← ENNReal.ofReal_toReal hne,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg hδ_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := ENNReal.ofReal M * eLpNorm (f : Space n → ℂ) p volume)])).mpr (by dsimp [δ]; linarith)
    exact (not_le_of_gt hδ_lt) (hε δ hδ_pos)
  intro ε hε
  let η : ℝ := ε / (M + Kμ)
  have hη_pos : 0 < η := by positivity
  have hev1 : ∀ᶠ k in Filter.atTop, eLpNorm (⇑(sk k) - (f : Space n → ℂ)) 1 volume < ENNReal.ofReal η :=
    hsk_tendsto_1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))
  have hevp : ∀ᶠ k in Filter.atTop, eLpNorm (⇑(sk k) - (f : Space n → ℂ)) p volume < ENNReal.ofReal η :=
    hsk_tendsto_p.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))
  obtain ⟨k, hk1, hkp⟩ := (hev1.and hevp).exists
  have hsk_int : Integrable (sk k) volume :=
    Integrable.mono' (f.integrable.norm.const_mul 2) (sk k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        have := SimpleFunc.norm_approxOn_zero_le f.continuous.measurable (Set.mem_univ (0 : ℂ)) x k
        linarith)
  have hFsk_cont : Continuous (𝓕 (sk k : Space n → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hsk_int
  have hF_unif : ∀ ξ : Space n, ‖𝓕 (f : Space n → ℂ) ξ - 𝓕 (sk k : Space n → ℂ) ξ‖ ≤ η := by
    intro ξ
    have hsub_F : 𝓕 (f : Space n → ℂ) ξ - 𝓕 (sk k : Space n → ℂ) ξ = 𝓕 ((f : Space n → ℂ) - ⇑(sk k)) ξ := by
      have hf_conv : Integrable (fun v : Space n => Real.fourierChar (-inner ℝ v ξ) • (f : Space n → ℂ) v) volume :=
        (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (Space n)) Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) ξ).2 f.integrable
      have hsk_conv : Integrable (fun v : Space n => Real.fourierChar (-inner ℝ v ξ) • (sk k : Space n → ℂ) v) volume :=
        (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (Space n)) Real.continuous_fourierChar
          (continuous_inner (𝕜 := ℝ)) ξ).2 hsk_int
      rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub hf_conv hsk_conv]
      congr 1; ext x; simp [smul_sub]
    rw [hsub_F]
    have hle := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ (Space n)) ((f : Space n → ℂ) - ⇑(sk k)) ξ
    have hint : Integrable ((f : Space n → ℂ) - ⇑(sk k)) volume := f.integrable.sub hsk_int
    have hnorm_eq : ENNReal.ofReal (∫ x, ‖((f : Space n → ℂ) - ⇑(sk k)) x‖) =
        eLpNorm (⇑(sk k) - (f : Space n → ℂ)) 1 volume := by
      rw [eLpNorm_sub_comm, eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm hint]
    have hle_int : ∫ x, ‖((f : Space n → ℂ) - ⇑(sk k)) x‖ ≤ η :=
      (ENNReal.ofReal_le_ofReal_iff hη_pos.le).mp (hnorm_eq.symm ▸ hk1.le)
    exact hle.trans hle_int
  have hFdiff_q : eLpNorm (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ)) q μ ≤ ENNReal.ofReal (η * Kμ) := by
    have htop_bound : eLpNorm (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ)) ⊤ μ ≤ ENNReal.ofReal η := by
      rw [eLpNorm_exponent_top]
      refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun ξ => ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hF_unif ξ)
    rcases eq_or_ne q ⊤ with rfl | hq_ne_top
    · calc eLpNorm (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ)) ⊤ μ
          ≤ ENNReal.ofReal η := htop_bound
        _ ≤ ENNReal.ofReal (η * Kμ) := by
            apply ENNReal.ofReal_le_ofReal
            have hK1 : 1 ≤ Kμ := by dsimp [Kμ]; linarith [ENNReal.toReal_nonneg (a := (1 : ℝ≥0∞))]
            exact le_mul_of_one_le_right hη_pos.le hK1
    · have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := q) (q := ⊤)
        le_top (hFf_cont.sub hFsk_cont).aestronglyMeasurable
      simp only [ENNReal.toReal_top, div_zero, sub_zero] at hmono
      have hpow_le : (μ Set.univ) ^ (1 / q.toReal) ≤ ENNReal.ofReal Kμ := by
        have hlt : (μ Set.univ) ^ (1 / q.toReal) < ⊤ :=
          ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_univ.ne
        rw [← ENNReal.ofReal_toReal hlt.ne]
        apply ENNReal.ofReal_le_ofReal
        dsimp [Kμ]; simp [hq_ne_top]
      calc eLpNorm (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ)) q μ
          ≤ eLpNorm (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ)) ⊤ μ * (μ Set.univ) ^ (1 / q.toReal) := hmono
        _ ≤ ENNReal.ofReal η * ENNReal.ofReal Kμ := mul_le_mul' htop_bound hpow_le
        _ = ENNReal.ofReal (η * Kμ) := (ENNReal.ofReal_mul hη_pos.le).symm
  have hsk_p_le : eLpNorm (sk k : Space n → ℂ) p volume ≤ eLpNorm (f : Space n → ℂ) p volume + ENNReal.ofReal η := by
    have hsplit : (sk k : Space n → ℂ) = (f : Space n → ℂ) + (⇑(sk k) - (f : Space n → ℂ)) := by ext x; simp
    calc eLpNorm (sk k : Space n → ℂ) p volume
        = eLpNorm ((f : Space n → ℂ) + (⇑(sk k) - (f : Space n → ℂ))) p volume := by rw [← hsplit]
      _ ≤ eLpNorm (f : Space n → ℂ) p volume + eLpNorm (⇑(sk k) - (f : Space n → ℂ)) p volume :=
          eLpNorm_add_le f.continuous.aestronglyMeasurable
            ((sk k).aestronglyMeasurable.sub f.continuous.aestronglyMeasurable) hp1
      _ ≤ eLpNorm (f : Space n → ℂ) p volume + ENNReal.ofReal η := by gcongr
  have hsplitF : 𝓕 (f : Space n → ℂ) = 𝓕 (sk k : Space n → ℂ) + (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ)) := by
    ext ξ; simp
  have herr_le : ENNReal.ofReal M * ENNReal.ofReal η + ENNReal.ofReal (η * Kμ) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_mul hM_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsimp : M * η + η * Kμ = ε := by
      dsimp [η]
      field_simp [(by positivity : M + Kμ ≠ 0)]
    linarith
  calc eLpNorm (𝓕 (f : Space n → ℂ)) q μ
      = eLpNorm (𝓕 (sk k : Space n → ℂ) + (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ))) q μ := by rw [← hsplitF]
    _ ≤ eLpNorm (𝓕 (sk k : Space n → ℂ)) q μ + eLpNorm (𝓕 (f : Space n → ℂ) - 𝓕 (sk k : Space n → ℂ)) q μ :=
        eLpNorm_add_le hFsk_cont.aestronglyMeasurable (hFf_cont.sub hFsk_cont).aestronglyMeasurable hq1
    _ ≤ ENNReal.ofReal M * eLpNorm (sk k : Space n → ℂ) p volume + ENNReal.ofReal (η * Kμ) :=
        add_le_add (hsf_bound (sk k) (hsk_fin k)) hFdiff_q
    _ ≤ ENNReal.ofReal M * (eLpNorm (f : Space n → ℂ) p volume + ENNReal.ofReal η) + ENNReal.ofReal (η * Kμ) := by
        gcongr
    _ = ENNReal.ofReal M * eLpNorm (f : Space n → ℂ) p volume +
          (ENNReal.ofReal M * ENNReal.ofReal η + ENNReal.ofReal (η * Kμ)) := by rw [mul_add, add_assoc]
    _ ≤ ENNReal.ofReal M * eLpNorm (f : Space n → ℂ) p volume + ENNReal.ofReal ε := by gcongr

end OMA.P_mo_294500_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1.H3 :=
  OMA.P_mo_294500_R1_H4_R1_H3.riesz_thorin_h3
