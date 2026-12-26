import OMAReductions.R_mo_283568_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H3_R1_H3

open OMA.S_mo_283568 Bundle Filter Topology Set Metric
open scoped Bundle ContDiff Manifold NNReal

/-! Section 1: Basic chart, matrix, trace, and 2D/3D linear algebra helpers -/

private lemma mfderiv_extChartAt_comp_symm (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma mfderiv_extChartAt_symm_comp (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private noncomputable def chartBasis (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  let e := extChartAt (𝓡 2) p
  let dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd := mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
  have hcomp1 : dFwd.comp dInv = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) :=
    mfderiv_extChartAt_comp_symm p hy
  have hcomp2 : dInv.comp dFwd = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) (e.symm y)) :=
    mfderiv_extChartAt_symm_comp p hy
  let equiv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (e.symm y) :=
    { toFun := dInv
      map_add' := map_add dInv
      map_smul' := map_smul dInv
      invFun := dFwd
      left_inv := fun v => congr_arg (fun f => f v) hcomp1
      right_inv := fun v => congr_arg (fun f => f v) hcomp2 }
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map equiv

private lemma endomInChart_eq_toMatrix
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    endomInChart B p y =
      LinearMap.toMatrix (chartBasis p hy) (chartBasis p hy)
        (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  ext k j
  simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, chartBasis,
    Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    basisVec2, ContinuousLinearMap.coe_coe]
  rfl

private lemma endomInChart_det_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).det =
      LinearMap.det (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, LinearMap.det_toMatrix]

private lemma endomInChart_sub_det_eq
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B' p y - endomInChart B p y).det =
      LinearMap.det (B' ((extChartAt (𝓡 2) p).symm y) - B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B' p hy, endomInChart_eq_toMatrix B p hy,
    ← map_sub, ← ContinuousLinearMap.toLinearMap_sub, LinearMap.det_toMatrix]

private noncomputable def traceEndom
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) : ℝ :=
  LinearMap.trace ℝ (TangentSpace (𝓡 2) p) (B p).toLinearMap

private lemma endomInChart_trace_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).trace = traceEndom B ((extChartAt (𝓡 2) p).symm y) := by
  rw [endomInChart_eq_toMatrix B p hy, traceEndom, LinearMap.trace_eq_matrix_trace ℝ (chartBasis p hy)]

private lemma continuous_traceEndom
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB_c1 : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target) :
    Continuous (traceEndom B) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let e := extChartAt (𝓡 2) p₀
  have hy₀ : e p₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
  have hcont_chart : ContinuousOn (fun y => (endomInChart B p₀ y).trace) e.target := by
    have hsum : ContinuousOn (fun y => endomInChart B p₀ y 0 0 + endomInChart B p₀ y 1 1) e.target :=
      (hB_c1 p₀ 0 0).continuousOn.add (hB_c1 p₀ 1 1).continuousOn
    exact hsum.congr fun y _ => by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hcont_at : ContinuousAt (fun y => (endomInChart B p₀ y).trace) (e p₀) :=
    hcont_chart.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds hy₀)
  have hcomp : ContinuousAt (fun q => (endomInChart B p₀ (e q)).trace) p₀ :=
    hcont_at.comp (continuousAt_extChartAt p₀)
  refine hcomp.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p₀] with q hq
  rw [endomInChart_trace_eq B p₀ (e.map_source hq), e.left_inv hq]

private lemma contDiffOn_comp_extChartAt_symm
    {G : S2 → E3} {m : ℕ∞} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) m G) (p₀ : S2) :
    ContDiffOn ℝ m (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀).target := by
  have h1 : ContMDiffOn (𝓡 2) (𝓡 2) m (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀).target :=
    contMDiffOn_extChartAt_symm p₀
  have h2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) m (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀).target :=
    hG.comp_contMDiffOn h1
  exact contMDiffOn_iff_contDiffOn.mp h2

private lemma mfderiv_comp_extChartAt_symm
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G) (p₀ : S2)
    {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p₀).target) (u : E2) :
    fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) := by
  have hG_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y) :=
    (hG ((extChartAt (𝓡 2) p₀).symm y)).mdifferentiableAt (by simp)
  have hsymm_diff : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := (1 : ℕ∞)) p₀ y hy).mdifferentiableWithinAt (by simp)
    exact h.mdifferentiableAt ((isOpen_extChartAt_target p₀).mem_nhds hy)
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) :=
    congr_arg (fun T => T u) (mfderiv_comp y hG_diff hsymm_diff)
  have h2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (G ∘ (extChartAt (𝓡 2) p₀).symm) y =
      fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y := mfderiv_eq_fderiv
  exact (congr_arg (fun T => T u) h2).symm.trans h1

private lemma symm_psd_det_nonneg_and_trace
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B) (p : S2) :
    0 ≤ (endomInChart B p (extChartAt (𝓡 2) p p)).det ∧
    0 ≤ traceEndom B p ∧
    (B p ≠ 0 ↔ 0 < traceEndom B p) := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    show Module.finrank ℝ E2 = 2
    simp [E2]
  let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have hM_entry : ∀ i j : Fin 2, M i j = inner ℝ (ob i) (B p (ob j)) := by
    intro i j
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply]
  have hMs : M 0 1 = M 1 0 := by
    rw [hM_entry, hM_entry, ← hB_sa p (ob 0) (ob 1), real_inner_comm]
  have hM0 : 0 ≤ M 0 0 := by rw [hM_entry, real_inner_comm]; exact hB_psd p (ob 0)
  have hM1 : 0 ≤ M 1 1 := by rw [hM_entry, real_inner_comm]; exact hB_psd p (ob 1)
  have hquad : ∀ s t : ℝ, 0 ≤ M 0 0 * s ^ 2 + 2 * M 0 1 * s * t + M 1 1 * t ^ 2 := by
    intro s t
    have h := hB_psd p (s • ob 0 + t • ob 1)
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right] at h
    have h00 : inner ℝ (B p (ob 0)) (ob 0) = M 0 0 := by rw [hM_entry, real_inner_comm]
    have h11 : inner ℝ (B p (ob 1)) (ob 1) = M 1 1 := by rw [hM_entry, real_inner_comm]
    have h01 : inner ℝ (B p (ob 0)) (ob 1) = M 0 1 := by
      rw [real_inner_comm, ← hM_entry 1 0, ← hMs]
    have h10 : inner ℝ (B p (ob 1)) (ob 0) = M 0 1 := by rw [real_inner_comm, ← hM_entry 0 1]
    rw [h00, h11, h01, h10] at h
    simp only [conj_trivial] at h
    nlinarith
  have hdet_nn : 0 ≤ M.det := by
    rw [Matrix.det_fin_two, ← hMs]
    by_cases ha : M 0 0 = 0
    · have hb : M 0 1 = 0 := by
        by_contra hbne
        have h3 := hquad (-(M 1 1 + 1) / (2 * M 0 1)) 1
        rw [ha] at h3
        have hmul : 2 * M 0 1 ≠ 0 := by intro h0; exact hbne (by linarith)
        have hcalc : 2 * M 0 1 * (-(M 1 1 + 1) / (2 * M 0 1)) = -(M 1 1 + 1) :=
          mul_div_cancel₀ _ hmul
        linarith
      rw [ha, hb]; norm_num
    · have hapos : 0 < M 0 0 := lt_of_le_of_ne hM0 (Ne.symm ha)
      have h := hquad (-M 0 1) (M 0 0)
      nlinarith
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  have hdet_eq : (endomInChart B p (extChartAt (𝓡 2) p p)).det = M.det := by
    rw [endomInChart_det_eq B p hy, hsymm, LinearMap.det_toMatrix]
  have htr_eq : traceEndom B p = M 0 0 + M 1 1 := by
    rw [traceEndom, LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
    simp [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  refine ⟨by rw [hdet_eq]; exact hdet_nn, by rw [htr_eq]; linarith, ?_⟩
  rw [htr_eq]
  constructor
  · intro hne
    by_contra hle
    push Not at hle
    have h00 : M 0 0 = 0 := by linarith
    have h11 : M 1 1 = 0 := by linarith
    have h01 : M 0 1 = 0 := by
      rw [Matrix.det_fin_two, ← hMs, h00, h11] at hdet_nn
      nlinarith
    have hMzero : M = 0 := by
      ext i j; fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · change M 1 0 = 0; rw [← hMs]; exact h01
      · exact h11
    have hlin0 : (B p).toLinearMap = 0 := by
      apply (LinearMap.toMatrix ob.toBasis ob.toBasis).injective
      rw [map_zero]; exact hMzero
    exact hne (ContinuousLinearMap.ext fun v => congr_arg (fun f => f v) hlin0)
  · intro hpos h0
    have hM0' : M = 0 := by
      dsimp only [M]; rw [h0]; simp
    have h00 : M 0 0 = 0 := congr_fun (congr_fun hM0' 0) 0
    have h11 : M 1 1 = 0 := congr_fun (congr_fun hM0' 1) 1
    linarith

private lemma symm_psd_rank1_proportional
    {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    (hMs : M 0 1 = M 1 0) (hM's : M' 0 1 = M' 1 0)
    (hM_tr : 0 < M 0 0 + M 1 1)
    (hM_det : M.det = 0) (hM'_det : M'.det = 0)
    (hsub : (M' - M).det = 0) :
    M' = ((M' 0 0 + M' 1 1) / (M 0 0 + M 1 1)) • M := by
  set a := M 0 0; set b := M 0 1; set d := M 1 1
  set a' := M' 0 0; set b' := M' 0 1; set d' := M' 1 1
  have h1 : a * d = b ^ 2 := by
    have := Matrix.det_fin_two M; rw [← hMs, hM_det] at this; nlinarith
  have h2 : a' * d' = b' ^ 2 := by
    have := Matrix.det_fin_two M'; rw [← hM's, hM'_det] at this; nlinarith
  have h3 : (a' - a) * (d' - d) = (b' - b) ^ 2 := by
    have := Matrix.det_fin_two (M' - M); simp only [Matrix.sub_apply] at this
    rw [← hMs, ← hM's, hsub] at this; nlinarith
  have hcross : a' * d + a * d' = 2 * b * b' := by nlinarith [h1, h2, h3]
  have had : a' * d = a * d' := by
    have : (a' * d - a * d') ^ 2 = 0 := by
      calc (a' * d - a * d') ^ 2
          = (a' * d + a * d') ^ 2 - 4 * (a * d) * (a' * d') := by ring
        _ = (2 * b * b') ^ 2 - 4 * b ^ 2 * b' ^ 2 := by rw [hcross, h1, h2]
        _ = 0 := by ring
    nlinarith [sq_eq_zero_iff.mp this]
  have hab : a' * b = a * b' := by
    have : (a' * b - a * b') ^ 2 = 0 := by
      calc (a' * b - a * b') ^ 2
          = a' ^ 2 * b ^ 2 - 2 * a * a' * b * b' + a ^ 2 * b' ^ 2 := by ring
        _ = a' ^ 2 * (a * d) - 2 * a * a' * b * b' + a ^ 2 * (a' * d') := by rw [← h1, ← h2]
        _ = a * a' * (a' * d + a * d' - 2 * b * b') := by ring
        _ = 0 := by rw [hcross]; ring
    nlinarith [sq_eq_zero_iff.mp this]
  have hdb : d' * b = d * b' := by
    have : (d' * b - d * b') ^ 2 = 0 := by
      calc (d' * b - d * b') ^ 2
          = d' ^ 2 * b ^ 2 - 2 * d * d' * b * b' + d ^ 2 * b' ^ 2 := by ring
        _ = d' ^ 2 * (a * d) - 2 * d * d' * b * b' + d ^ 2 * (a' * d') := by rw [← h1, ← h2]
        _ = d * d' * (a * d' + a' * d - 2 * b * b') := by ring
        _ = 0 := by rw [add_comm (a * d'), hcross]; ring
    nlinarith [sq_eq_zero_iff.mp this]
  have htr_ne : a + d ≠ 0 := ne_of_gt hM_tr
  ext i j; fin_cases i <;> fin_cases j
  · change a' = ((a' + d') / (a + d)) * a
    field_simp [htr_ne]; linarith
  · change b' = ((a' + d') / (a + d)) * b
    field_simp [htr_ne]; linarith
  · change M' 1 0 = ((a' + d') / (a + d)) * M 1 0
    rw [← hM's, ← hMs]
    field_simp [htr_ne]; linarith
  · change d' = ((a' + d') / (a + d)) * d
    field_simp [htr_ne]; linarith

private lemma rank1_proportional_of_det_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B)
    (hB'_sa : IsSelfAdjointEndom B')
    {p : S2}
    (hB_det0 : (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    (hB'_det0 : (endomInChart B' p (extChartAt (𝓡 2) p p)).det = 0)
    (hsub0 : (endomInChart B' p (extChartAt (𝓡 2) p p) -
      endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    (hB_ne : B p ≠ 0) :
    B' p = (traceEndom B' p / traceEndom B p) • B p := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    show Module.finrank ℝ E2 = 2
    simp [E2]
  let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  let M' : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix ob.toBasis ob.toBasis (B' p).toLinearMap
  have hM_entry : ∀ i j : Fin 2, M i j = inner ℝ (ob i) (B p (ob j)) := by
    intro i j
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply]
  have hM'_entry : ∀ i j : Fin 2, M' i j = inner ℝ (ob i) (B' p (ob j)) := by
    intro i j
    simp only [M', LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply]
  have hMs : M 0 1 = M 1 0 := by rw [hM_entry, hM_entry, ← hB_sa p (ob 0) (ob 1), real_inner_comm]
  have hM's : M' 0 1 = M' 1 0 := by rw [hM'_entry, hM'_entry, ← hB'_sa p (ob 0) (ob 1), real_inner_comm]
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  have hM_det : M.det = 0 := by
    have h := endomInChart_det_eq B p hy
    rw [hsymm] at h
    rw [LinearMap.det_toMatrix, ← h, hB_det0]
  have hM'_det : M'.det = 0 := by
    have h := endomInChart_det_eq B' p hy
    rw [hsymm] at h
    rw [LinearMap.det_toMatrix, ← h, hB'_det0]
  have hsub_det : (M' - M).det = 0 := by
    have h1 : M' - M = LinearMap.toMatrix ob.toBasis ob.toBasis (B' p - B p).toLinearMap := by
      dsimp only [M, M']; rw [← map_sub, ← ContinuousLinearMap.toLinearMap_sub]
    have h2 := endomInChart_sub_det_eq B B' p hy
    rw [hsymm] at h2
    rw [h1, LinearMap.det_toMatrix, ← h2, hsub0]
  have htr : traceEndom B p = M 0 0 + M 1 1 := by
    rw [traceEndom, LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
    simp [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htr' : traceEndom B' p = M' 0 0 + M' 1 1 := by
    rw [traceEndom, LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
    simp [M', Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htr_pos : 0 < M 0 0 + M 1 1 := by
    rw [← htr]
    exact (symm_psd_det_nonneg_and_trace hB_sa hB_psd p).2.2.mp hB_ne
  have hMeq := symm_psd_rank1_proportional hMs hM's htr_pos hM_det hM'_det hsub_det
  rw [← htr, ← htr'] at hMeq
  have hlin : (B' p).toLinearMap = ((traceEndom B' p / traceEndom B p) • B p).toLinearMap := by
    apply (LinearMap.toMatrix ob.toBasis ob.toBasis).injective
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul]
    exact hMeq
  exact ContinuousLinearMap.ext fun v => congr_arg (fun f => f v) hlin

private lemma exists_unit_ker_of_det_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B)
    {p : S2} (hdet0 : (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0) :
    ∃ v : TangentSpace (𝓡 2) p, ‖v‖ = 1 ∧ B p v = 0 := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    show Module.finrank ℝ E2 = 2
    simp [E2]
  let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have hM_entry : ∀ i j : Fin 2, M i j = inner ℝ (ob i) (B p (ob j)) := by
    intro i j
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply]
  have hMs : M 0 1 = M 1 0 := by rw [hM_entry, hM_entry, ← hB_sa p (ob 0) (ob 1), real_inner_comm]
  have hM0 : 0 ≤ M 0 0 := by rw [hM_entry, real_inner_comm]; exact hB_psd p (ob 0)
  have hM1 : 0 ≤ M 1 1 := by rw [hM_entry, real_inner_comm]; exact hB_psd p (ob 1)
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  have hM_det : M 0 0 * M 1 1 - (M 0 1) ^ 2 = 0 := by
    have h0 := endomInChart_det_eq B p hy
    rw [hsymm] at h0
    have h1 : M.det = 0 := by rw [LinearMap.det_toMatrix, ← h0, hdet0]
    rw [Matrix.det_fin_two, ← hMs] at h1
    nlinarith
  have hker_of_vec : ∀ c₀ c₁ : ℝ, c₀ ^ 2 + c₁ ^ 2 = 1 →
      M 0 0 * c₀ + M 0 1 * c₁ = 0 → M 0 1 * c₀ + M 1 1 * c₁ = 0 →
      ∃ v : TangentSpace (𝓡 2) p, ‖v‖ = 1 ∧ B p v = 0 := by
    intro c₀ c₁ hnorm hc0 hc1
    let v : TangentSpace (𝓡 2) p := c₀ • ob 0 + c₁ • ob 1
    refine ⟨v, ?_, ?_⟩
    · have hv2 : ‖v‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [v]
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
        have h00 : inner ℝ (ob 0) (ob 0) = 1 := by
          rw [real_inner_self_eq_norm_sq, ob.orthonormal.1 0]; norm_num
        have h11 : inner ℝ (ob 1) (ob 1) = 1 := by
          rw [real_inner_self_eq_norm_sq, ob.orthonormal.1 1]; norm_num
        have h01 : inner ℝ (ob 0) (ob 1) = 0 := ob.orthonormal.2 (by decide)
        have h10 : inner ℝ (ob 1) (ob 0) = 0 := ob.orthonormal.2 (by decide)
        rw [h00, h11, h01, h10]
        simp only [conj_trivial]
        nlinarith
      nlinarith [norm_nonneg v]
    · have hrepr : ∀ i : Fin 2, ob.repr (B p v) i = 0 := by
        intro i
        rw [OrthonormalBasis.repr_apply_apply]
        dsimp only [v]
        rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
          ← hM_entry i 0, ← hM_entry i 1]
        fin_cases i
        · change c₀ * M 0 0 + c₁ * M 0 1 = 0; linarith
        · change c₀ * M 1 0 + c₁ * M 1 1 = 0; rw [← hMs]; linarith
      apply ob.repr.injective
      ext i
      simp [hrepr i]
  by_cases ha : M 0 0 = 0
  · have hb : M 0 1 = 0 := by rw [ha] at hM_det; nlinarith
    exact hker_of_vec 1 0 (by norm_num) (by rw [ha, hb]; ring) (by rw [hb]; ring)
  · have hapos : 0 < M 0 0 := lt_of_le_of_ne hM0 (Ne.symm ha)
    have hrad : 0 < M 0 0 * (M 0 0 + M 1 1) := by positivity
    set s := (Real.sqrt (M 0 0 * (M 0 0 + M 1 1)))⁻¹
    have hs2 : s ^ 2 * (M 0 0 * (M 0 0 + M 1 1)) = 1 := by
      dsimp only [s]
      rw [inv_pow, Real.sq_sqrt hrad.le, inv_mul_cancel₀ hrad.ne']
    refine hker_of_vec (-s * M 0 1) (s * M 0 0) ?_ (by ring) ?_
    · calc (-s * M 0 1) ^ 2 + (s * M 0 0) ^ 2
          = s ^ 2 * ((M 0 1) ^ 2 + M 0 0 ^ 2) := by ring
        _ = s ^ 2 * (M 0 0 * (M 0 0 + M 1 1)) := by nlinarith [hM_det]
        _ = 1 := hs2
    · calc M 0 1 * (-s * M 0 1) + M 1 1 * (s * M 0 0)
          = s * (M 0 0 * M 1 1 - (M 0 1) ^ 2) := by ring
        _ = 0 := by rw [hM_det, mul_zero]

private lemma orthonormal_three_expand {e₁ e₂ e₃ : E3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0) (z : E3) :
    z = inner ℝ z e₁ • e₁ + inner ℝ z e₂ • e₂ + inner ℝ z e₃ • e₃ := by
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : inner ℝ e₃ e₁ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : inner ℝ e₃ e₂ = 0 := by rw [real_inner_comm]; exact h23
  let v : Fin 3 → E3 := ![e₁, e₂, e₃]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, h1, h2, h3, h12, h13, h23, h21, h31, h32]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp [E3]
  let b := basisOfOrthonormalOfCardEqFinrank hv hcard
  have hsum := b.sum_repr z
  rw [Fin.sum_univ_three] at hsum
  have hb0 : b 0 = e₁ := by simp [b, v]
  have hb1 : b 1 = e₂ := by simp [b, v]
  have hb2 : b 2 = e₃ := by simp [b, v]
  rw [hb0, hb1, hb2] at hsum
  have hc0 : b.repr z 0 = inner ℝ z e₁ := by
    have := congr_arg (fun w => inner ℝ w e₁) hsum
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, h1, h21, h31] at this
    simpa using this
  have hc1 : b.repr z 1 = inner ℝ z e₂ := by
    have := congr_arg (fun w => inner ℝ w e₂) hsum
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, h2, h12, h32] at this
    simpa using this
  have hc2 : b.repr z 2 = inner ℝ z e₃ := by
    have := congr_arg (fun w => inner ℝ w e₃) hsum
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, h3, h13, h23] at this
    simpa using this
  rw [hc0, hc1, hc2] at hsum
  exact hsum.symm

private lemma inner_lincomb_orthonormal {r0 r1 : E3}
    (h0 : ‖r0‖ = 1) (h1 : ‖r1‖ = 1) (h01 : inner ℝ r0 r1 = 0) (c0 c1 d0 d1 : ℝ) :
    inner ℝ (c0 • r0 + c1 • r1) (d0 • r0 + d1 • r1) = c0 * d0 + c1 * d1 := by
  have h10 : inner ℝ r1 r0 = 0 := by rw [real_inner_comm]; exact h01
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, h0, real_inner_self_eq_norm_sq, h1, h01, h10]
  simp only [conj_trivial]
  ring

private lemma unit_orth_two_eq_or_neg {e₁ e₂ e₃ w : E3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (h13 : inner ℝ e₁ e₃ = 0) (h23 : inner ℝ e₂ e₃ = 0)
    (hw : ‖w‖ = 1) (hw1 : inner ℝ w e₁ = 0) (hw3 : inner ℝ w e₃ = 0) :
    w = e₂ ∨ w = -e₂ := by
  have hexp := orthonormal_three_expand h1 h2 h3 h12 h13 h23 w
  rw [hw1, hw3, zero_smul, zero_add, zero_smul, add_zero] at hexp
  have hnorm : |inner ℝ w e₂| = 1 := by
    have := congr_arg norm hexp
    rw [hw, norm_smul, Real.norm_eq_abs, h2, mul_one] at this
    exact this.symm
  rcases eq_or_eq_neg_of_abs_eq hnorm with hpos | hneg
  · left; rw [hexp, hpos, one_smul]
  · right; rw [hexp, hneg, neg_one_smul]

/-! Section 2: Codazzi straight-line lemma -/

private lemma codazzi_straight_line
    {W : Set E2} (hW : IsOpen W)
    {f n : E2 → E3} {X Y : E2 → E2} {lam : E2 → ℝ}
    (hf : ContDiffOn ℝ 3 f W) (hn : ContDiffOn ℝ 2 n W)
    (hX : ContDiffOn ℝ 1 X W) (hY : ContDiffOn ℝ 1 Y W)
    (hlam : ContDiffOn ℝ 1 lam W)
    (hX_norm : ∀ y ∈ W, ‖fderiv ℝ f y (X y)‖ = 1)
    (hY_norm : ∀ y ∈ W, ‖fderiv ℝ f y (Y y)‖ = 1)
    (hn_norm : ∀ y ∈ W, ‖n y‖ = 1)
    (hXY_orth : ∀ y ∈ W, inner ℝ (fderiv ℝ f y (X y)) (fderiv ℝ f y (Y y)) = 0)
    (hXn_orth : ∀ y ∈ W, inner ℝ (fderiv ℝ f y (X y)) (n y) = 0)
    (hYn_orth : ∀ y ∈ W, inner ℝ (fderiv ℝ f y (Y y)) (n y) = 0)
    (hnX : ∀ y ∈ W, fderiv ℝ n y (X y) = 0)
    (hnY : ∀ y ∈ W, fderiv ℝ n y (Y y) = lam y • fderiv ℝ f y (Y y))
    (hn_orth_X : ∀ y ∈ W, ∀ v : E2, inner ℝ (fderiv ℝ n y v) (fderiv ℝ f y (X y)) = 0)
    (hlam_pos : ∀ y ∈ W, 0 < lam y)
    {y : E2} (hy : y ∈ W) :
    fderiv ℝ (fun z => fderiv ℝ f z (X z)) y (X y) = 0 := by
  have hnhds : W ∈ 𝓝 y := hW.mem_nhds hy
  have hf_at : ContDiffAt ℝ 3 f y := hf.contDiffAt hnhds
  have hn_at : ContDiffAt ℝ 2 n y := hn.contDiffAt hnhds
  have hX_at : ContDiffAt ℝ 1 X y := hX.contDiffAt hnhds
  have hY_at : ContDiffAt ℝ 1 Y y := hY.contDiffAt hnhds
  have hlam_at : ContDiffAt ℝ 1 lam y := hlam.contDiffAt hnhds
  have hdn_diff : DifferentiableAt ℝ (fderiv ℝ n) y :=
    (hn_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf_at.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hX_diff : DifferentiableAt ℝ X y := hX_at.differentiableAt one_ne_zero
  have hY_diff : DifferentiableAt ℝ Y y := hY_at.differentiableAt one_ne_zero
  have hlam_diff : DifferentiableAt ℝ lam y := hlam_at.differentiableAt one_ne_zero
  have hn_diff : DifferentiableAt ℝ n y := hn_at.differentiableAt (by norm_num)
  let dfX : E2 → E3 := fun z => fderiv ℝ f z (X z)
  let dfY : E2 → E3 := fun z => fderiv ℝ f z (Y z)
  have hdfX_diff : DifferentiableAt ℝ dfX y := hdf_diff.clm_apply hX_diff
  have hdfY_diff : DifferentiableAt ℝ dfY y := hdf_diff.clm_apply hY_diff
  -- 1. Differentiate z ↦ fderiv n z (X z) = 0 in direction Y y
  have h1_has := hdn_diff.hasFDerivAt.clm_apply hX_diff.hasFDerivAt
  have h1_zero : HasFDerivAt (fun z => fderiv ℝ n z (X z)) (0 : E2 →L[ℝ] E3) y := by
    refine (hasFDerivAt_const (0 : E3) y).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz using hnX z hz
  have h1_eq : fderiv ℝ n y (fderiv ℝ X y (Y y)) + fderiv ℝ (fderiv ℝ n) y (Y y) (X y) = 0 := by
    have := congr_arg (fun L => L (Y y)) (h1_has.unique h1_zero)
    simpa using this
  -- 2. Differentiate z ↦ fderiv n z (Y z) = lam z • dfY z in direction X y
  have h2_lhs := hdn_diff.hasFDerivAt.clm_apply hY_diff.hasFDerivAt
  have h2_smul := hlam_diff.hasFDerivAt.smul hdfY_diff.hasFDerivAt
  have h2_rhs' : HasFDerivAt (fun z => fderiv ℝ n z (Y z))
      (lam y • fderiv ℝ dfY y + (fderiv ℝ lam y).smulRight (dfY y)) y := by
    refine h2_smul.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz using hnY z hz
  have h2_eq : fderiv ℝ n y (fderiv ℝ Y y (X y)) + fderiv ℝ (fderiv ℝ n) y (X y) (Y y) =
      lam y • fderiv ℝ dfY y (X y) + fderiv ℝ lam y (X y) • dfY y := by
    have := congr_arg (fun L => L (X y)) (h2_lhs.unique h2_rhs')
    simpa using this
  -- 3. Symmetry of second derivative of n
  have hsymm : fderiv ℝ (fderiv ℝ n) y (X y) (Y y) = fderiv ℝ (fderiv ℝ n) y (Y y) (X y) :=
    hn_at.isSymmSndFDerivAt (by simp) (X y) (Y y)
  have hdiff_eq : fderiv ℝ n y (fderiv ℝ Y y (X y) - fderiv ℝ X y (Y y)) =
      lam y • fderiv ℝ dfY y (X y) + fderiv ℝ lam y (X y) • dfY y := by
    rw [map_sub]
    rw [hsymm] at h2_eq
    have hsub : fderiv ℝ n y (fderiv ℝ Y y (X y)) - fderiv ℝ n y (fderiv ℝ X y (Y y)) =
        (fderiv ℝ n y (fderiv ℝ Y y (X y)) + fderiv ℝ (fderiv ℝ n) y (Y y) (X y)) -
        (fderiv ℝ n y (fderiv ℝ X y (Y y)) + fderiv ℝ (fderiv ℝ n) y (Y y) (X y)) := by abel
    rw [hsub, h2_eq, h1_eq, sub_zero]
  -- 4. Inner product with dfX y kills LHS and second RHS term
  have horth_dfY : inner ℝ (fderiv ℝ dfY y (X y)) (dfX y) = 0 := by
    have hdot := congr_arg (fun w => inner ℝ w (dfX y)) hdiff_eq
    have hYX : inner ℝ (dfY y) (dfX y) = 0 := by rw [real_inner_comm]; exact hXY_orth y hy
    rw [hn_orth_X y hy _, inner_add_left, inner_smul_left, inner_smul_left, hYX] at hdot
    simp only [conj_trivial, mul_zero, add_zero] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_left (ne_of_gt (hlam_pos y hy))
  -- 5. Differentiate inner products along t ↦ y + t • X y
  let γX : ℝ → E2 := fun t => y + t • X y
  have hγX0 : γX 0 = y := by simp [γX]
  have hγX_deriv : HasDerivAt γX (X y) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • X y) (X y) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (X y)
    exact h1.const_add y
  have hγX_in : ∀ᶠ t in 𝓝 (0 : ℝ), γX t ∈ W :=
    hγX_deriv.continuousAt.eventually (by rwa [hγX0])
  have hdfX_γ : HasDerivAt (dfX ∘ γX) (fderiv ℝ dfX y (X y)) 0 := by
    have h := hdfX_diff.hasFDerivAt
    rw [← hγX0] at h
    simpa [hγX0] using h.comp_hasDerivAt 0 hγX_deriv
  have hdfY_γ : HasDerivAt (dfY ∘ γX) (fderiv ℝ dfY y (X y)) 0 := by
    have h := hdfY_diff.hasFDerivAt
    rw [← hγX0] at h
    simpa [hγX0] using h.comp_hasDerivAt 0 hγX_deriv
  have hn_γ : HasDerivAt (n ∘ γX) (fderiv ℝ n y (X y)) 0 := by
    have h := hn_diff.hasFDerivAt
    rw [← hγX0] at h
    simpa [hγX0] using h.comp_hasDerivAt 0 hγX_deriv
  have h_dot_Y : inner ℝ (fderiv ℝ dfX y (X y)) (dfY y) = 0 := by
    have hinner := hdfX_γ.inner ℝ hdfY_γ
    have hzero : HasDerivAt (fun t => inner ℝ (dfX (γX t)) (dfY (γX t))) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hγX_in] with t ht using hXY_orth (γX t) ht
    have hval := hinner.unique hzero
    simp only [Function.comp_apply, hγX0] at hval
    have hcomm : inner ℝ (dfX y) (fderiv ℝ dfY y (X y)) = 0 := by
      rw [real_inner_comm]; exact horth_dfY
    rw [hcomm, zero_add] at hval
    exact hval
  have h_dot_X : inner ℝ (fderiv ℝ dfX y (X y)) (dfX y) = 0 := by
    have hinner := hdfX_γ.inner ℝ hdfX_γ
    have hone : HasDerivAt (fun t => inner ℝ (dfX (γX t)) (dfX (γX t))) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hγX_in] with t ht
      rw [real_inner_self_eq_norm_sq, hX_norm (γX t) ht]; norm_num
    have hval := hinner.unique hone
    simp only [Function.comp_apply, hγX0] at hval
    have hcomm : inner ℝ (dfX y) (fderiv ℝ dfX y (X y)) = inner ℝ (fderiv ℝ dfX y (X y)) (dfX y) :=
      real_inner_comm _ _
    rw [hcomm] at hval
    linarith
  have h_dot_n : inner ℝ (fderiv ℝ dfX y (X y)) (n y) = 0 := by
    have hinner := hdfX_γ.inner ℝ hn_γ
    have hzero : HasDerivAt (fun t => inner ℝ (dfX (γX t)) (n (γX t))) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hγX_in] with t ht using hXn_orth (γX t) ht
    have hval := hinner.unique hzero
    simp only [Function.comp_apply, hγX0] at hval
    rw [hnX y hy, inner_zero_right, zero_add] at hval
    exact hval
  have hexp := orthonormal_three_expand (hX_norm y hy) (hY_norm y hy) (hn_norm y hy)
    (hXY_orth y hy) (hXn_orth y hy) (hYn_orth y hy) (fderiv ℝ dfX y (X y))
  rw [h_dot_X, h_dot_Y, h_dot_n] at hexp
  simpa using hexp

/-! Section 3: Gram-Schmidt chart frame, local C¹ eigenframe, and local ruling analysis -/

private lemma const_of_hasDerivAt_zero_Icc {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → E3} (hφ : ∀ t ∈ Icc (-ε) ε, HasDerivAt φ 0 t) {u : ℝ} (hu : u ∈ Icc (-ε) ε) :
    φ u = φ 0 := by
  have hdiff : DifferentiableOn ℝ φ (Icc (-ε) ε) :=
    fun t ht => (hφ t ht).differentiableAt.differentiableWithinAt
  have hzero : ∀ t ∈ Icc (-ε) ε, fderivWithin ℝ φ (Icc (-ε) ε) t = 0 := by
    intro t ht
    rw [(hφ t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      ((uniqueDiffOn_Icc (by linarith : -ε < ε)) t ht)]
    simp
  exact (convex_Icc (-ε) ε).is_const_of_fderivWithin_eq_zero hdiff hzero hu ⟨by linarith, by linarith⟩

private lemma inner_fderiv_chart_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F : S2 → E3} (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F)
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (q₀ : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) q₀).target) (u v : E2) :
    inner ℝ (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y u)
      (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y v) =
      inner ℝ (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) q₀).symm y u)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) q₀).symm y v) := by
  rw [mfderiv_comp_extChartAt_symm hF_c1 q₀ hy u, mfderiv_comp_extChartAt_symm hF_c1 q₀ hy v]
  exact hF_iso ((extChartAt (𝓡 2) q₀).symm y) _ _

private lemma inner_fderiv_n_fderiv_f
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N)
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (q₀ : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) q₀).target) (u v : E2) :
    inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y u)
      (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y v) =
      inner ℝ (B ((extChartAt (𝓡 2) q₀).symm y) (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) q₀).symm y u))
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) q₀).symm y v) := by
  rw [mfderiv_comp_extChartAt_symm hN_c1 q₀ hy u, hWeing, mfderiv_comp_extChartAt_symm hF_c1 q₀ hy v]
  exact hF_iso ((extChartAt (𝓡 2) q₀).symm y) _ _

private lemma inner_fderiv_f_n_eq_zero
    {F N : S2 → E3} (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F)
    (hN_unit : ∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (q₀ : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) q₀).target) (u : E2) :
    inner ℝ (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y u) ((N ∘ (extChartAt (𝓡 2) q₀).symm) y) = 0 := by
  rw [real_inner_comm, mfderiv_comp_extChartAt_symm hF_c1 q₀ hy u]
  exact (hN_unit ((extChartAt (𝓡 2) q₀).symm y)).2 _

private lemma inner_fderiv_n_n_eq_zero
    {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N)
    (hN_unit : ∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (q₀ : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) q₀).target) (u : E2) :
    inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y u) ((N ∘ (extChartAt (𝓡 2) q₀).symm) y) = 0 := by
  rw [real_inner_comm, mfderiv_comp_extChartAt_symm hN_c1 q₀ hy u, hWeing]
  exact (hN_unit ((extChartAt (𝓡 2) q₀).symm y)).2 _

private lemma chart_frame_tr_det
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N)
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hB_sa : IsSelfAdjointEndom B)
    (hB_det : ∀ p, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (q₀ : S2) {p0 p1 : E2 → E2} {r0 r1 : E2 → E3} {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) q₀).target)
    (hfp0 : fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (p0 y) = r0 y)
    (hfp1 : fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (p1 y) = r1 y)
    (hr0n : ‖r0 y‖ = 1) (hr1n : ‖r1 y‖ = 1) (hr01 : inner ℝ (r0 y) (r1 y) = 0) :
    inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y (p0 y)) (r0 y) +
      inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y (p1 y)) (r1 y) =
      traceEndom B ((extChartAt (𝓡 2) q₀).symm y) ∧
    inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y (p0 y)) (r0 y) *
      inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y (p1 y)) (r1 y) -
      (inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y (p0 y)) (r1 y)) ^ 2 =
      gaussCurvature ((extChartAt (𝓡 2) q₀).symm y) := by
  let e := extChartAt (𝓡 2) q₀
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) (e.symm y)) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  let dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let e0 := dInv (p0 y); let e1 := dInv (p1 y)
  have h00 : inner ℝ e0 e0 = 1 := by
    have h := inner_fderiv_chart_eq hF_c1 hF_iso q₀ hy (p0 y) (p0 y)
    rw [← h, hfp0, real_inner_self_eq_norm_sq, hr0n]; norm_num
  have h11 : inner ℝ e1 e1 = 1 := by
    have h := inner_fderiv_chart_eq hF_c1 hF_iso q₀ hy (p1 y) (p1 y)
    rw [← h, hfp1, real_inner_self_eq_norm_sq, hr1n]; norm_num
  have h01 : inner ℝ e0 e1 = 0 := by
    have h := inner_fderiv_chart_eq hF_c1 hF_iso q₀ hy (p0 y) (p1 y)
    rw [← h, hfp0, hfp1, hr01]
  have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm]; exact h01
  have he0n : ‖e0‖ = 1 := by nlinarith [real_inner_self_eq_norm_sq e0, norm_nonneg e0]
  have he1n : ‖e1‖ = 1 := by nlinarith [real_inner_self_eq_norm_sq e1, norm_nonneg e1]
  have horth : Orthonormal ℝ ![e0, e1] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [he0n, he1n, h01, h10]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) (e.symm y)) := by
    show 2 = Module.finrank ℝ E2; simp [E2]
  let bas := basisOfOrthonormalOfCardEqFinrank horth hcard
  have hb0 : bas 0 = e0 := by simp [bas]
  have hb1 : bas 1 = e1 := by simp [bas]
  have hrepr : ∀ w : TangentSpace (𝓡 2) (e.symm y),
      bas.repr w 0 = inner ℝ w e0 ∧ bas.repr w 1 = inner ℝ w e1 := by
    intro w
    have hs := bas.sum_repr w; rw [Fin.sum_univ_two, hb0, hb1] at hs
    constructor
    · have := congr_arg (fun z => inner ℝ z e0) hs
      rw [inner_add_left, inner_smul_left, inner_smul_left, h00, h10] at this; simpa using this
    · have := congr_arg (fun z => inner ℝ z e1) hs
      rw [inner_add_left, inner_smul_left, inner_smul_left, h11, h01] at this; simpa using this
  have hm00 : inner ℝ (B (e.symm y) e0) e0 =
      inner ℝ (fderiv ℝ (N ∘ e.symm) y (p0 y)) (r0 y) := by
    rw [← hfp0]; exact (inner_fderiv_n_fderiv_f hF_c1 hN_c1 hF_iso hWeing q₀ hy (p0 y) (p0 y)).symm
  have hm11 : inner ℝ (B (e.symm y) e1) e1 =
      inner ℝ (fderiv ℝ (N ∘ e.symm) y (p1 y)) (r1 y) := by
    rw [← hfp1]; exact (inner_fderiv_n_fderiv_f hF_c1 hN_c1 hF_iso hWeing q₀ hy (p1 y) (p1 y)).symm
  have hm10 : inner ℝ (B (e.symm y) e0) e1 =
      inner ℝ (fderiv ℝ (N ∘ e.symm) y (p0 y)) (r1 y) := by
    rw [← hfp1]; exact (inner_fderiv_n_fderiv_f hF_c1 hN_c1 hF_iso hWeing q₀ hy (p0 y) (p1 y)).symm
  have hm01 : inner ℝ (B (e.symm y) e1) e0 =
      inner ℝ (fderiv ℝ (N ∘ e.symm) y (p0 y)) (r1 y) := by
    rw [hB_sa (e.symm y), real_inner_comm, hm10]
  constructor
  · rw [traceEndom, LinearMap.trace_eq_matrix_trace ℝ bas]
    dsimp only [e] at hm00 hm11
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, hb0, hb1, (hrepr _).1, (hrepr _).2]
    rw [hm00, hm11]
  · have hyq := (extChartAt (𝓡 2) (e.symm y)).map_source (mem_extChartAt_source (e.symm y))
    have hsq := (extChartAt (𝓡 2) (e.symm y)).left_inv (mem_extChartAt_source (e.symm y))
    have hdet := endomInChart_det_eq B (e.symm y) hyq
    rw [hsq] at hdet
    have hMdet : (LinearMap.toMatrix bas bas (B (e.symm y)).toLinearMap).det = gaussCurvature (e.symm y) := by
      rw [LinearMap.det_toMatrix, ← hdet, hB_det]
    rw [Matrix.det_fin_two] at hMdet
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1,
      (hrepr _).1, (hrepr _).2, hm00, hm11, hm10, hm01] at hMdet
    nlinarith

private lemma gram_schmidt_chart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F : S2 → E3} (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F)
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (q₀ : S2) :
    let e := extChartAt (𝓡 2) q₀
    let f := F ∘ e.symm
    ∃ v0 v1 : E2 → E2, ∃ u0 u1 : E2 → E3,
      ContDiffOn ℝ 2 v0 e.target ∧ ContDiffOn ℝ 2 v1 e.target ∧
      ContDiffOn ℝ 2 u0 e.target ∧ ContDiffOn ℝ 2 u1 e.target ∧
      (∀ y ∈ e.target, Function.Injective (fderiv ℝ f y)) ∧
      (∀ y ∈ e.target, fderiv ℝ f y (v0 y) = u0 y) ∧
      (∀ y ∈ e.target, fderiv ℝ f y (v1 y) = u1 y) ∧
      (∀ y ∈ e.target, ‖u0 y‖ = 1) ∧ (∀ y ∈ e.target, ‖u1 y‖ = 1) ∧
      (∀ y ∈ e.target, inner ℝ (u0 y) (u1 y) = 0) := by
  let e := extChartAt (𝓡 2) q₀
  let f : E2 → E3 := F ∘ e.symm
  have hf_c3 : ContDiffOn ℝ 3 f e.target := contDiffOn_comp_extChartAt_symm hF_c3 q₀
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hopen_tgt : IsOpen e.target := isOpen_extChartAt_target q₀
  have hdf_inj : ∀ y ∈ e.target, Function.Injective (fderiv ℝ f y) := by
    intro y hy u₁ u₂ heq
    have hsub : fderiv ℝ f y (u₁ - u₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    rw [mfderiv_comp_extChartAt_symm hF_c1 q₀ hy] at hsub
    have h0 : mfderiv (𝓡 2) (𝓡 2) e.symm y (u₁ - u₂) = 0 := by
      have hn0 : inner ℝ (mfderiv (𝓡 2) (𝓡 2) e.symm y (u₁ - u₂))
          (mfderiv (𝓡 2) (𝓡 2) e.symm y (u₁ - u₂)) = 0 := by
        rw [← hF_iso (e.symm y), hsub]; exact inner_zero_left _
      exact inner_self_eq_zero.mp hn0
    have hcomp := congr_arg (fun T => T (u₁ - u₂)) (mfderiv_extChartAt_comp_symm q₀ hy)
    dsimp only [e] at h0
    change mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) q₀) ((extChartAt (𝓡 2) q₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) q₀).symm y (u₁ - u₂)) = u₁ - u₂ at hcomp
    rw [h0, map_zero] at hcomp
    exact sub_eq_zero.mp hcomp.symm
  let f0 : E2 → E3 := fun y => fderiv ℝ f y (basisVec2 0)
  let f1 : E2 → E3 := fun y => fderiv ℝ f y (basisVec2 1)
  have hf0_ne : ∀ y ∈ e.target, f0 y ≠ 0 := by
    intro y hy h0
    have hb0 : basisVec2 0 = 0 := hdf_inj y hy (by rw [map_zero]; exact h0)
    have h1 := congr_arg (fun w : E2 => w 0) hb0
    simp [basisVec2] at h1
  let u0 : E2 → E3 := fun y => ‖f0 y‖⁻¹ • f0 y
  let v0 : E2 → E2 := fun y => ‖f0 y‖⁻¹ • basisVec2 0
  let w1 : E2 → E3 := fun y => f1 y - inner ℝ (f1 y) (u0 y) • u0 y
  have hw1_ne : ∀ y ∈ e.target, w1 y ≠ 0 := by
    intro y hy h0
    have h1 : fderiv ℝ f y (basisVec2 1 - (inner ℝ (f1 y) (u0 y) * ‖f0 y‖⁻¹) • basisVec2 0) = 0 := by
      rw [map_sub, map_smul, mul_smul]
      exact h0
    have h2 : basisVec2 1 - (inner ℝ (f1 y) (u0 y) * ‖f0 y‖⁻¹) • basisVec2 0 = 0 :=
      hdf_inj y hy (by rw [map_zero]; exact h1)
    have h3 := congr_arg (fun w : E2 => w 1) h2
    simp [basisVec2] at h3
  let u1 : E2 → E3 := fun y => ‖w1 y‖⁻¹ • w1 y
  let v1 : E2 → E2 := fun y => ‖w1 y‖⁻¹ • (basisVec2 1 - inner ℝ (f1 y) (u0 y) • v0 y)
  have hdf_c2 : ContDiffOn ℝ 2 (fderiv ℝ f) e.target := hf_c3.fderiv_of_isOpen hopen_tgt (by norm_num)
  have hf0_c2 : ContDiffOn ℝ 2 f0 e.target := hdf_c2.clm_apply contDiffOn_const
  have hf1_c2 : ContDiffOn ℝ 2 f1 e.target := hdf_c2.clm_apply contDiffOn_const
  have hu0_c2 : ContDiffOn ℝ 2 u0 e.target :=
    ((hf0_c2.norm ℝ hf0_ne).inv (fun y hy => norm_ne_zero_iff.mpr (hf0_ne y hy))).smul hf0_c2
  have hv0_c2 : ContDiffOn ℝ 2 v0 e.target :=
    ((hf0_c2.norm ℝ hf0_ne).inv (fun y hy => norm_ne_zero_iff.mpr (hf0_ne y hy))).smul contDiffOn_const
  have hw1_c2 : ContDiffOn ℝ 2 w1 e.target :=
    hf1_c2.sub ((hf1_c2.inner ℝ hu0_c2).smul hu0_c2)
  have hu1_c2 : ContDiffOn ℝ 2 u1 e.target :=
    ((hw1_c2.norm ℝ hw1_ne).inv (fun y hy => norm_ne_zero_iff.mpr (hw1_ne y hy))).smul hw1_c2
  have hv1_c2 : ContDiffOn ℝ 2 v1 e.target :=
    ((hw1_c2.norm ℝ hw1_ne).inv (fun y hy => norm_ne_zero_iff.mpr (hw1_ne y hy))).smul
      (contDiffOn_const.sub ((hf1_c2.inner ℝ hu0_c2).smul hv0_c2))
  have hdf_v0 : ∀ y ∈ e.target, fderiv ℝ f y (v0 y) = u0 y := fun y _ => by
    simp [v0, u0, f0, map_smul]
  have hdf_v1 : ∀ y ∈ e.target, fderiv ℝ f y (v1 y) = u1 y := fun y hy => by
    simp only [v1, u1, w1, map_smul, map_sub, hdf_v0 y hy, f1]
  have hu0_norm : ∀ y ∈ e.target, ‖u0 y‖ = 1 := fun y hy => by
    simp [u0, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf0_ne y hy))]
  have hu1_norm : ∀ y ∈ e.target, ‖u1 y‖ = 1 := fun y hy => by
    simp [u1, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw1_ne y hy))]
  have hu01_orth : ∀ y ∈ e.target, inner ℝ (u0 y) (u1 y) = 0 := fun y hy => by
    simp only [u1, w1, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      hu0_norm y hy, one_pow, mul_one]
    rw [real_inner_comm (f1 y) (u0 y), sub_self, mul_zero]
  exact ⟨v0, v1, u0, u1, hv0_c2, hv1_c2, hu0_c2, hu1_c2, hdf_inj, hdf_v0, hdf_v1,
    hu0_norm, hu1_norm, hu01_orth⟩

private lemma eigenframe_B'_action
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F) (hF'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F')
    (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N) (hN'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N')
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hWeing' : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v))
    (q₀ : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) q₀).target)
    {Xy Yy : E2} {lamy : ℝ} (hlam_ne : lamy ≠ 0)
    (hdn_X : fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y Xy = 0)
    (hdn_Y : fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y Yy =
      lamy • fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y Yy)
    (hB'_prop : B' ((extChartAt (𝓡 2) q₀).symm y) =
      (traceEndom B' ((extChartAt (𝓡 2) q₀).symm y) / lamy) • B ((extChartAt (𝓡 2) q₀).symm y)) :
    fderiv ℝ (N' ∘ (extChartAt (𝓡 2) q₀).symm) y Xy = 0 ∧
    fderiv ℝ (N' ∘ (extChartAt (𝓡 2) q₀).symm) y Yy =
      traceEndom B' ((extChartAt (𝓡 2) q₀).symm y) • fderiv ℝ (F' ∘ (extChartAt (𝓡 2) q₀).symm) y Yy := by
  let e := extChartAt (𝓡 2) q₀
  have hBX : B (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y Xy) = 0 := by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y) (B (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y Xy)) = 0 := by
      rw [← hWeing, ← mfderiv_comp_extChartAt_symm hN_c1 q₀ hy, hdn_X]; rfl
    exact inner_self_eq_zero.mp (by rw [← hF_iso (e.symm y), h1]; exact inner_zero_left _)
  have hBY : B (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y Yy) = lamy • mfderiv (𝓡 2) (𝓡 2) e.symm y Yy := by
    have hBY_img : mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y) (B (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y Yy)) =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y) (lamy • mfderiv (𝓡 2) (𝓡 2) e.symm y Yy) := by
      rw [← hWeing, map_smul, ← mfderiv_comp_extChartAt_symm hN_c1 q₀ hy,
        ← mfderiv_comp_extChartAt_symm hF_c1 q₀ hy]
      exact hdn_Y
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y)
        (B (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y Yy) - lamy • mfderiv (𝓡 2) (𝓡 2) e.symm y Yy) = 0 := by
      rw [map_sub, hBY_img, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [← hF_iso (e.symm y), h1]; exact inner_zero_left _))
  constructor
  · rw [mfderiv_comp_extChartAt_symm hN'_c1 q₀ hy, hWeing', hB'_prop,
      ContinuousLinearMap.smul_apply, hBX, smul_zero, map_zero]
    rfl
  · rw [mfderiv_comp_extChartAt_symm hN'_c1 q₀ hy, hWeing', hB'_prop,
      ContinuousLinearMap.smul_apply, hBY, smul_smul, div_mul_cancel₀ _ hlam_ne,
      map_smul, ← mfderiv_comp_extChartAt_symm hF'_c1 q₀ hy]
    rfl

private lemma build_eigenframe_from_pos_diag
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F) (hF'_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F')
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N) (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hF'_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hN_unit : ∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hWeing' : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v))
    (hB_c1 : ∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target)
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B)
    (hB'_sa : IsSelfAdjointEndom B')
    (hB_det : ∀ p, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hB'_det : ∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hdet0 : ∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p) -
      endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    {q₀ : S2}
    (hq₀_flat : q₀ ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ)
    (hq₀_ne : B q₀ ≠ 0)
    {T₀ : E3} (hT₀_norm : ‖T₀‖ = 1)
    {v₀ : TangentSpace (𝓡 2) q₀}
    (hv₀_F : mfderiv (𝓡 2) 𝓘(ℝ, E3) F q₀ v₀ = T₀)
    (hv₀_ker : B q₀ v₀ = 0)
    {p0 p1 : E2 → E2} {r0 r1 : E2 → E3}
    (hp0_c2 : ContDiffOn ℝ 2 p0 (extChartAt (𝓡 2) q₀).target)
    (hp1_c2 : ContDiffOn ℝ 2 p1 (extChartAt (𝓡 2) q₀).target)
    (hr0_c2 : ContDiffOn ℝ 2 r0 (extChartAt (𝓡 2) q₀).target)
    (hr1_c2 : ContDiffOn ℝ 2 r1 (extChartAt (𝓡 2) q₀).target)
    (hdf_inj : ∀ y ∈ (extChartAt (𝓡 2) q₀).target, Function.Injective (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y))
    (hdf_p0 : ∀ y ∈ (extChartAt (𝓡 2) q₀).target, fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (p0 y) = r0 y)
    (hdf_p1 : ∀ y ∈ (extChartAt (𝓡 2) q₀).target, fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (p1 y) = r1 y)
    (hr0_norm : ∀ y ∈ (extChartAt (𝓡 2) q₀).target, ‖r0 y‖ = 1)
    (hr1_norm : ∀ y ∈ (extChartAt (𝓡 2) q₀).target, ‖r1 y‖ = 1)
    (hr01_orth : ∀ y ∈ (extChartAt (𝓡 2) q₀).target, inner ℝ (r0 y) (r1 y) = 0)
    (ha_pos0 : 0 < inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) (extChartAt (𝓡 2) q₀ q₀)
      (p0 (extChartAt (𝓡 2) q₀ q₀))) (r0 (extChartAt (𝓡 2) q₀ q₀))) :
    let e := extChartAt (𝓡 2) q₀
    let f := F ∘ e.symm
    let f' := F' ∘ e.symm
    let n := N ∘ e.symm
    let n' := N' ∘ e.symm
    ∃ (W₀ : Set E2) (X Y : E2 → E2) (lam : E2 → ℝ),
      IsOpen W₀ ∧ e q₀ ∈ W₀ ∧ W₀ ⊆ e.target ∧
      (∀ y ∈ W₀, e.symm y ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ ∧ B (e.symm y) ≠ 0) ∧
      ContDiffOn ℝ 1 X W₀ ∧ ContDiffOn ℝ 1 Y W₀ ∧ ContDiffOn ℝ 1 lam W₀ ∧
      fderiv ℝ f (e q₀) (X (e q₀)) = T₀ ∧
      (∀ y ∈ W₀, Function.Injective (fderiv ℝ f y)) ∧
      (∀ y ∈ W₀, lam y = traceEndom B (e.symm y) ∧ 0 < lam y) ∧
      (∀ y ∈ W₀, ‖fderiv ℝ f y (X y)‖ = 1 ∧ ‖fderiv ℝ f y (Y y)‖ = 1 ∧ ‖fderiv ℝ f' y (Y y)‖ = 1) ∧
      (∀ y ∈ W₀, inner ℝ (fderiv ℝ f y (X y)) (fderiv ℝ f y (Y y)) = 0 ∧
        inner ℝ (fderiv ℝ f y (X y)) (n y) = 0 ∧ inner ℝ (fderiv ℝ f y (Y y)) (n y) = 0) ∧
      (∀ y ∈ W₀, fderiv ℝ n y (X y) = 0 ∧ fderiv ℝ n y (Y y) = lam y • fderiv ℝ f y (Y y) ∧
        ∀ v : E2, inner ℝ (fderiv ℝ n y v) (fderiv ℝ f y (X y)) = 0) ∧
      (∀ y ∈ W₀, fderiv ℝ n' y (X y) = 0 ∧
        fderiv ℝ n' y (Y y) = traceEndom B' (e.symm y) • fderiv ℝ f' y (Y y)) := by
  let Ω : Set S2 := (closure {q : S2 | 0 < gaussCurvature q})ᶜ
  let U : Set S2 := Ω ∩ {q : S2 | B q ≠ 0}
  have hU_open : IsOpen U := by
    have htr_cont : Continuous (traceEndom B) := continuous_traceEndom hB_c1
    have hBne_eq : {q : S2 | B q ≠ 0} = {q : S2 | 0 < traceEndom B q} := by
      ext q; exact (symm_psd_det_nonneg_and_trace hB_sa hB_psd q).2.2
    rw [show U = Ω ∩ {q : S2 | 0 < traceEndom B q} by simp [U, hBne_eq]]
    exact isClosed_closure.isOpen_compl.inter (isOpen_lt continuous_const htr_cont)
  have hK_zero_on_Ω : ∀ q ∈ Ω, gaussCurvature q = 0 := by
    intro q hq
    have hnn : 0 ≤ gaussCurvature q := by
      rw [← hB_det q]; exact (symm_psd_det_nonneg_and_trace hB_sa hB_psd q).1
    have hnotpos : ¬ (0 < gaussCurvature q) := fun hpos => hq (subset_closure hpos)
    linarith
  let e := extChartAt (𝓡 2) q₀
  let y₀ : E2 := e q₀
  have hy₀_tgt : y₀ ∈ e.target := e.map_source (mem_extChartAt_source q₀)
  have hsymm₀ : e.symm y₀ = q₀ := e.left_inv (mem_extChartAt_source q₀)
  have hopen_tgt : IsOpen e.target := isOpen_extChartAt_target q₀
  let f : E2 → E3 := F ∘ e.symm
  let f' : E2 → E3 := F' ∘ e.symm
  let n : E2 → E3 := N ∘ e.symm
  let n' : E2 → E3 := N' ∘ e.symm
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hF'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F' := hF'_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  have hN'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N' := hN'_c2.of_le (by norm_num)
  have hn_c2 : ContDiffOn ℝ 2 n e.target := contDiffOn_comp_extChartAt_symm hN_c2 q₀
  let a : E2 → ℝ := fun y => inner ℝ (fderiv ℝ n y (p0 y)) (r0 y)
  let b : E2 → ℝ := fun y => inner ℝ (fderiv ℝ n y (p0 y)) (r1 y)
  let d : E2 → ℝ := fun y => inner ℝ (fderiv ℝ n y (p1 y)) (r1 y)
  have hdn_c1 : ContDiffOn ℝ 1 (fderiv ℝ n) e.target := hn_c2.fderiv_of_isOpen hopen_tgt (by norm_num)
  have ha_c1 : ContDiffOn ℝ 1 a e.target :=
    (hdn_c1.clm_apply (hp0_c2.of_le (by norm_num))).inner ℝ (hr0_c2.of_le (by norm_num))
  have hb_c1 : ContDiffOn ℝ 1 b e.target :=
    (hdn_c1.clm_apply (hp0_c2.of_le (by norm_num))).inner ℝ (hr1_c2.of_le (by norm_num))
  have hd_c1 : ContDiffOn ℝ 1 d e.target :=
    (hdn_c1.clm_apply (hp1_c2.of_le (by norm_num))).inner ℝ (hr1_c2.of_le (by norm_num))
  let W₀ : Set E2 := e.target ∩ e.symm ⁻¹' U ∩ {y : E2 | 0 < a y}
  have hW₀_open : IsOpen W₀ := by
    have h1 : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
      (continuousOn_extChartAt_symm q₀).isOpen_inter_preimage hopen_tgt hU_open
    have h2 : IsOpen (e.target ∩ {y : E2 | 0 < a y}) :=
      ha_c1.continuousOn.isOpen_inter_preimage hopen_tgt isOpen_Ioi
    convert h1.inter h2 using 1; ext y; simp [W₀]; tauto
  have hy₀_W₀ : y₀ ∈ W₀ := ⟨⟨hy₀_tgt, by show e.symm y₀ ∈ U; rw [hsymm₀]; exact ⟨hq₀_flat, hq₀_ne⟩⟩, ha_pos0⟩
  have hmat : ∀ y ∈ W₀,
      a y + d y = traceEndom B (e.symm y) ∧ 0 < a y + d y ∧ a y * d y - (b y) ^ 2 = 0 ∧
      fderiv ℝ n y (p0 y) = a y • r0 y + b y • r1 y ∧
      fderiv ℝ n y (p1 y) = b y • r0 y + d y • r1 y := by
    intro y hy
    have htd := chart_frame_tr_det hF_c1 hN_c1 hF_iso hWeing hB_sa hB_det q₀ hy.1.1
      (hdf_p0 y hy.1.1) (hdf_p1 y hy.1.1) (hr0_norm y hy.1.1) (hr1_norm y hy.1.1) (hr01_orth y hy.1.1)
    have htr_pos : 0 < a y + d y := by
      rw [htd.1]; exact (symm_psd_det_nonneg_and_trace hB_sa hB_psd _).2.2.mp hy.1.2.2
    have hdet0_y : a y * d y - (b y) ^ 2 = 0 := by
      rw [htd.2, hK_zero_on_Ω (e.symm y) hy.1.2.1]
    have hny_norm : ‖n y‖ = 1 := (hN_unit (e.symm y)).1
    have hdn_orth_n : ∀ u : E2, inner ℝ (fderiv ℝ n y u) (n y) = 0 := fun u =>
      inner_fderiv_n_n_eq_zero hN_c1 hN_unit hWeing q₀ hy.1.1 u
    have hr0_orth_n : inner ℝ (r0 y) (n y) = 0 := by
      rw [← hdf_p0 y hy.1.1]; exact inner_fderiv_f_n_eq_zero hF_c1 hN_unit q₀ hy.1.1 (p0 y)
    have hr1_orth_n : inner ℝ (r1 y) (n y) = 0 := by
      rw [← hdf_p1 y hy.1.1]; exact inner_fderiv_f_n_eq_zero hF_c1 hN_unit q₀ hy.1.1 (p1 y)
    have hdn_p0 : fderiv ℝ n y (p0 y) = a y • r0 y + b y • r1 y := by
      have hexp := orthonormal_three_expand (hr0_norm y hy.1.1) (hr1_norm y hy.1.1)
        hny_norm (hr01_orth y hy.1.1) hr0_orth_n hr1_orth_n (fderiv ℝ n y (p0 y))
      rw [hdn_orth_n (p0 y), zero_smul, add_zero] at hexp; exact hexp
    have hb_symm : inner ℝ (fderiv ℝ n y (p1 y)) (r0 y) = b y := by
      dsimp only [b]
      rw [← hdf_p0 y hy.1.1, ← hdf_p1 y hy.1.1,
        inner_fderiv_n_fderiv_f hF_c1 hN_c1 hF_iso hWeing q₀ hy.1.1 (p1 y) (p0 y),
        inner_fderiv_n_fderiv_f hF_c1 hN_c1 hF_iso hWeing q₀ hy.1.1 (p0 y) (p1 y),
        hB_sa (e.symm y), real_inner_comm]
    have hdn_p1 : fderiv ℝ n y (p1 y) = b y • r0 y + d y • r1 y := by
      have hexp := orthonormal_three_expand (hr0_norm y hy.1.1) (hr1_norm y hy.1.1)
        hny_norm (hr01_orth y hy.1.1) hr0_orth_n hr1_orth_n (fderiv ℝ n y (p1 y))
      rw [hdn_orth_n (p1 y), zero_smul, add_zero, hb_symm] at hexp; exact hexp
    exact ⟨htd.1, htr_pos, hdet0_y, hdn_p0, hdn_p1⟩
  let lam : E2 → ℝ := fun y => a y + d y
  let scl : E2 → ℝ := fun y => (Real.sqrt (a y * lam y))⁻¹
  let X0 : E2 → E2 := fun y => scl y • ((-(b y)) • p0 y + a y • p1 y)
  let Y : E2 → E2 := fun y => scl y • (a y • p0 y + b y • p1 y)
  have hdf_p0' : ∀ y ∈ e.target, fderiv ℝ f y (p0 y) = r0 y := hdf_p0
  have hdf_p1' : ∀ y ∈ e.target, fderiv ℝ f y (p1 y) = r1 y := hdf_p1
  have hrad_pos : ∀ y ∈ W₀, 0 < a y * lam y := fun y hy => mul_pos hy.2 (hmat y hy).2.1
  have hscl_sq : ∀ y ∈ W₀, (scl y) ^ 2 * (a y * lam y) = 1 := fun y hy => by
    dsimp only [scl]
    rw [inv_pow, Real.sq_sqrt (hrad_pos y hy).le, inv_mul_cancel₀ (hrad_pos y hy).ne']
  have hX0_norm : ∀ y ∈ W₀, ‖fderiv ℝ f y (X0 y)‖ = 1 := fun y hy => by
    have hm := hmat y hy
    have hdfX0 : fderiv ℝ f y (X0 y) = scl y • ((-(b y)) • r0 y + a y • r1 y) := by
      simp only [X0, map_smul, map_add, hdf_p0' y hy.1.1, hdf_p1' y hy.1.1]
    have hsq : ‖fderiv ℝ f y (X0 y)‖ ^ 2 = 1 := by
      rw [hdfX0, ← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
        inner_lincomb_orthonormal (hr0_norm y hy.1.1) (hr1_norm y hy.1.1) (hr01_orth y hy.1.1)]
      simp only [conj_trivial]
      have h1 := hm.2.2.1; have h2 := hscl_sq y hy; dsimp only [lam] at h2; nlinarith
    nlinarith [norm_nonneg (fderiv ℝ f y (X0 y))]
  have hY_norm : ∀ y ∈ W₀, ‖fderiv ℝ f y (Y y)‖ = 1 := fun y hy => by
    have hm := hmat y hy
    have hdfY : fderiv ℝ f y (Y y) = scl y • (a y • r0 y + b y • r1 y) := by
      simp only [Y, map_smul, map_add, hdf_p0' y hy.1.1, hdf_p1' y hy.1.1]
    have hsq : ‖fderiv ℝ f y (Y y)‖ ^ 2 = 1 := by
      rw [hdfY, ← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
        inner_lincomb_orthonormal (hr0_norm y hy.1.1) (hr1_norm y hy.1.1) (hr01_orth y hy.1.1)]
      simp only [conj_trivial]
      have h1 := hm.2.2.1; have h2 := hscl_sq y hy; dsimp only [lam] at h2; nlinarith
    nlinarith [norm_nonneg (fderiv ℝ f y (Y y))]
  have hX0Y_orth : ∀ y ∈ W₀, inner ℝ (fderiv ℝ f y (X0 y)) (fderiv ℝ f y (Y y)) = 0 := fun y hy => by
    have hdfX0 : fderiv ℝ f y (X0 y) = scl y • ((-(b y)) • r0 y + a y • r1 y) := by
      simp only [X0, map_smul, map_add, hdf_p0' y hy.1.1, hdf_p1' y hy.1.1]
    have hdfY : fderiv ℝ f y (Y y) = scl y • (a y • r0 y + b y • r1 y) := by
      simp only [Y, map_smul, map_add, hdf_p0' y hy.1.1, hdf_p1' y hy.1.1]
    rw [hdfX0, hdfY, inner_smul_left, inner_smul_right,
      inner_lincomb_orthonormal (hr0_norm y hy.1.1) (hr1_norm y hy.1.1) (hr01_orth y hy.1.1)]
    simp only [conj_trivial]; ring
  have hdn_X0 : ∀ y ∈ W₀, fderiv ℝ n y (X0 y) = 0 := fun y hy => by
    have hm := hmat y hy
    simp only [X0, map_smul, map_add, hm.2.2.2.1, hm.2.2.2.2]
    have hc1 : (-b y * b y + a y * d y) = 0 := by nlinarith [hm.2.2.1]
    have hvec : (-(b y)) • (a y • r0 y + b y • r1 y) + a y • (b y • r0 y + d y • r1 y) = 0 := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      calc (-b y * a y) • r0 y + (-b y * b y) • r1 y + ((a y * b y) • r0 y + (a y * d y) • r1 y)
          = (-b y * a y + a y * b y) • r0 y + (-b y * b y + a y * d y) • r1 y := by
            rw [add_smul, add_smul]; abel
        _ = 0 := by rw [show -b y * a y + a y * b y = 0 by ring, hc1, zero_smul, zero_smul, add_zero]
    rw [hvec, smul_zero]
  have hdn_Y : ∀ y ∈ W₀, fderiv ℝ n y (Y y) = lam y • fderiv ℝ f y (Y y) := fun y hy => by
    have hm := hmat y hy
    have h1 : fderiv ℝ n y (Y y) = scl y • (a y • (a y • r0 y + b y • r1 y) + b y • (b y • r0 y + d y • r1 y)) := by
      simp only [Y, map_smul, map_add, hm.2.2.2.1, hm.2.2.2.2]
    have h2 : fderiv ℝ f y (Y y) = scl y • (a y • r0 y + b y • r1 y) := by
      simp only [Y, map_smul, map_add, hdf_p0' y hy.1.1, hdf_p1' y hy.1.1]
    rw [h1, h2, smul_comm (lam y) (scl y)]
    congr 1
    have hc0 : a y * a y + b y * b y = lam y * a y := by dsimp only [lam]; nlinarith [hm.2.2.1]
    have hc1 : a y * b y + b y * d y = lam y * b y := by dsimp only [lam]; ring
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    calc (a y * a y) • r0 y + (a y * b y) • r1 y + ((b y * b y) • r0 y + (b y * d y) • r1 y)
        = (a y * a y + b y * b y) • r0 y + (a y * b y + b y * d y) • r1 y := by
          rw [add_smul, add_smul]; abel
      _ = (lam y * a y) • r0 y + (lam y * b y) • r1 y := by rw [hc0, hc1]
      _ = lam y • (a y • r0 y + b y • r1 y) := by rw [smul_add, smul_smul, smul_smul]
  -- Align sign of X with T₀ at y₀
  have hn0_norm : ‖n y₀‖ = 1 := by simpa [n, hsymm₀] using (hN_unit q₀).1
  have hT₀_orth_n : inner ℝ T₀ (n y₀) = 0 := by
    rw [real_inner_comm]
    change inner ℝ (N (e.symm y₀)) T₀ = 0
    rw [hsymm₀, ← hv₀_F]; exact (hN_unit q₀).2 v₀
  have hT₀_orth_Y : inner ℝ T₀ (fderiv ℝ f y₀ (Y y₀)) = 0 := by
    have h1 : inner ℝ (fderiv ℝ n y₀ (Y y₀)) T₀ = 0 := by
      have hdn0 : fderiv ℝ n y₀ (Y y₀) =
          mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y₀) (B (e.symm y₀) (mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (Y y₀))) := by
        dsimp only [n, e]; rw [mfderiv_comp_extChartAt_symm hN_c1 q₀ hy₀_tgt, hWeing]
      have haux : ∀ (q' : S2) (_ : q' = q₀) (u : TangentSpace (𝓡 2) q'),
          inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F q' (B q' u)) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F q₀ v₀) = 0 := by
        rintro q' rfl u; rw [hF_iso q', hB_sa q', hv₀_ker, inner_zero_right]
      rw [hdn0, ← hv₀_F]
      exact haux (e.symm y₀) hsymm₀ _
    rw [hdn_Y y₀ hy₀_W₀, inner_smul_left] at h1
    simp only [conj_trivial] at h1
    rw [real_inner_comm]
    exact (mul_eq_zero.mp h1).resolve_left (hmat y₀ hy₀_W₀).2.1.ne'
  have hX0_eq_pm : fderiv ℝ f y₀ (X0 y₀) = T₀ ∨ fderiv ℝ f y₀ (X0 y₀) = -T₀ := by
    refine unit_orth_two_eq_or_neg (hY_norm y₀ hy₀_W₀) hT₀_norm hn0_norm
      (by rw [real_inner_comm]; exact hT₀_orth_Y)
      (inner_fderiv_f_n_eq_zero hF_c1 hN_unit q₀ hy₀_tgt (Y y₀))
      hT₀_orth_n (hX0_norm y₀ hy₀_W₀) (hX0Y_orth y₀ hy₀_W₀)
      (inner_fderiv_f_n_eq_zero hF_c1 hN_unit q₀ hy₀_tgt (X0 y₀))
  let sgn : ℝ := if fderiv ℝ f y₀ (X0 y₀) = T₀ then 1 else -1
  let X : E2 → E2 := fun y => sgn • X0 y
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hX_T₀ : fderiv ℝ f y₀ (X y₀) = T₀ := by
    dsimp only [X, sgn]; split_ifs with h
    · rw [map_smul, one_smul, h]
    · rcases hX0_eq_pm with h1 | h2
      · exact False.elim (h h1)
      · rw [map_smul, h2]; simp
  have hdn_X : ∀ y ∈ W₀, fderiv ℝ n y (X y) = 0 := fun y hy => by
    simp [X, map_smul, hdn_X0 y hy]
  have hlam_c1 : ContDiffOn ℝ 1 lam W₀ := (ha_c1.add hd_c1).mono (fun y hy => hy.1.1)
  have hscl_c1 : ContDiffOn ℝ 1 scl W₀ := by
    have hprod : ContDiffOn ℝ 1 (fun y => a y * lam y) W₀ :=
      (ha_c1.mono (fun y hy => hy.1.1)).mul hlam_c1
    exact (hprod.sqrt (fun y hy => (hrad_pos y hy).ne')).inv
      (fun y hy => (Real.sqrt_pos.mpr (hrad_pos y hy)).ne')
  have hb_neg_c1 : ContDiffOn ℝ 1 (fun y => -(b y)) W₀ := (hb_c1.mono (fun y hy => hy.1.1)).neg
  have hX0_c1 : ContDiffOn ℝ 1 X0 W₀ :=
    hscl_c1.smul
      ((hb_neg_c1.smul ((hp0_c2.of_le (by norm_num)).mono (fun y hy => hy.1.1))).add
       ((ha_c1.mono (fun y hy => hy.1.1)).smul ((hp1_c2.of_le (by norm_num)).mono (fun y hy => hy.1.1))))
  have hX_c1 : ContDiffOn ℝ 1 X W₀ := hX0_c1.const_smul sgn
  have hY_c1 : ContDiffOn ℝ 1 Y W₀ :=
    hscl_c1.smul
      (((ha_c1.mono (fun y hy => hy.1.1)).smul ((hp0_c2.of_le (by norm_num)).mono (fun y hy => hy.1.1))).add
       ((hb_c1.mono (fun y hy => hy.1.1)).smul ((hp1_c2.of_le (by norm_num)).mono (fun y hy => hy.1.1))))
  have hB'_prop : ∀ y ∈ W₀, B' (e.symm y) = (traceEndom B' (e.symm y) / lam y) • B (e.symm y) := by
    intro y hy
    dsimp only [lam]
    rw [(hmat y hy).1]
    exact rank1_proportional_of_det_zero hB_sa hB_psd hB'_sa
      (by rw [hB_det, hK_zero_on_Ω (e.symm y) hy.1.2.1])
      (by rw [hB'_det, hK_zero_on_Ω (e.symm y) hy.1.2.1])
      (hdet0 (e.symm y)) hy.1.2.2
  have hBX_zero : ∀ y ∈ W₀, B (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y (X y)) = 0 := by
    intro y hy
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y) (B (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y (X y))) = 0 := by
      rw [← hWeing, ← mfderiv_comp_extChartAt_symm hN_c1 q₀ hy.1.1, hdn_X y hy]
      rfl
    exact inner_self_eq_zero.mp (by rw [← hF_iso (e.symm y), h1]; exact inner_zero_left _)
  refine ⟨W₀, X, Y, lam, hW₀_open, hy₀_W₀, fun y hy => hy.1.1, fun y hy => hy.1.2,
    hX_c1, hY_c1, hlam_c1, hX_T₀, fun y hy => hdf_inj y hy.1.1,
    fun y hy => ⟨(hmat y hy).1, (hmat y hy).2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, hY_norm y hy, ?_⟩
    · have hsm : fderiv ℝ f y (X y) = sgn • fderiv ℝ f y (X0 y) := map_smul _ _ _
      rw [hsm, norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul, hX0_norm y hy]
    · have hsq : ‖fderiv ℝ f' y (Y y)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_fderiv_chart_eq hF'_c1 hF'_iso q₀ hy.1.1 (Y y) (Y y),
          ← inner_fderiv_chart_eq hF_c1 hF_iso q₀ hy.1.1 (Y y) (Y y),
          real_inner_self_eq_norm_sq, hY_norm y hy]; norm_num
      nlinarith [norm_nonneg (fderiv ℝ f' y (Y y))]
  · intro y hy
    refine ⟨?_, inner_fderiv_f_n_eq_zero hF_c1 hN_unit q₀ hy.1.1 (X y),
      inner_fderiv_f_n_eq_zero hF_c1 hN_unit q₀ hy.1.1 (Y y)⟩
    have hsm : fderiv ℝ f y (X y) = sgn • fderiv ℝ f y (X0 y) := map_smul _ _ _
    rw [hsm, inner_smul_left, hX0Y_orth y hy, mul_zero]
  · intro y hy
    refine ⟨hdn_X y hy, hdn_Y y hy, fun v => ?_⟩
    rw [inner_fderiv_n_fderiv_f hF_c1 hN_c1 hF_iso hWeing q₀ hy.1.1 v (X y),
      hB_sa (e.symm y), hBX_zero y hy, inner_zero_right]
  · intro y hy
    exact eigenframe_B'_action hF_c1 hF'_c1 hN_c1 hN'_c1 hF_iso hWeing hWeing' q₀ hy.1.1
      (hmat y hy).2.1.ne' (hdn_X y hy) (hdn_Y y hy) (hB'_prop y hy)

private lemma exists_local_eigenframe
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F) (hF'_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F')
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N) (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hF'_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hN_unit : ∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hWeing' : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v))
    (hB_c1 : ∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target)
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B)
    (hB'_sa : IsSelfAdjointEndom B')
    (hB_det : ∀ p, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hB'_det : ∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hdet0 : ∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p) -
      endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    {q₀ : S2}
    (hq₀_flat : q₀ ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ)
    (hq₀_ne : B q₀ ≠ 0)
    {T₀ : E3} (hT₀_norm : ‖T₀‖ = 1)
    {v₀ : TangentSpace (𝓡 2) q₀}
    (hv₀_F : mfderiv (𝓡 2) 𝓘(ℝ, E3) F q₀ v₀ = T₀)
    (hv₀_ker : B q₀ v₀ = 0) :
    let e := extChartAt (𝓡 2) q₀
    let f := F ∘ e.symm
    let f' := F' ∘ e.symm
    let n := N ∘ e.symm
    let n' := N' ∘ e.symm
    ∃ (W₀ : Set E2) (X Y : E2 → E2) (lam : E2 → ℝ),
      IsOpen W₀ ∧ e q₀ ∈ W₀ ∧ W₀ ⊆ e.target ∧
      (∀ y ∈ W₀, e.symm y ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ ∧ B (e.symm y) ≠ 0) ∧
      ContDiffOn ℝ 1 X W₀ ∧ ContDiffOn ℝ 1 Y W₀ ∧ ContDiffOn ℝ 1 lam W₀ ∧
      fderiv ℝ f (e q₀) (X (e q₀)) = T₀ ∧
      (∀ y ∈ W₀, Function.Injective (fderiv ℝ f y)) ∧
      (∀ y ∈ W₀, lam y = traceEndom B (e.symm y) ∧ 0 < lam y) ∧
      (∀ y ∈ W₀, ‖fderiv ℝ f y (X y)‖ = 1 ∧ ‖fderiv ℝ f y (Y y)‖ = 1 ∧ ‖fderiv ℝ f' y (Y y)‖ = 1) ∧
      (∀ y ∈ W₀, inner ℝ (fderiv ℝ f y (X y)) (fderiv ℝ f y (Y y)) = 0 ∧
        inner ℝ (fderiv ℝ f y (X y)) (n y) = 0 ∧ inner ℝ (fderiv ℝ f y (Y y)) (n y) = 0) ∧
      (∀ y ∈ W₀, fderiv ℝ n y (X y) = 0 ∧ fderiv ℝ n y (Y y) = lam y • fderiv ℝ f y (Y y) ∧
        ∀ v : E2, inner ℝ (fderiv ℝ n y v) (fderiv ℝ f y (X y)) = 0) ∧
      (∀ y ∈ W₀, fderiv ℝ n' y (X y) = 0 ∧
        fderiv ℝ n' y (Y y) = traceEndom B' (e.symm y) • fderiv ℝ f' y (Y y)) := by
  obtain ⟨v0, v1, u0, u1, hv0_c2, hv1_c2, hu0_c2, hu1_c2, hdf_inj, hdf_v0, hdf_v1,
    hu0_norm, hu1_norm, hu01_orth⟩ := gram_schmidt_chart hF_c3 hF_iso q₀
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  have hy₀_tgt : extChartAt (𝓡 2) q₀ q₀ ∈ (extChartAt (𝓡 2) q₀).target :=
    (extChartAt (𝓡 2) q₀).map_source (mem_extChartAt_source q₀)
  have hsymm₀ : (extChartAt (𝓡 2) q₀).symm (extChartAt (𝓡 2) q₀ q₀) = q₀ :=
    (extChartAt (𝓡 2) q₀).left_inv (mem_extChartAt_source q₀)
  have htr_pos0 : 0 < inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) (extChartAt (𝓡 2) q₀ q₀)
        (v0 (extChartAt (𝓡 2) q₀ q₀))) (u0 (extChartAt (𝓡 2) q₀ q₀)) +
      inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) (extChartAt (𝓡 2) q₀ q₀)
        (v1 (extChartAt (𝓡 2) q₀ q₀))) (u1 (extChartAt (𝓡 2) q₀ q₀)) := by
    have h := (chart_frame_tr_det hF_c1 hN_c1 hF_iso hWeing hB_sa hB_det q₀ hy₀_tgt
      (hdf_v0 _ hy₀_tgt) (hdf_v1 _ hy₀_tgt) (hu0_norm _ hy₀_tgt) (hu1_norm _ hy₀_tgt)
      (hu01_orth _ hy₀_tgt)).1
    rw [h, hsymm₀]
    exact (symm_psd_det_nonneg_and_trace hB_sa hB_psd q₀).2.2.mp hq₀_ne
  by_cases ha0 : 0 < inner ℝ (fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) (extChartAt (𝓡 2) q₀ q₀)
      (v0 (extChartAt (𝓡 2) q₀ q₀))) (u0 (extChartAt (𝓡 2) q₀ q₀))
  · exact build_eigenframe_from_pos_diag hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso hN_unit
      hWeing hWeing' hB_c1 hB_sa hB_psd hB'_sa hB_det hB'_det hdet0 hq₀_flat hq₀_ne
      hT₀_norm hv₀_F hv₀_ker hv0_c2 hv1_c2 hu0_c2 hu1_c2 hdf_inj hdf_v0 hdf_v1
      hu0_norm hu1_norm hu01_orth ha0
  · exact build_eigenframe_from_pos_diag hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso hN_unit
      hWeing hWeing' hB_c1 hB_sa hB_psd hB'_sa hB_det hB'_det hdet0 hq₀_flat hq₀_ne
      hT₀_norm hv₀_F hv₀_ker hv1_c2 hv0_c2 hu1_c2 hu0_c2 hdf_inj hdf_v1 hdf_v0
      hu1_norm hu0_norm (fun y hy => by rw [real_inner_comm]; exact hu01_orth y hy) (by linarith)

private lemma local_ruling_step
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F)
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N) (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_unit : ∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hB'_sa : IsSelfAdjointEndom B') (hB'_psd : IsPosSemidefEndom B')
    {q₀ : S2} {T₀ : E3} (hT₀_norm : ‖T₀‖ = 1)
    {W₀ : Set E2} (_hW₀_open : IsOpen W₀)
    (hy₀_W₀ : extChartAt (𝓡 2) q₀ q₀ ∈ W₀)
    (hW₀_sub : W₀ ⊆ (extChartAt (𝓡 2) q₀).target)
    (hW₀_U : ∀ y ∈ W₀, (extChartAt (𝓡 2) q₀).symm y ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ ∧
      B ((extChartAt (𝓡 2) q₀).symm y) ≠ 0)
    {X Y : E2 → E2} {lam : E2 → ℝ}
    (hX_T₀ : fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) (extChartAt (𝓡 2) q₀ q₀) (X (extChartAt (𝓡 2) q₀ q₀)) = T₀)
    (hdf_inj : ∀ y ∈ W₀, Function.Injective (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y))
    (hlam_spec : ∀ y ∈ W₀, lam y = traceEndom B ((extChartAt (𝓡 2) q₀).symm y) ∧ 0 < lam y)
    (hnorms : ∀ y ∈ W₀, ‖fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (X y)‖ = 1 ∧
      ‖fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y)‖ = 1 ∧
      ‖fderiv ℝ (F' ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y)‖ = 1)
    (horths : ∀ y ∈ W₀,
      inner ℝ (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (X y)) (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y)) = 0 ∧
      inner ℝ (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (X y)) ((N ∘ (extChartAt (𝓡 2) q₀).symm) y) = 0 ∧
      inner ℝ (fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y)) ((N ∘ (extChartAt (𝓡 2) q₀).symm) y) = 0)
    (hdn_spec : ∀ y ∈ W₀, fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y (X y) = 0 ∧
      fderiv ℝ (N ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y) = lam y • fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y))
    (hdn'_spec : ∀ y ∈ W₀, fderiv ℝ (N' ∘ (extChartAt (𝓡 2) q₀).symm) y (X y) = 0 ∧
      fderiv ℝ (N' ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y) =
        traceEndom B' ((extChartAt (𝓡 2) q₀).symm y) • fderiv ℝ (F' ∘ (extChartAt (𝓡 2) q₀).symm) y (Y y))
    {α : E2 × ℝ → E2} {r₂ ε κ : ℝ} (hr₂_pos : 0 < r₂)
    (hT'_eq : fderiv ℝ (fun z => fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) z (X z))
      (extChartAt (𝓡 2) q₀ q₀) (Y (extChartAt (𝓡 2) q₀ q₀)) =
      κ • fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) (extChartAt (𝓡 2) q₀ q₀) (Y (extChartAt (𝓡 2) q₀ q₀)))
    (hTβ_deriv : HasDerivAt (fun (s : ℝ) => fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm)
      (extChartAt (𝓡 2) q₀ q₀ + s • Y (extChartAt (𝓡 2) q₀ q₀))
      (X (extChartAt (𝓡 2) q₀ q₀ + s • Y (extChartAt (𝓡 2) q₀ q₀))))
      (fderiv ℝ (fun z => fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) z (X z))
        (extChartAt (𝓡 2) q₀ q₀) (Y (extChartAt (𝓡 2) q₀ q₀))) 0)
    (hα_in_W₀ : ∀ x ∈ closedBall (extChartAt (𝓡 2) q₀ q₀) r₂, ∀ u ∈ Icc (-ε) ε, α (x, u) ∈ W₀)
    (htraj_props : ∀ x ∈ closedBall (extChartAt (𝓡 2) q₀ q₀) r₂, ∀ u ∈ Icc (-ε) ε,
      (N ∘ (extChartAt (𝓡 2) q₀).symm) (α (x, u)) = (N ∘ (extChartAt (𝓡 2) q₀).symm) x ∧
      (N' ∘ (extChartAt (𝓡 2) q₀).symm) (α (x, u)) = (N' ∘ (extChartAt (𝓡 2) q₀).symm) x ∧
      fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) (α (x, u)) (X (α (x, u))) =
        fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) x (X x) ∧
      (F ∘ (extChartAt (𝓡 2) q₀).symm) (α (x, u)) =
        (F ∘ (extChartAt (𝓡 2) q₀).symm) x + u • fderiv ℝ (F ∘ (extChartAt (𝓡 2) q₀).symm) x (X x))
    {u : ℝ} (hu_icc : u ∈ Icc (-ε) ε)
    (hαβ_cont : ContinuousAt (fun (s : ℝ) => α (extChartAt (𝓡 2) q₀ q₀ + s • Y (extChartAt (𝓡 2) q₀ q₀), u)) 0) :
    let ηu := (extChartAt (𝓡 2) q₀).symm (α (extChartAt (𝓡 2) q₀ q₀, u))
    ηu ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ ∧
    B ηu ≠ 0 ∧
    F ηu = F q₀ + u • T₀ ∧
    N ηu = N q₀ ∧
    (∃ v : TangentSpace (𝓡 2) ηu, mfderiv (𝓡 2) 𝓘(ℝ, E3) F ηu v = T₀ ∧ B ηu v = 0) ∧
    (traceEndom B ηu)⁻¹ = (traceEndom B q₀)⁻¹ + (κ / traceEndom B q₀) * u ∧
    traceEndom B' ηu / traceEndom B ηu = traceEndom B' q₀ / traceEndom B q₀ := by
  let e := extChartAt (𝓡 2) q₀
  let y₀ : E2 := e q₀
  have hsymm₀ : e.symm y₀ = q₀ := e.left_inv (mem_extChartAt_source q₀)
  have hopen_tgt : IsOpen e.target := isOpen_extChartAt_target q₀
  let f : E2 → E3 := F ∘ e.symm
  let n : E2 → E3 := N ∘ e.symm
  let n' : E2 → E3 := N' ∘ e.symm
  have hf_c3 : ContDiffOn ℝ 3 f e.target := contDiffOn_comp_extChartAt_symm hF_c3 q₀
  have hn_c2 : ContDiffOn ℝ 2 n e.target := contDiffOn_comp_extChartAt_symm hN_c2 q₀
  have hn'_c2 : ContDiffOn ℝ 2 n' e.target := contDiffOn_comp_extChartAt_symm hN'_c2 q₀
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  let V₀ : E3 := fderiv ℝ f y₀ (Y y₀)
  let β : ℝ → E2 := fun s => y₀ + s • Y y₀
  have hβ0 : β 0 = y₀ := by simp [β]
  let T_fn : E2 → E3 := fun z => fderiv ℝ f z (X z)
  have hy₀_W₀' : y₀ ∈ W₀ := hy₀_W₀
  have hβ_deriv : HasDerivAt β (Y y₀) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • Y y₀) (Y y₀) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Y y₀)
    exact h1.const_add y₀
  have hT₀V₀ : inner ℝ T₀ V₀ = 0 := by
    have h := (horths y₀ hy₀_W₀').1; rwa [hX_T₀] at h
  have hT₀n₀ : inner ℝ T₀ (n y₀) = 0 := by
    have h := (horths y₀ hy₀_W₀').2.1; rwa [hX_T₀] at h
  have hV₀_norm : ‖V₀‖ = 1 := (hnorms y₀ hy₀_W₀').2.1
  have hn0_norm : ‖n y₀‖ = 1 := by simpa [n, hsymm₀] using (hN_unit q₀).1
  let proj : E3 →L[ℝ] E2 :=
    (innerSL ℝ T₀).smulRight (X y₀) + (innerSL ℝ V₀).smulRight (Y y₀)
  set y_u : E2 := α (y₀, u)
  have hy_u_W₀ : y_u ∈ W₀ := hα_in_W₀ y₀ (mem_closedBall_self hr₂_pos.le) u hu_icc
  have htp := htraj_props y₀ (mem_closedBall_self hr₂_pos.le) u hu_icc
  have hnu : n y_u = n y₀ := htp.1
  have hdfXu : fderiv ℝ f y_u (X y_u) = T₀ := htp.2.2.1.trans hX_T₀
  have hfu : f y_u = f y₀ + u • T₀ := by dsimp only [f, e]; rw [htp.2.2.2, hX_T₀]
  have hex_v : ∃ v : TangentSpace (𝓡 2) (e.symm y_u),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y_u) v = T₀ ∧ B (e.symm y_u) v = 0 := by
    refine ⟨mfderiv (𝓡 2) (𝓡 2) e.symm y_u (X y_u), ?_, ?_⟩
    · rw [← mfderiv_comp_extChartAt_symm hF_c1 q₀ (hW₀_sub hy_u_W₀), hdfXu]
    · have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y_u)
          (B (e.symm y_u) (mfderiv (𝓡 2) (𝓡 2) e.symm y_u (X y_u))) = 0 := by
        rw [← hWeing, ← mfderiv_comp_extChartAt_symm hN_c1 q₀ (hW₀_sub hy_u_W₀), (hdn_spec y_u hy_u_W₀).1]
        rfl
      exact inner_self_eq_zero.mp (by rw [← hF_iso (e.symm y_u), h1]; exact inner_zero_left _)
  have hdfYu_pm : fderiv ℝ f y_u (Y y_u) = V₀ ∨ fderiv ℝ f y_u (Y y_u) = -V₀ := by
    refine unit_orth_two_eq_or_neg hT₀_norm hV₀_norm hn0_norm
      hT₀V₀ hT₀n₀ (horths y₀ hy₀_W₀').2.2 (hnorms y_u hy_u_W₀).2.1 ?_ ?_
    · rw [← hdfXu, real_inner_comm]; exact (horths y_u hy_u_W₀).1
    · rw [← hnu]; exact (horths y_u hy_u_W₀).2.2
  let σ : ℝ := if fderiv ℝ f y_u (Y y_u) = V₀ then 1 else -1
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hdfYu_eq : fderiv ℝ f y_u (Y y_u) = σ • V₀ := by
    dsimp only [σ]; split_ifs with h
    · rw [one_smul, h]
    · rcases hdfYu_pm with h1 | h2
      · exact False.elim (h h1)
      · rw [neg_one_smul, h2]
  let L_u : E2 →L[ℝ] E2 := proj.comp (fderiv ℝ f y_u)
  have hLu_inj : Function.Injective L_u := by
    intro z₁ z₂ heq
    have hz : L_u (z₁ - z₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    have hdfz : fderiv ℝ f y_u (z₁ - z₂) =
        inner ℝ (fderiv ℝ f y_u (z₁ - z₂)) T₀ • T₀ +
        inner ℝ (fderiv ℝ f y_u (z₁ - z₂)) V₀ • V₀ := by
      have hexp := orthonormal_three_expand hT₀_norm hV₀_norm hn0_norm
        hT₀V₀ hT₀n₀ (horths y₀ hy₀_W₀').2.2 (fderiv ℝ f y_u (z₁ - z₂))
      have horth_n : inner ℝ (fderiv ℝ f y_u (z₁ - z₂)) (n y₀) = 0 := by
        rw [← hnu]; exact inner_fderiv_f_n_eq_zero hF_c1 hN_unit q₀ (hW₀_sub hy_u_W₀) (z₁ - z₂)
      rw [horth_n, zero_smul, add_zero] at hexp; exact hexp
    have hπz : inner ℝ (fderiv ℝ f y_u (z₁ - z₂)) T₀ • X y₀ +
        inner ℝ (fderiv ℝ f y_u (z₁ - z₂)) V₀ • Y y₀ = 0 := by
      have h1 : inner ℝ T₀ (fderiv ℝ f y_u (z₁ - z₂)) • X y₀ +
          inner ℝ V₀ (fderiv ℝ f y_u (z₁ - z₂)) • Y y₀ = 0 := by
        simpa [L_u, proj, innerSL_apply_apply] using hz
      rwa [real_inner_comm (fderiv ℝ f y_u (z₁ - z₂)) T₀,
        real_inner_comm (fderiv ℝ f y_u (z₁ - z₂)) V₀] at h1
    have happly := congr_arg (fderiv ℝ f y₀) hπz
    rw [map_add, map_smul, map_smul, map_zero, hX_T₀] at happly
    rw [← hdfz] at happly
    exact sub_eq_zero.mp (hdf_inj y_u hy_u_W₀ (by rw [map_zero]; exact happly))
  have hLu_bij : Function.Bijective L_u.toLinearMap :=
    ⟨hLu_inj, LinearMap.injective_iff_surjective.mp hLu_inj⟩
  let Le_u : E2 ≃L[ℝ] E2 := (LinearEquiv.ofBijective L_u.toLinearMap hLu_bij).toContinuousLinearEquiv
  have hLe_coe : (Le_u : E2 →L[ℝ] E2) = L_u := by ext v; rfl
  have hπf_c3 : ContDiffAt ℝ 3 (proj ∘ f) y_u :=
    proj.contDiff.contDiffAt.comp y_u (hf_c3.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy_u_W₀)))
  have hπf_fderiv : fderiv ℝ (proj ∘ f) y_u = L_u :=
    (proj.hasFDerivAt.comp y_u
      ((hf_c3.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy_u_W₀))).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hstrict : HasStrictFDerivAt (proj ∘ f) (Le_u : E2 →L[ℝ] E2) y_u := by
    rw [hLe_coe, ← hπf_fderiv]
    exact hπf_c3.hasStrictFDerivAt (by norm_num)
  have hβ_cb : ∀ᶠ s in 𝓝 (0 : ℝ), β s ∈ closedBall y₀ r₂ :=
    hβ_deriv.continuousAt.eventually (by rw [hβ0]; exact closedBall_mem_nhds y₀ hr₂_pos)
  have hαβ_cont' : ContinuousAt (fun s : ℝ => α (β s, u)) 0 := hαβ_cont
  have hev_linv : ∀ᶠ s in 𝓝 (0 : ℝ),
      α (β s, u) = hstrict.localInverse (proj ∘ f) Le_u y_u (proj (f (β s) + u • T_fn (β s))) := by
    have hinv_ev : ∀ᶠ y in 𝓝 (α (β 0, u)),
        hstrict.localInverse (proj ∘ f) Le_u y_u ((proj ∘ f) y) = y := by
      rw [hβ0]; exact hstrict.eventually_left_inverse
    have h1 := hαβ_cont'.eventually hinv_ev
    filter_upwards [h1, hβ_cb] with s hs_inv hs_cb
    have hfa : (proj ∘ f) (α (β s, u)) = proj (f (β s) + u • T_fn (β s)) := by
      simp only [Function.comp_apply]
      congr 1
      exact (htraj_props (β s) hs_cb u hu_icc).2.2.2
    rw [← hfa]
    exact hs_inv.symm
  have hrhs_diff : DifferentiableAt ℝ
      (fun s => hstrict.localInverse (proj ∘ f) Le_u y_u (proj (f (β s) + u • T_fn (β s)))) 0 := by
    have hf_d0 : DifferentiableAt ℝ f y₀ :=
      (hf_c3.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy₀_W₀'))).differentiableAt (by norm_num)
    rw [← hβ0] at hf_d0
    have hfβ_d : DifferentiableAt ℝ (f ∘ β) 0 := hf_d0.comp 0 hβ_deriv.differentiableAt
    have hlin_d : DifferentiableAt ℝ (fun s => f (β s) + u • T_fn (β s)) 0 :=
      hfβ_d.add (hTβ_deriv.differentiableAt.const_smul u)
    have hπlin_d : DifferentiableAt ℝ (fun s => proj (f (β s) + u • T_fn (β s))) 0 :=
      proj.differentiableAt.comp 0 hlin_d
    have hval0 : proj (f (β 0) + u • T_fn (β 0)) = (proj ∘ f) y_u := by
      simp only [hβ0, Function.comp_apply, hfu, show T_fn y₀ = T₀ from hX_T₀]
    have hinv_d : DifferentiableAt ℝ (hstrict.localInverse (proj ∘ f) Le_u y_u)
        (proj (f (β 0) + u • T_fn (β 0))) := by
      rw [hval0]; exact hstrict.to_localInverse.differentiableAt
    exact hinv_d.comp 0 hπlin_d
  have hψ_diff : DifferentiableAt ℝ (fun s => α (β s, u)) 0 :=
    hrhs_diff.congr_of_eventuallyEq hev_linv
  set w_u : E2 := deriv (fun s => α (β s, u)) 0
  have hψ_deriv : HasDerivAt (fun s => α (β s, u)) w_u 0 := hψ_diff.hasDerivAt
  have hψ0 : α (β 0, u) = y_u := by simp [hβ0, y_u]
  have hdf_wu : fderiv ℝ f y_u w_u = (1 + κ * u) • V₀ := by
    have hfd : HasFDerivAt f (fderiv ℝ f y_u) y_u :=
      ((hf_c3.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy_u_W₀))).differentiableAt (by norm_num)).hasFDerivAt
    rw [← hψ0] at hfd
    have hlhs : HasDerivAt (fun s => f (α (β s, u))) (fderiv ℝ f y_u w_u) 0 := by
      have hc := hfd.comp_hasDerivAt 0 hψ_deriv; rwa [hψ0] at hc
    have hfd0 : HasFDerivAt f (fderiv ℝ f y₀) y₀ :=
      ((hf_c3.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy₀_W₀'))).differentiableAt (by norm_num)).hasFDerivAt
    rw [← hβ0] at hfd0
    have hfβ_has : HasDerivAt (f ∘ β) V₀ 0 := by
      have hc := hfd0.comp_hasDerivAt 0 hβ_deriv; rwa [hβ0] at hc
    have hrhs_has : HasDerivAt (fun s => f (β s) + u • T_fn (β s))
        (V₀ + u • fderiv ℝ T_fn y₀ (Y y₀)) 0 :=
      hfβ_has.add (hTβ_deriv.const_smul u)
    have hrhs_eq : HasDerivAt (fun s => f (α (β s, u))) (V₀ + u • fderiv ℝ T_fn y₀ (Y y₀)) 0 := by
      refine hrhs_has.congr_of_eventuallyEq ?_
      filter_upwards [hβ_cb] with s hs using (htraj_props (β s) hs u hu_icc).2.2.2
    rw [hlhs.unique hrhs_eq, hT'_eq, smul_smul, add_smul, one_smul, mul_comm u κ]
  have hwu_eq : w_u = (σ * (1 + κ * u)) • Y y_u := by
    apply hdf_inj y_u hy_u_W₀
    rw [hdf_wu, map_smul, hdfYu_eq, smul_smul, mul_comm σ (1 + κ * u), mul_assoc, hσ_sq, mul_one]
  have hlam_eq : (1 + κ * u) * lam y_u = lam y₀ := by
    have hnd_u : HasFDerivAt n (fderiv ℝ n y_u) y_u :=
      ((hn_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy_u_W₀))).differentiableAt (by norm_num)).hasFDerivAt
    rw [← hψ0] at hnd_u
    have hlhs : HasDerivAt (fun s => n (α (β s, u))) (fderiv ℝ n y_u w_u) 0 := by
      have hc := hnd_u.comp_hasDerivAt 0 hψ_deriv; rwa [hψ0] at hc
    have hnd_0 : HasFDerivAt n (fderiv ℝ n y₀) y₀ :=
      ((hn_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy₀_W₀'))).differentiableAt (by norm_num)).hasFDerivAt
    rw [← hβ0] at hnd_0
    have hrhs0 : HasDerivAt (n ∘ β) (fderiv ℝ n y₀ (Y y₀)) 0 := by
      have hc := hnd_0.comp_hasDerivAt 0 hβ_deriv; rwa [hβ0] at hc
    have hrhs : HasDerivAt (fun s => n (α (β s, u))) (fderiv ℝ n y₀ (Y y₀)) 0 := by
      refine hrhs0.congr_of_eventuallyEq ?_
      filter_upwards [hβ_cb] with s hs using (htraj_props (β s) hs u hu_icc).1
    have hEq := hlhs.unique hrhs
    rw [hwu_eq, map_smul, (hdn_spec y_u hy_u_W₀).2, hdfYu_eq, (hdn_spec y₀ hy₀_W₀').2] at hEq
    have hEq2 : ((1 + κ * u) * lam y_u) • V₀ = lam y₀ • V₀ := by
      have h1 : σ * (1 + κ * u) * lam y_u * σ = (1 + κ * u) * lam y_u := by
        calc σ * (1 + κ * u) * lam y_u * σ = (σ * σ) * ((1 + κ * u) * lam y_u) := by ring
          _ = (1 + κ * u) * lam y_u := by rw [hσ_sq, one_mul]
      rw [smul_smul, smul_smul, h1] at hEq
      exact hEq
    have hdot := congr_arg (fun w => inner ℝ w V₀) hEq2
    rw [inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hV₀_norm] at hdot
    simpa using hdot
  have hmu_eq : (1 + κ * u) * traceEndom B' (e.symm y_u) = traceEndom B' q₀ := by
    have hn'd_u : HasFDerivAt n' (fderiv ℝ n' y_u) y_u :=
      ((hn'_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy_u_W₀))).differentiableAt (by norm_num)).hasFDerivAt
    rw [← hψ0] at hn'd_u
    have hlhs : HasDerivAt (fun s => n' (α (β s, u))) (fderiv ℝ n' y_u w_u) 0 := by
      have hc := hn'd_u.comp_hasDerivAt 0 hψ_deriv; rwa [hψ0] at hc
    have hn'd_0 : HasFDerivAt n' (fderiv ℝ n' y₀) y₀ :=
      ((hn'_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy₀_W₀'))).differentiableAt (by norm_num)).hasFDerivAt
    rw [← hβ0] at hn'd_0
    have hrhs0 : HasDerivAt (n' ∘ β) (fderiv ℝ n' y₀ (Y y₀)) 0 := by
      have hc := hn'd_0.comp_hasDerivAt 0 hβ_deriv; rwa [hβ0] at hc
    have hrhs : HasDerivAt (fun s => n' (α (β s, u))) (fderiv ℝ n' y₀ (Y y₀)) 0 := by
      refine hrhs0.congr_of_eventuallyEq ?_
      filter_upwards [hβ_cb] with s hs using (htraj_props (β s) hs u hu_icc).2.1
    have hEq := hlhs.unique hrhs
    rw [hwu_eq, map_smul, (hdn'_spec y_u hy_u_W₀).2, (hdn'_spec y₀ hy₀_W₀').2, hsymm₀] at hEq
    have hnorm := congr_arg norm hEq
    rw [norm_smul, norm_smul, norm_smul, (hnorms y_u hy_u_W₀).2.2, (hnorms y₀ hy₀_W₀').2.2,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, hσ_abs, one_mul] at hnorm
    have h1ku_pos : 0 < 1 + κ * u := by
      nlinarith [(hlam_spec y_u hy_u_W₀).2, (hlam_spec y₀ hy₀_W₀').2]
    have hmu_u_nn : 0 ≤ traceEndom B' (e.symm y_u) := (symm_psd_det_nonneg_and_trace hB'_sa hB'_psd _).2.1
    have hmu_0_nn : 0 ≤ traceEndom B' q₀ := (symm_psd_det_nonneg_and_trace hB'_sa hB'_psd q₀).2.1
    rw [abs_of_pos h1ku_pos, abs_of_nonneg hmu_u_nn, abs_of_nonneg hmu_0_nn] at hnorm
    exact hnorm
  have htr_u : traceEndom B (e.symm y_u) = lam y_u := (hlam_spec y_u hy_u_W₀).1.symm
  have htr_0 : traceEndom B q₀ = lam y₀ := by
    have := (hlam_spec y₀ hy₀_W₀').1; rw [hsymm₀] at this; exact this.symm
  have hlam_u_pos : 0 < lam y_u := (hlam_spec y_u hy_u_W₀).2
  have hlam_0_pos : 0 < lam y₀ := (hlam_spec y₀ hy₀_W₀').2
  have h1ku_pos : 0 < 1 + κ * u := by
    have hmul : 0 < (1 + κ * u) * lam y_u := by rw [hlam_eq]; exact hlam_0_pos
    exact pos_of_mul_pos_left hmul hlam_u_pos.le
  refine ⟨(hW₀_U y_u hy_u_W₀).1, (hW₀_U y_u hy_u_W₀).2,
    by change F (e.symm y_u) = F q₀ + u • T₀; rw [show F (e.symm y_u) = f y_u from rfl, hfu]; simp only [f, Function.comp_apply, hsymm₀],
    by change N (e.symm y_u) = N q₀; rw [show N (e.symm y_u) = n y_u from rfl, hnu]; simp only [n, Function.comp_apply, hsymm₀], hex_v, ?_, ?_⟩
  · rw [htr_u, htr_0]
    have h1 : (lam y_u)⁻¹ = (1 + κ * u) / lam y₀ := by
      rw [eq_div_iff hlam_0_pos.ne', ← hlam_eq, mul_comm (lam y_u)⁻¹, mul_assoc,
        mul_inv_cancel₀ hlam_u_pos.ne', mul_one]
    rw [h1]
    ring
  · rw [htr_u, htr_0, div_eq_div_iff hlam_u_pos.ne' hlam_0_pos.ne']
    apply mul_left_cancel₀ h1ku_pos.ne'
    calc (1 + κ * u) * (traceEndom B' (e.symm y_u) * lam y₀)
        = ((1 + κ * u) * traceEndom B' (e.symm y_u)) * lam y₀ := by ring
      _ = traceEndom B' q₀ * ((1 + κ * u) * lam y_u) := by rw [hmu_eq, ← hlam_eq]
      _ = (1 + κ * u) * (traceEndom B' q₀ * lam y_u) := by ring

private lemma local_ruling_analysis
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F) (hF'_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F')
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N) (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hF'_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hN_unit : ∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hWeing' : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v))
    (hB_c1 : ∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target)
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B)
    (hB'_sa : IsSelfAdjointEndom B') (hB'_psd : IsPosSemidefEndom B')
    (hB_det : ∀ p, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hB'_det : ∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hdet0 : ∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p) -
      endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    {q₀ : S2}
    (hq₀_flat : q₀ ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ)
    (hq₀_ne : B q₀ ≠ 0)
    {T₀ : E3} (hT₀_norm : ‖T₀‖ = 1)
    {v₀ : TangentSpace (𝓡 2) q₀}
    (hv₀_F : mfderiv (𝓡 2) 𝓘(ℝ, E3) F q₀ v₀ = T₀)
    (hv₀_ker : B q₀ v₀ = 0) :
    ∃ (ε : ℝ) (κ : ℝ) (η : ℝ → S2),
      0 < ε ∧ η 0 = q₀ ∧
      ∀ u ∈ Ioo (-ε) ε,
        η u ∈ (closure {q : S2 | 0 < gaussCurvature q})ᶜ ∧
        B (η u) ≠ 0 ∧
        F (η u) = F q₀ + u • T₀ ∧
        N (η u) = N q₀ ∧
        (∃ v : TangentSpace (𝓡 2) (η u), mfderiv (𝓡 2) 𝓘(ℝ, E3) F (η u) v = T₀ ∧ B (η u) v = 0) ∧
        (traceEndom B (η u))⁻¹ = (traceEndom B q₀)⁻¹ + (κ / traceEndom B q₀) * u ∧
        traceEndom B' (η u) / traceEndom B (η u) = traceEndom B' q₀ / traceEndom B q₀ := by
  let e := extChartAt (𝓡 2) q₀
  let y₀ : E2 := e q₀
  have hsymm₀ : e.symm y₀ = q₀ := e.left_inv (mem_extChartAt_source q₀)
  have hopen_tgt : IsOpen e.target := isOpen_extChartAt_target q₀
  let f : E2 → E3 := F ∘ e.symm
  let f' : E2 → E3 := F' ∘ e.symm
  let n : E2 → E3 := N ∘ e.symm
  let n' : E2 → E3 := N' ∘ e.symm
  have hf_c3 : ContDiffOn ℝ 3 f e.target := contDiffOn_comp_extChartAt_symm hF_c3 q₀
  have hn_c2 : ContDiffOn ℝ 2 n e.target := contDiffOn_comp_extChartAt_symm hN_c2 q₀
  have hn'_c2 : ContDiffOn ℝ 2 n' e.target := contDiffOn_comp_extChartAt_symm hN'_c2 q₀
  have hdf_c2 : ContDiffOn ℝ 2 (fderiv ℝ f) e.target := hf_c3.fderiv_of_isOpen hopen_tgt (by norm_num)
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  obtain ⟨W₀, X, Y, lam, hW₀_open, hy₀_W₀, hW₀_sub, hW₀_U, hX_c1, hY_c1, hlam_c1,
    hX_T₀, hdf_inj, hlam_spec, hnorms, horths, hdn_spec, hdn'_spec⟩ :=
    exists_local_eigenframe hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso hN_unit hWeing hWeing'
      hB_c1 hB_sa hB_psd hB'_sa hB_det hB'_det hdet0 hq₀_flat hq₀_ne hT₀_norm hv₀_F hv₀_ker
  have hcod : ∀ y ∈ W₀, fderiv ℝ (fun z => fderiv ℝ f z (X z)) y (X y) = 0 := fun y hy =>
    codazzi_straight_line hW₀_open (hf_c3.mono hW₀_sub) (hn_c2.mono hW₀_sub)
      hX_c1 hY_c1 hlam_c1 (fun z hz => (hnorms z hz).1) (fun z hz => (hnorms z hz).2.1)
      (fun z _ => (hN_unit (e.symm z)).1) (fun z hz => (horths z hz).1)
      (fun z hz => (horths z hz).2.1) (fun z hz => (horths z hz).2.2)
      (fun z hz => (hdn_spec z hz).1) (fun z hz => (hdn_spec z hz).2.1)
      (fun z hz => (hdn_spec z hz).2.2) (fun z hz => (hlam_spec z hz).2) hy
  -- Picard-Lindelöf local continuous flow α of X near y₀
  have hX_at₀ : ContDiffAt ℝ 1 X y₀ := hX_c1.contDiffAt (hW₀_open.mem_nhds hy₀_W₀)
  obtain ⟨ε₀, hε₀, aPL, rPL, LPL, KPL, hrPL, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hX_at₀
  obtain ⟨α, hα_ode, hα_cont⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hα_at0 : ContinuousWithinAt α (closedBall y₀ (rPL : ℝ) ×ˢ Icc (0 - ε₀) (0 + ε₀)) (y₀, 0) :=
    hα_cont (y₀, 0) ⟨mem_closedBall_self rPL.coe_nonneg, ⟨by linarith, by linarith⟩⟩
  have hα_00 : α (y₀, 0) = y₀ := (hα_ode y₀ (mem_closedBall_self rPL.coe_nonneg)).1
  have hpre : α ⁻¹' W₀ ∈ 𝓝[closedBall y₀ (rPL : ℝ) ×ˢ Icc (0 - ε₀) (0 + ε₀)] (y₀, 0) :=
    hα_at0 (hW₀_open.mem_nhds (by rwa [hα_00]))
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hpre
  obtain ⟨S, hS_nhds, hS_sub⟩ := hpre
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hS_nhds
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := hS_nhds
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hS₁
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.mem_nhds_iff.mp hS₂
  let r₂ : ℝ := min (rPL : ℝ) (r₁ / 2)
  let ε : ℝ := min (ε₀ / 2) (ε₁ / 2)
  have hr₂_pos : 0 < r₂ := lt_min hrPL (half_pos hr₁_pos)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hε₁_pos)
  have hα_in_W₀ : ∀ x ∈ closedBall y₀ r₂, ∀ u ∈ Icc (-ε) ε, α (x, u) ∈ W₀ := by
    intro x hx u hu
    have hx_pl : x ∈ closedBall y₀ (rPL : ℝ) := closedBall_subset_closedBall (min_le_left _ _) hx
    have hx_S₁ : x ∈ S₁ := hr₁_sub (by
      rw [mem_ball]; have := mem_closedBall.mp hx; linarith [min_le_right (rPL : ℝ) (r₁ / 2)])
    have hu_pl : u ∈ Icc (0 - ε₀) (0 + ε₀) := ⟨by linarith [hu.1, min_le_left (ε₀ / 2) (ε₁ / 2)],
      by linarith [hu.2, min_le_left (ε₀ / 2) (ε₁ / 2)]⟩
    have hu_S₂ : u ∈ S₂ := hε₁_sub (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hu.1, hu.2, min_le_right (ε₀ / 2) (ε₁ / 2)])
    exact hS_sub ⟨hS₁₂ ⟨hx_S₁, hu_S₂⟩, ⟨hx_pl, hu_pl⟩⟩
  have hα_deriv : ∀ x ∈ closedBall y₀ r₂, ∀ u ∈ Icc (-ε) ε,
      HasDerivAt (fun t => α (x, t)) (X (α (x, u))) u := by
    intro x hx u hu
    have hx_pl : x ∈ closedBall y₀ (rPL : ℝ) := closedBall_subset_closedBall (min_le_left _ _) hx
    have hu_ioo : u ∈ Ioo (0 - ε₀) (0 + ε₀) := ⟨by linarith [hu.1, min_le_left (ε₀ / 2) (ε₁ / 2)],
      by linarith [hu.2, min_le_left (ε₀ / 2) (ε₁ / 2)]⟩
    exact ((hα_ode x hx_pl).2 u (Ioo_subset_Icc_self hu_ioo)).hasDerivAt (Icc_mem_nhds hu_ioo.1 hu_ioo.2)
  have htraj_props : ∀ x ∈ closedBall y₀ r₂, ∀ u ∈ Icc (-ε) ε,
      n (α (x, u)) = n x ∧ n' (α (x, u)) = n' x ∧
      fderiv ℝ f (α (x, u)) (X (α (x, u))) = fderiv ℝ f x (X x) ∧
      f (α (x, u)) = f x + u • fderiv ℝ f x (X x) := by
    intro x hx u hu
    have hx0 : α (x, 0) = x := (hα_ode x (closedBall_subset_closedBall (min_le_left _ _) hx)).1
    have hn_const : n (α (x, u)) = n x := by
      have h := const_of_hasDerivAt_zero_Icc hε_pos (φ := fun t => n (α (x, t))) (fun t ht => by
        have hW := hα_in_W₀ x hx t ht
        have hnd := (hn_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hW))).differentiableAt (by norm_num)
        have hc := hnd.hasFDerivAt.comp_hasDerivAt t (hα_deriv x hx t ht)
        rwa [(hdn_spec _ hW).1] at hc) hu
      rwa [hx0] at h
    have hn'_const : n' (α (x, u)) = n' x := by
      have h := const_of_hasDerivAt_zero_Icc hε_pos (φ := fun t => n' (α (x, t))) (fun t ht => by
        have hW := hα_in_W₀ x hx t ht
        have hnd := (hn'_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hW))).differentiableAt (by norm_num)
        have hc := hnd.hasFDerivAt.comp_hasDerivAt t (hα_deriv x hx t ht)
        rwa [(hdn'_spec _ hW).1] at hc) hu
      rwa [hx0] at h
    have hdfX_all : ∀ t ∈ Icc (-ε) ε, fderiv ℝ f (α (x, t)) (X (α (x, t))) = fderiv ℝ f x (X x) := by
      intro t ht
      have h := const_of_hasDerivAt_zero_Icc hε_pos
        (φ := fun τ => fderiv ℝ f (α (x, τ)) (X (α (x, τ)))) (fun τ hτ => by
          have hW := hα_in_W₀ x hx τ hτ
          have hdf_d := (hdf_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hW))).differentiableAt (by norm_num)
          have hX_d := (hX_c1.contDiffAt (hW₀_open.mem_nhds hW)).differentiableAt one_ne_zero
          have hcomb := (hdf_d.clm_apply hX_d).hasFDerivAt.comp_hasDerivAt τ (hα_deriv x hx τ hτ)
          rwa [hcod _ hW] at hcomb) ht
      rwa [hx0] at h
    have hf_aff : f (α (x, u)) = f x + u • fderiv ℝ f x (X x) := by
      have h0 := const_of_hasDerivAt_zero_Icc hε_pos
        (φ := fun t => f (α (x, t)) - t • fderiv ℝ f x (X x)) (fun t ht => by
          have hW := hα_in_W₀ x hx t ht
          have hfd := (hf_c3.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hW))).differentiableAt (by norm_num)
          have hc1 : HasDerivAt (fun τ => f (α (x, τ))) (fderiv ℝ f (α (x, t)) (X (α (x, t)))) t :=
            hfd.hasFDerivAt.comp_hasDerivAt t (hα_deriv x hx t ht)
          have hc2 : HasDerivAt (fun τ : ℝ => τ • fderiv ℝ f x (X x)) (fderiv ℝ f x (X x)) t := by
            simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x (X x))
          rw [hdfX_all t ht] at hc1
          have hsub : HasDerivAt (fun τ => f (α (x, τ)) - τ • fderiv ℝ f x (X x))
              (fderiv ℝ f x (X x) - fderiv ℝ f x (X x)) t := hc1.sub hc2
          rwa [sub_self] at hsub) hu
      rw [hx0, zero_smul, sub_zero] at h0
      exact eq_add_of_sub_eq h0
    exact ⟨hn_const, hn'_const, hdfX_all u hu, hf_aff⟩
  let V₀ : E3 := fderiv ℝ f y₀ (Y y₀)
  let β : ℝ → E2 := fun s => y₀ + s • Y y₀
  have hβ0 : β 0 = y₀ := by simp [β]
  let T_fn : E2 → E3 := fun z => fderiv ℝ f z (X z)
  have hy₀_W₀' : y₀ ∈ W₀ := hy₀_W₀
  have hT_fn_diff : DifferentiableAt ℝ T_fn y₀ :=
    ((hdf_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy₀_W₀'))).differentiableAt (by norm_num)).clm_apply
      ((hX_c1.contDiffAt (hW₀_open.mem_nhds hy₀_W₀')).differentiableAt one_ne_zero)
  have hβ_deriv : HasDerivAt β (Y y₀) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • Y y₀) (Y y₀) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Y y₀)
    exact h1.const_add y₀
  have hTβ_deriv : HasDerivAt (T_fn ∘ β) (fderiv ℝ T_fn y₀ (Y y₀)) 0 := by
    have h := hT_fn_diff.hasFDerivAt
    rw [← hβ0] at h
    have hc := h.comp_hasDerivAt 0 hβ_deriv
    rwa [hβ0] at hc
  let T' : E3 := fderiv ℝ T_fn y₀ (Y y₀)
  let κ : ℝ := inner ℝ T' V₀
  have hT₀V₀ : inner ℝ T₀ V₀ = 0 := by
    have h := (horths y₀ hy₀_W₀').1; rwa [hX_T₀] at h
  have hT₀n₀ : inner ℝ T₀ (n y₀) = 0 := by
    have h := (horths y₀ hy₀_W₀').2.1; rwa [hX_T₀] at h
  have hV₀_norm : ‖V₀‖ = 1 := (hnorms y₀ hy₀_W₀').2.1
  have hn0_norm : ‖n y₀‖ = 1 := by simpa [n, hsymm₀] using (hN_unit q₀).1
  have hT'_eq : T' = κ • V₀ := by
    have hβ_in : ∀ᶠ s in 𝓝 (0 : ℝ), β s ∈ W₀ :=
      hβ_deriv.continuousAt.eventually (hW₀_open.mem_nhds (by rwa [hβ0]))
    have hT'_T₀ : inner ℝ T' T₀ = 0 := by
      have hd := hTβ_deriv.inner ℝ hTβ_deriv
      have h1 : HasDerivAt (fun s => inner ℝ (T_fn (β s)) (T_fn (β s))) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hβ_in] with s hs
        rw [real_inner_self_eq_norm_sq, (hnorms (β s) hs).1]; norm_num
      have hEq := hd.unique h1
      simp only [Function.comp_apply, hβ0] at hEq
      have hT0' : T_fn y₀ = T₀ := hX_T₀
      rw [hT0', real_inner_comm T' T₀] at hEq
      linarith
    have hT'_n : inner ℝ T' (n y₀) = 0 := by
      have hn_d := (hn_c2.contDiffAt (hopen_tgt.mem_nhds (hW₀_sub hy₀_W₀'))).differentiableAt (by norm_num)
      have hn_d' := hn_d.hasFDerivAt; rw [← hβ0] at hn_d'
      have hnβ := hn_d'.comp_hasDerivAt 0 hβ_deriv
      rw [hβ0] at hnβ
      have hd := hTβ_deriv.inner ℝ hnβ
      have h0 : HasDerivAt (fun s => inner ℝ (T_fn (β s)) (n (β s))) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hβ_in] with s hs using (horths (β s) hs).2.1
      have hEq := hd.unique h0
      simp only [Function.comp_apply, hβ0] at hEq
      rw [show T_fn y₀ = T₀ from hX_T₀, (hdn_spec y₀ hy₀_W₀').2.1, inner_smul_right, hT₀V₀,
        mul_zero, zero_add] at hEq
      exact hEq
    have hexp := orthonormal_three_expand hT₀_norm hV₀_norm hn0_norm
      hT₀V₀ hT₀n₀ (horths y₀ hy₀_W₀').2.2 T'
    rw [hT'_T₀, hT'_n] at hexp
    simpa [κ, V₀] using hexp
  refine ⟨ε, κ, fun u => e.symm (α (y₀, u)), hε_pos, by dsimp only; rw [hα_00, hsymm₀], ?_⟩
  intro u hu
  have hαβ_cont : ContinuousAt (fun s => α (β s, u)) 0 := by
    have hmem : (y₀, u) ∈ closedBall y₀ (rPL : ℝ) ×ˢ Icc (0 - ε₀) (0 + ε₀) :=
      ⟨mem_closedBall_self rPL.coe_nonneg,
        ⟨by linarith [hu.1, min_le_left (ε₀ / 2) (ε₁ / 2)],
         by linarith [hu.2, min_le_left (ε₀ / 2) (ε₁ / 2)]⟩⟩
    have hnhds_prod : closedBall y₀ (rPL : ℝ) ×ˢ Icc (0 - ε₀) (0 + ε₀) ∈ 𝓝 (y₀, u) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (closedBall_mem_nhds y₀ hrPL)
        (Icc_mem_nhds (by linarith [hu.1, min_le_left (ε₀ / 2) (ε₁ / 2)])
          (by linarith [hu.2, min_le_left (ε₀ / 2) (ε₁ / 2)]))
    have hc : ContinuousAt α (y₀, u) := (hα_cont (y₀, u) hmem).continuousAt hnhds_prod
    have hβu : ContinuousAt (fun s : ℝ => (β s, u)) 0 :=
      hβ_deriv.continuousAt.prodMk continuousAt_const
    have hβu0 : (β 0, u) = (y₀, u) := by simp [hβ0]
    rw [← hβu0] at hc
    exact ContinuousAt.comp (f := fun s : ℝ => (β s, u)) (g := α) hc hβu
  exact local_ruling_step hF_c3 hN_c2 hN'_c2 hF_iso hN_unit hWeing hB'_sa hB'_psd hT₀_norm
    hW₀_open hy₀_W₀ hW₀_sub hW₀_U hX_T₀ hdf_inj hlam_spec hnorms horths
    (fun y hy => ⟨(hdn_spec y hy).1, (hdn_spec y hy).2.1⟩) hdn'_spec
    hr₂_pos hT'_eq hTβ_deriv hα_in_W₀ htraj_props (Ioo_subset_Icc_self hu) hαβ_cont

/-! Section 4: Real-interval helpers (locally constant / locally affine on `[0, T)`) -/

private lemma locally_const_on_Ico {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hloc : ∀ t₁ ∈ Ico 0 T, ∃ ε > 0, ∀ t ∈ Ico 0 T, |t - t₁| < ε → g t = g t₁) :
    ∀ t ∈ Ico 0 T, g t = g 0 := by
  let S : Set (Ico 0 T) := {x | g x.1 = g 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t₁, ht₁⟩ ht₁S
    obtain ⟨ε, hε, hεg⟩ := hloc t₁ ht₁
    rw [Metric.mem_nhds_iff]
    refine ⟨ε, hε, ?_⟩
    rintro ⟨t, ht⟩ hdist
    have habs : |t - t₁| < ε := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    exact (hεg t ht habs).trans ht₁S
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t₁, ht₁⟩ ht₁Sc
    obtain ⟨ε, hε, hεg⟩ := hloc t₁ ht₁
    rw [Metric.mem_nhds_iff]
    refine ⟨ε, hε, ?_⟩
    rintro ⟨t, ht⟩ hdist heq
    have habs : |t - t₁| < ε := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    exact ht₁Sc ((hεg t ht habs).symm.trans heq)
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hne : S.Nonempty := ⟨⟨0, ⟨le_rfl, hT⟩⟩, rfl⟩
  have hconn : IsConnected (Ico 0 T) := ⟨⟨0, ⟨le_rfl, hT⟩⟩, isPreconnected_Ico⟩
  have : ConnectedSpace (Ico 0 T) := Subtype.connectedSpace hconn
  have huniv : S = Set.univ := hclopen.eq_univ hne
  intro t ht
  have : (⟨t, ht⟩ : Ico 0 T) ∈ S := by rw [huniv]; trivial
  exact this

private lemma locally_affine_on_Ico {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hloc : ∀ t₁ ∈ Ico 0 T, ∃ ε > 0, ∃ b : ℝ, ∀ t ∈ Ico 0 T, |t - t₁| < ε →
      g t = g t₁ + b * (t - t₁)) :
    ∃ b : ℝ, ∀ t ∈ Ico 0 T, g t = g 0 + b * t := by
  have hud : UniqueDiffOn ℝ (Ico 0 T) := uniqueDiffOn_Ico (0 : ℝ) T
  have hhas : ∀ t₁ ∈ Ico 0 T, ∃ ε > 0, ∃ b : ℝ, ∀ t₂ ∈ Ico 0 T, |t₂ - t₁| < ε →
      HasDerivWithinAt g b (Ico 0 T) t₂ := by
    intro t₁ ht₁
    obtain ⟨ε, hε, b, hb⟩ := hloc t₁ ht₁
    refine ⟨ε, hε, b, fun t₂ ht₂ hdist => ?_⟩
    have hlin : HasDerivWithinAt (fun t => g t₁ + b * (t - t₁)) b (Ico 0 T) t₂ := by
      have h1 : HasDerivAt (fun t : ℝ => b * (t - t₁)) b t₂ := by
        simpa using ((hasDerivAt_id t₂).sub_const t₁).const_mul b
      exact (h1.const_add (g t₁)).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq_of_mem ?_ ht₂
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨Ico 0 T ∩ Metric.ball t₁ ε,
      inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hdist)),
      fun t ht => hb t ht.1 (by simpa [Metric.mem_ball, Real.dist_eq] using ht.2)⟩
  let slope : ℝ → ℝ := fun t => derivWithin g (Ico 0 T) t
  have hslope_loc : ∀ t₁ ∈ Ico 0 T, ∃ ε > 0, ∀ t ∈ Ico 0 T, |t - t₁| < ε → slope t = slope t₁ := by
    intro t₁ ht₁
    obtain ⟨ε, hε, b, hb⟩ := hhas t₁ ht₁
    refine ⟨ε, hε, fun t ht hdist => ?_⟩
    have h1 : slope t = b := (hb t ht hdist).derivWithin (hud t ht)
    have h2 : slope t₁ = b := (hb t₁ ht₁ (by simpa using hε)).derivWithin (hud t₁ ht₁)
    rw [h1, h2]
  have hslope_const : ∀ t ∈ Ico 0 T, slope t = slope 0 := locally_const_on_Ico hT hslope_loc
  set b₀ := slope 0
  refine ⟨b₀, fun t ht => ?_⟩
  let h : ℝ → ℝ := fun s => g s - b₀ * s
  have hh_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt h 0 (Ico 0 T) s := by
    intro s hs
    obtain ⟨ε, hε, b, hb⟩ := hhas s hs
    have hgs : HasDerivWithinAt g b (Ico 0 T) s := hb s hs (by simpa using hε)
    have hbeq : b = b₀ := by
      rw [← hgs.derivWithin (hud s hs)]
      exact hslope_const s hs
    rw [hbeq] at hgs
    have hlin : HasDerivWithinAt (fun x : ℝ => b₀ * x) b₀ (Ico 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul b₀).hasDerivWithinAt
    have hsub : HasDerivWithinAt (fun x : ℝ => g x - b₀ * x) (b₀ - b₀) (Ico 0 T) s := hgs.sub hlin
    simpa [h] using hsub
  have hdiff : DifferentiableOn ℝ h (Ico 0 T) := fun s hs => (hh_deriv s hs).differentiableWithinAt
  have hzero : ∀ s ∈ Ico 0 T, fderivWithin ℝ h (Ico 0 T) s = 0 := by
    intro s hs
    rw [(hh_deriv s hs).hasFDerivWithinAt.fderivWithin (hud s hs)]
    simp
  have heq := (convex_Ico 0 T).is_const_of_fderivWithin_eq_zero hdiff hzero ht ⟨le_rfl, hT⟩
  dsimp only [h] at heq
  linarith

/-! Section 5: Endpoint kernel-vector limit and main maximal ruling proof -/

private lemma limit_ker_vector_at_endpoint
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F N : S2 → E3} {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F) (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N)
    (hF_iso : ∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_unit : ∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWeing : ∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    {T₀ : E3} {qseq : ℕ → S2} {qstar : S2}
    (hq_tendsto : Tendsto qseq atTop (nhds qstar))
    (hq_ker : ∀ k : ℕ, ∃ v : TangentSpace (𝓡 2) (qseq k),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F (qseq k) v = T₀ ∧ B (qseq k) v = 0) :
    ∃ vstar : TangentSpace (𝓡 2) qstar,
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F qstar vstar = T₀ ∧ B qstar vstar = 0 := by
  let e := extChartAt (𝓡 2) qstar
  let ystar := e qstar
  have hystar_tgt : ystar ∈ e.target := e.map_source (mem_extChartAt_source qstar)
  have hsymm_star : e.symm ystar = qstar := e.left_inv (mem_extChartAt_source qstar)
  let f : E2 → E3 := F ∘ e.symm
  let n : E2 → E3 := N ∘ e.symm
  have hf_c3' : ContDiffOn ℝ 3 f e.target := contDiffOn_comp_extChartAt_symm hF_c3 qstar
  have hn_c2' : ContDiffOn ℝ 2 n e.target := contDiffOn_comp_extChartAt_symm hN_c2 qstar
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  obtain ⟨v0, v1, u0, u1, hv0_c2, hv1_c2, hu0_c2, hu1_c2, _, hdf_v0, hdf_v1,
    hu0_norm, hu1_norm, hu01_orth⟩ := gram_schmidt_chart hF_c3 hF_iso qstar
  let umap : E2 → E2 := fun y => inner ℝ T₀ (u0 y) • v0 y + inner ℝ T₀ (u1 y) • v1 y
  have hopen_t : IsOpen e.target := isOpen_extChartAt_target qstar
  have hdf_cont : ContinuousOn (fderiv ℝ f) e.target :=
    (hf_c3'.fderiv_of_isOpen hopen_t (m := 2) (by norm_num)).continuousOn
  have hdn_cont : ContinuousOn (fderiv ℝ n) e.target :=
    (hn_c2'.fderiv_of_isOpen hopen_t (m := 1) (by norm_num)).continuousOn
  have humap_cont : ContinuousOn umap e.target := by
    have h0 : ContinuousOn (fun y => inner ℝ T₀ (u0 y)) e.target :=
      (continuousOn_const.inner (𝕜 := ℝ) hu0_c2.continuousOn)
    have h1 : ContinuousOn (fun y => inner ℝ T₀ (u1 y)) e.target :=
      (continuousOn_const.inner (𝕜 := ℝ) hu1_c2.continuousOn)
    exact (h0.smul hv0_c2.continuousOn).add (h1.smul hv1_c2.continuousOn)
  have hev_src : ∀ᶠ k in atTop, qseq k ∈ e.source :=
    hq_tendsto.eventually (extChartAt_source_mem_nhds (I := 𝓡 2) qstar)
  have hyk_tendsto : Tendsto (fun k => e (qseq k)) atTop (nhds ystar) :=
    (continuousAt_extChartAt qstar).tendsto.comp hq_tendsto
  have hdf_v0' : ∀ y ∈ e.target, fderiv ℝ f y (v0 y) = u0 y := hdf_v0
  have hdf_v1' : ∀ y ∈ e.target, fderiv ℝ f y (v1 y) = u1 y := hdf_v1
  have hdf_umap_ev : ∀ᶠ k in atTop,
      fderiv ℝ f (e (qseq k)) (umap (e (qseq k))) = T₀ ∧
      fderiv ℝ n (e (qseq k)) (umap (e (qseq k))) = 0 := by
    filter_upwards [hev_src] with k hk
    set qk := qseq k
    set yk := e qk
    have hyk_tgt : yk ∈ e.target := e.map_source hk
    have hsyk : e.symm yk = qk := e.left_inv hk
    obtain ⟨vk, hvkF, hvkker⟩ := hq_ker k
    have hu0_N : inner ℝ (u0 yk) (N qk) = 0 := by
      rw [← hsyk, ← hdf_v0 yk hyk_tgt]
      exact inner_fderiv_f_n_eq_zero hF_c1 hN_unit qstar hyk_tgt (v0 yk)
    have hu1_N : inner ℝ (u1 yk) (N qk) = 0 := by
      rw [← hsyk, ← hdf_v1 yk hyk_tgt]
      exact inner_fderiv_f_n_eq_zero hF_c1 hN_unit qstar hyk_tgt (v1 yk)
    have hT₀_N : inner ℝ T₀ (N qk) = 0 := by
      rw [real_inner_comm, ← hvkF]; exact (hN_unit qk).2 vk
    have hT₀_exp := orthonormal_three_expand (hu0_norm yk hyk_tgt) (hu1_norm yk hyk_tgt)
      (hN_unit qk).1 (hu01_orth yk hyk_tgt) hu0_N hu1_N T₀
    rw [hT₀_N, zero_smul, add_zero] at hT₀_exp
    have hdf_u : fderiv ℝ f yk (umap yk) = T₀ := by
      dsimp only [umap]
      rw [map_add, map_smul, map_smul, hdf_v0' yk hyk_tgt, hdf_v1' yk hyk_tgt]
      exact hT₀_exp.symm
    have haux_inj : ∀ (q' : S2) (_ : q' = qk) (u : TangentSpace (𝓡 2) q'),
        mfderiv (𝓡 2) 𝓘(ℝ, E3) F q' u = T₀ →
        mfderiv (𝓡 2) 𝓘(ℝ, E3) N q' u = 0 := by
      rintro q' rfl u huF
      have hdiff : mfderiv (𝓡 2) 𝓘(ℝ, E3) F qk (u - vk) = 0 := by
        rw [map_sub, huF, hvkF]; exact sub_self _
      have hueq : u = vk := sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [← hF_iso qk, hdiff]; exact inner_zero_left _))
      rw [hueq, hWeing, hvkker, map_zero]; rfl
    have hdn_u : fderiv ℝ n yk (umap yk) = 0 := by
      dsimp only [n, e]
      rw [mfderiv_comp_extChartAt_symm hN_c1 qstar hyk_tgt]
      apply haux_inj (e.symm yk) hsyk
      rw [← mfderiv_comp_extChartAt_symm hF_c1 qstar hyk_tgt]
      exact hdf_u
    exact ⟨hdf_u, hdn_u⟩
  have hdf_lim : fderiv ℝ f ystar (umap ystar) = T₀ := by
    have hcont : ContinuousAt (fun y => fderiv ℝ f y (umap y)) ystar :=
      (hdf_cont.clm_apply humap_cont).continuousAt (hopen_t.mem_nhds hystar_tgt)
    have h1 := hcont.tendsto.comp hyk_tendsto
    have h2 : Tendsto (fun k => fderiv ℝ f (e (qseq k)) (umap (e (qseq k)))) atTop (nhds T₀) :=
      tendsto_const_nhds.congr' (hdf_umap_ev.mono fun k hk => hk.1.symm)
    exact tendsto_nhds_unique h1 h2
  have hdn_lim : fderiv ℝ n ystar (umap ystar) = 0 := by
    have hcont : ContinuousAt (fun y => fderiv ℝ n y (umap y)) ystar :=
      (hdn_cont.clm_apply humap_cont).continuousAt (hopen_t.mem_nhds hystar_tgt)
    have h1 := hcont.tendsto.comp hyk_tendsto
    have h2 : Tendsto (fun k => fderiv ℝ n (e (qseq k)) (umap (e (qseq k)))) atTop (nhds 0) :=
      tendsto_const_nhds.congr' (hdf_umap_ev.mono fun k hk => hk.2.symm)
    exact tendsto_nhds_unique h1 h2
  have haux_star : ∀ (q' : S2) (_ : q' = qstar) (u : TangentSpace (𝓡 2) q'),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F q' u = T₀ →
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N q' u = 0 →
      ∃ vstar : TangentSpace (𝓡 2) qstar,
        mfderiv (𝓡 2) 𝓘(ℝ, E3) F qstar vstar = T₀ ∧ B qstar vstar = 0 := by
    rintro q' rfl u huF huN
    refine ⟨u, huF, ?_⟩
    rw [hWeing] at huN
    exact inner_self_eq_zero.mp (by rw [← hF_iso q', huN]; exact inner_zero_left _)
  dsimp only [f, n, e] at hdf_lim hdn_lim
  exact haux_star ((extChartAt (𝓡 2) qstar).symm ystar) hsymm_star
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) qstar).symm ystar (umap ystar))
    (by rw [← mfderiv_comp_extChartAt_symm hF_c1 qstar hystar_tgt]; exact hdf_lim)
    (by rw [← mfderiv_comp_extChartAt_symm hN_c1 qstar hystar_tgt]; exact hdn_lim)

end OMA.P_mo_283568_R1_H2_R1_H3_R1_H3

open OMA.S_mo_283568 OMA.P_mo_283568_R1_H2_R1_H3_R1_H3
  Bundle Filter Topology Set Metric
open scoped Bundle ContDiff Manifold

theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H3_R1.H3 := by
  intro _ _ K F F' N N' B B' _ hF_inj _ hF_c3 hF'_c3 hN_c2 hN'_c2
    hF_iso hF'_iso hN_unit _ hWeing hWeing' hB_c1 hB'_c1
    hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det hdet0 hcl p hp_ne
  by_cases hp_cl : p ∈ closure {q : S2 | 0 < gaussCurvature q}
  · exact hcl p hp_cl
  let Ω : Set S2 := (closure {q : S2 | 0 < gaussCurvature q})ᶜ
  have hp_Ω : p ∈ Ω := hp_cl
  have hK_zero_on_Ω : ∀ q ∈ Ω, gaussCurvature q = 0 := by
    intro q hq
    have hnn : 0 ≤ gaussCurvature q := by
      rw [← hB_det q]; exact (symm_psd_det_nonneg_and_trace hB_sa hB_psd q).1
    have hnotpos : ¬ (0 < gaussCurvature q) := fun hpos => hq (subset_closure hpos)
    linarith
  obtain ⟨v₀, hv₀_norm, hv₀_ker⟩ :=
    exists_unit_ker_of_det_zero hB_sa hB_psd (by rw [hB_det, hK_zero_on_Ω p hp_Ω])
  let T₀ : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v₀
  have hT₀_norm : ‖T₀‖ = 1 := by
    have hsq : ‖T₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v₀) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v₀) = 1
      rw [hF_iso p, real_inner_self_eq_norm_sq, hv₀_norm]; norm_num
    nlinarith [norm_nonneg T₀]
  let P : ℝ → Prop := fun t =>
    ∃ q : S2, q ∈ Ω ∧ B q ≠ 0 ∧ F q = F p + t • T₀ ∧ N q = N p ∧
      ∃ v : TangentSpace (𝓡 2) q, mfderiv (𝓡 2) 𝓘(ℝ, E3) F q v = T₀ ∧ B q v = 0
  let I : Set ℝ := {T : ℝ | 0 ≤ T ∧ ∀ t ∈ Icc 0 T, P t}
  have h0_mem : (0 : ℝ) ∈ I := by
    refine ⟨le_rfl, fun t ht => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact ⟨p, hp_Ω, hp_ne, by simp, rfl, v₀, rfl, hv₀_ker⟩
  have hI_bdd : BddAbove I := by
    have hcomp : IsCompact (Set.range F) := isCompact_range hF_c3.continuous
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨2 * R, fun T hT => ?_⟩
    obtain ⟨q, -, -, hFq, -, -⟩ := hT.2 T ⟨hT.1, le_rfl⟩
    have hq_le : ‖F q‖ ≤ R := by
      have := hR ⟨q, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hp_le : ‖F p‖ ≤ R := by
      have := hR ⟨p, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hT_eq : T = ‖F q - F p‖ := by
      rw [hFq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT.1, hT₀_norm, mul_one]
    have htri : ‖F q - F p‖ ≤ ‖F q‖ + ‖F p‖ := norm_sub_le (F q) (F p)
    linarith
  let Tstar : ℝ := sSup I
  have hTstar_pos : 0 < Tstar := by
    obtain ⟨ε₀, κ₀, η₀, hε₀, -, hη₀⟩ :=
      local_ruling_analysis hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso hN_unit hWeing hWeing'
        hB_c1 hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det hdet0 hp_Ω hp_ne hT₀_norm rfl hv₀_ker
    have hmem : ε₀ / 2 ∈ I := by
      refine ⟨(half_pos hε₀).le, fun t ht => ?_⟩
      have ht_ioo : t ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hη₀ t ht_ioo
      exact ⟨η₀ t, h1, h2, h3, h4, h5⟩
    exact lt_of_lt_of_le (half_pos hε₀) (le_csSup hI_bdd hmem)
  have hP_Ico : ∀ t ∈ Ico 0 Tstar, P t := by
    intro t ht
    obtain ⟨T, hT_mem, ht_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ ht.2
    exact hT_mem.2 t ⟨ht.1, ht_lt.le⟩
  classical
  let γ : ℝ → S2 := fun t => if ht : t ∈ Ico 0 Tstar then (hP_Ico t ht).choose else p
  have hγ_spec : ∀ t (ht : t ∈ Ico 0 Tstar),
      γ t ∈ Ω ∧ B (γ t) ≠ 0 ∧ F (γ t) = F p + t • T₀ ∧ N (γ t) = N p ∧
      ∃ v : TangentSpace (𝓡 2) (γ t), mfderiv (𝓡 2) 𝓘(ℝ, E3) F (γ t) v = T₀ ∧ B (γ t) v = 0 := by
    intro t ht
    have hγ_eq : γ t = (hP_Ico t ht).choose := dif_pos ht
    rw [hγ_eq]
    exact (hP_Ico t ht).choose_spec
  have hγ0 : γ 0 = p := by
    have hF0 := (hγ_spec 0 ⟨le_rfl, hTstar_pos⟩).2.2.1
    rw [zero_smul, add_zero] at hF0
    exact hF_inj hF0
  have hc_const : ∀ t ∈ Ico 0 Tstar,
      traceEndom B' (γ t) / traceEndom B (γ t) = traceEndom B' p / traceEndom B p := by
    have h := locally_const_on_Ico hTstar_pos (g := fun t => traceEndom B' (γ t) / traceEndom B (γ t))
      (fun t₁ ht₁ => by
        obtain ⟨hΩ1, hne1, hF1, -, v₁, hv₁F, hv₁ker⟩ := hγ_spec t₁ ht₁
        obtain ⟨ε₁, κ₁, η₁, hε₁, -, hη₁⟩ :=
          local_ruling_analysis hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso hN_unit hWeing hWeing'
            hB_c1 hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det hdet0 hΩ1 hne1 hT₀_norm hv₁F hv₁ker
        refine ⟨ε₁, hε₁, fun t ht hdist => ?_⟩
        have hu : t - t₁ ∈ Ioo (-ε₁) ε₁ := by rw [abs_lt] at hdist; exact hdist
        obtain ⟨-, -, hFη, -, -, -, hratio⟩ := hη₁ (t - t₁) hu
        have hγ_eq : γ t = η₁ (t - t₁) := by
          apply hF_inj
          rw [(hγ_spec t ht).2.2.1, hFη, hF1, add_assoc, ← add_smul]
          congr 2; ring
        rw [hγ_eq, hratio])
    intro t ht
    rw [h t ht, hγ0]
  obtain ⟨b_slope, hg_aff⟩ : ∃ b : ℝ, ∀ t ∈ Ico 0 Tstar,
      (traceEndom B (γ t))⁻¹ = (traceEndom B p)⁻¹ + b * t := by
    obtain ⟨b, hb⟩ := locally_affine_on_Ico hTstar_pos (g := fun t => (traceEndom B (γ t))⁻¹)
      (fun t₁ ht₁ => by
        obtain ⟨hΩ1, hne1, hF1, -, v₁, hv₁F, hv₁ker⟩ := hγ_spec t₁ ht₁
        obtain ⟨ε₁, κ₁, η₁, hε₁, -, hη₁⟩ :=
          local_ruling_analysis hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso hN_unit hWeing hWeing'
            hB_c1 hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det hdet0 hΩ1 hne1 hT₀_norm hv₁F hv₁ker
        refine ⟨ε₁, hε₁, κ₁ / traceEndom B (γ t₁), fun t ht hdist => ?_⟩
        have hu : t - t₁ ∈ Ioo (-ε₁) ε₁ := by rw [abs_lt] at hdist; exact hdist
        obtain ⟨-, -, hFη, -, -, haff, -⟩ := hη₁ (t - t₁) hu
        have hγ_eq : γ t = η₁ (t - t₁) := by
          apply hF_inj
          rw [(hγ_spec t ht).2.2.1, hFη, hF1, add_assoc, ← add_smul]
          congr 2; ring
        rw [hγ_eq, haff])
    exact ⟨b, fun t ht => by simpa [hγ0] using hb t ht⟩
  let seq : ℕ → ℝ := fun k => Tstar * (1 - (1 : ℝ) / ((k : ℝ) + 2))
  have hseq_mem : ∀ k : ℕ, seq k ∈ Ico 0 Tstar := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hinv_le : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; exact hk
    exact ⟨mul_nonneg hTstar_pos.le (by linarith), by nlinarith⟩
  have hseq_tendsto : Tendsto seq atTop (nhds Tstar) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      convert h0 using 1
      ext k; simp only [Nat.cast_add, Nat.cast_one]; ring
    have h2 : Tendsto (fun k : ℕ => Tstar * (1 - (1 : ℝ) / ((k : ℝ) + 2))) atTop (nhds (Tstar * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
    simpa [seq] using h2
  obtain ⟨qstar, -, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k => γ (seq k)) (fun _ => Set.mem_univ _)
  have hseqφ_tendsto : Tendsto (fun k => seq (φ k)) atTop (nhds Tstar) :=
    hseq_tendsto.comp hφ_mono.tendsto_atTop
  have hFqstar : F qstar = F p + Tstar • T₀ := by
    have h1 : Tendsto (fun k => F (γ (seq (φ k)))) atTop (nhds (F qstar)) :=
      hF_c3.continuous.continuousAt.tendsto.comp hφ_tendsto
    have h2 : Tendsto (fun k => F (γ (seq (φ k)))) atTop (nhds (F p + Tstar • T₀)) := by
      have h3 : (fun k => F (γ (seq (φ k)))) = fun k => F p + seq (φ k) • T₀ :=
        funext fun k => (hγ_spec _ (hseq_mem (φ k))).2.2.1
      rw [h3]
      exact tendsto_const_nhds.add (hseqφ_tendsto.smul_const T₀)
    exact tendsto_nhds_unique h1 h2
  have hNqstar : N qstar = N p := by
    have h1 : Tendsto (fun k => N (γ (seq (φ k)))) atTop (nhds (N qstar)) :=
      hN_c2.continuous.continuousAt.tendsto.comp hφ_tendsto
    have h2 : Tendsto (fun k => N (γ (seq (φ k)))) atTop (nhds (N p)) := by
      have h3 : (fun k => N (γ (seq (φ k)))) = fun _ => N p :=
        funext fun k => (hγ_spec _ (hseq_mem (φ k))).2.2.2.1
      rw [h3]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have htrB_cont : Continuous (traceEndom B) := continuous_traceEndom hB_c1
  have htrB'_cont : Continuous (traceEndom B') := continuous_traceEndom hB'_c1
  obtain ⟨M, hM⟩ : ∃ M > 0, ∀ q : S2, traceEndom B q ≤ M := by
    obtain ⟨qmax, -, hqmax⟩ := isCompact_univ.exists_isMaxOn ⟨p, Set.mem_univ p⟩ htrB_cont.continuousOn
    refine ⟨max (traceEndom B qmax) 1, by positivity, fun q => (hqmax (Set.mem_univ q)).trans (le_max_left _ _)⟩
  have hden_pos : 0 < (traceEndom B p)⁻¹ + b_slope * Tstar := by
    have h1 : Tendsto (fun k => (traceEndom B p)⁻¹ + b_slope * seq (φ k)) atTop
        (nhds ((traceEndom B p)⁻¹ + b_slope * Tstar)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hseqφ_tendsto)
    have hge : ∀ k : ℕ, M⁻¹ ≤ (traceEndom B p)⁻¹ + b_slope * seq (φ k) := by
      intro k
      rw [← hg_aff _ (hseq_mem (φ k))]
      have hpos : 0 < traceEndom B (γ (seq (φ k))) :=
        (symm_psd_det_nonneg_and_trace hB_sa hB_psd _).2.2.mp (hγ_spec _ (hseq_mem (φ k))).2.1
      exact inv_anti₀ hpos (hM.2 _)
    have hlim_ge : M⁻¹ ≤ (traceEndom B p)⁻¹ + b_slope * Tstar :=
      ge_of_tendsto h1 (Eventually.of_forall hge)
    linarith [inv_pos.mpr hM.1]
  have htrB_qstar_pos : 0 < traceEndom B qstar := by
    have h1 : Tendsto (fun k => traceEndom B (γ (seq (φ k)))) atTop (nhds (traceEndom B qstar)) :=
      htrB_cont.continuousAt.tendsto.comp hφ_tendsto
    have h2 : Tendsto (fun k => ((traceEndom B p)⁻¹ + b_slope * seq (φ k))⁻¹) atTop
        (nhds (((traceEndom B p)⁻¹ + b_slope * Tstar)⁻¹)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hseqφ_tendsto)).inv₀ hden_pos.ne'
    have h3 : (fun k => traceEndom B (γ (seq (φ k)))) =
        fun k => ((traceEndom B p)⁻¹ + b_slope * seq (φ k))⁻¹ := by
      funext k
      rw [← hg_aff _ (hseq_mem (φ k)), inv_inv]
    rw [h3] at h1
    rw [tendsto_nhds_unique h1 h2]
    exact inv_pos.mpr hden_pos
  have hBqstar_ne : B qstar ≠ 0 :=
    (symm_psd_det_nonneg_and_trace hB_sa hB_psd qstar).2.2.mpr htrB_qstar_pos
  have hqstar_not_Ω : qstar ∉ Ω := by
    intro hqstar_Ω
    obtain ⟨vstar, hvstar_F, hvstar_ker⟩ :=
      limit_ker_vector_at_endpoint hF_c3 hN_c2 hF_iso hN_unit hWeing hφ_tendsto
        (fun k => (hγ_spec _ (hseq_mem (φ k))).2.2.2.2)
    obtain ⟨εs, κs, ηs, hεs, -, hηs⟩ :=
      local_ruling_analysis hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso hN_unit hWeing hWeing'
        hB_c1 hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det hdet0 hqstar_Ω hBqstar_ne hT₀_norm hvstar_F hvstar_ker
    have hext_mem : Tstar + εs / 2 ∈ I := by
      refine ⟨by linarith, fun t ht => ?_⟩
      by_cases hlt : t < Tstar
      · exact hP_Ico t ⟨ht.1, hlt⟩
      · have hge : Tstar ≤ t := le_of_not_gt hlt
        have hu : t - Tstar ∈ Ioo (-εs) εs := ⟨by linarith, by linarith [ht.2]⟩
        obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hηs (t - Tstar) hu
        refine ⟨ηs (t - Tstar), h1, h2, ?_, ?_, h5⟩
        · rw [h3, hFqstar, add_assoc, ← add_smul]; congr 2; ring
        · rw [h4, hNqstar]
    have hle : Tstar + εs / 2 ≤ Tstar := le_csSup hI_bdd hext_mem
    linarith
  have hqstar_cl : qstar ∈ closure {q : S2 | 0 < gaussCurvature q} := by
    by_contra h; exact hqstar_not_Ω h
  have hB'_qstar : B' qstar = B qstar := hcl qstar hqstar_cl
  have hratio_lim : traceEndom B' qstar / traceEndom B qstar = traceEndom B' p / traceEndom B p := by
    have h1 : Tendsto (fun k => traceEndom B' (γ (seq (φ k))) / traceEndom B (γ (seq (φ k)))) atTop
        (nhds (traceEndom B' qstar / traceEndom B qstar)) :=
      (htrB'_cont.continuousAt.tendsto.comp hφ_tendsto).div
        (htrB_cont.continuousAt.tendsto.comp hφ_tendsto) htrB_qstar_pos.ne'
    have h2 : Tendsto (fun k => traceEndom B' (γ (seq (φ k))) / traceEndom B (γ (seq (φ k)))) atTop
        (nhds (traceEndom B' p / traceEndom B p)) := by
      have h3 : (fun k => traceEndom B' (γ (seq (φ k))) / traceEndom B (γ (seq (φ k)))) =
          fun _ => traceEndom B' p / traceEndom B p :=
        funext fun k => hc_const _ (hseq_mem (φ k))
      rw [h3]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hratio_one : traceEndom B' p / traceEndom B p = 1 := by
    rw [← hratio_lim, show traceEndom B' qstar = traceEndom B qstar by simp [traceEndom, hB'_qstar],
      div_self htrB_qstar_pos.ne']
  have hprop := rank1_proportional_of_det_zero hB_sa hB_psd hB'_sa
    (by rw [hB_det, hK_zero_on_Ω p hp_Ω])
    (by rw [hB'_det, hK_zero_on_Ω p hp_Ω])
    (hdet0 p) hp_ne
  rw [hratio_one, one_smul] at hprop
  exact hprop
