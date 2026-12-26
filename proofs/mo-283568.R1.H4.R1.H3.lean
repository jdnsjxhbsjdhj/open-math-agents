import OMAReductions.R_mo_283568_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H3

open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

private noncomputable def toE2 (u v : ℝ) : E2 :=
  u • basisVec2 0 + v • basisVec2 1

private lemma toE2_apply_zero (u v : ℝ) : toE2 u v 0 = u := by
  simp [toE2, basisVec2]

private lemma toE2_apply_one (u v : ℝ) : toE2 u v 1 = v := by
  simp [toE2, basisVec2]

private lemma toE2_eta (y : E2) : toE2 (y 0) (y 1) = y := by
  ext i
  fin_cases i
  · exact toE2_apply_zero (y 0) (y 1)
  · exact toE2_apply_one (y 0) (y 1)


private lemma extChartAt_target_S2 (p : S2) :
    (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p)

private lemma contMDiff_extChartAt_symm (p : S2) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) p).symm := by
  rw [← contMDiffOn_univ, ← extChartAt_target_S2 p]
  exact contMDiffOn_extChartAt_symm p

private lemma mfderiv_extChartAt_comp_symm (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [extChartAt_target_S2]; trivial
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma mfderiv_extChartAt_symm_comp (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [extChartAt_target_S2]; trivial
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma contMDiff_const_tangentSection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
      (fun x : V => (TotalSpace.mk' V x (v : TangentSpace 𝓘(ℝ, V) x) :
        TangentBundle 𝓘(ℝ, V) V)) := by
  intro x₀
  let s : (x : V) → TangentSpace 𝓘(ℝ, V) x := fun _ => v
  change ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
    (fun x : V => TotalSpace.mk' V x (s x)) x₀
  rw [contMDiffAt_section]
  have hfun : (fun x : V => (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x, s x⟩).2) = fun _ => v := by
    ext x
    simp [s, TangentBundle.trivializationAt_apply, mfld_simps]
  rw [hfun]
  exact contMDiffAt_const

private lemma contDiff_pullback_metric
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    {Φ : E2 → S2} (hΦ : ContMDiff (𝓡 2) (𝓡 2) ∞ Φ) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun z : E2 => inner ℝ (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 i))
      (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 j))) := by
  have htm := hΦ.contMDiff_tangentMap (m := ∞) (by simp)
  have hsec : ∀ k : Fin 2, ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun z : E2 => (TotalSpace.mk' E2 (Φ z) (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 k)) :
        TangentBundle (𝓡 2) S2)) := by
    intro k
    exact htm.comp (contMDiff_const_tangentSection (basisVec2 k))
  have hinn : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun z : E2 => inner ℝ (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 i))
        (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 j))) :=
    (hsec i).inner_bundle (hsec j)
  exact contMDiff_iff_contDiff.mp hinn

private lemma contDiff_metricInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun y : E2 => metricInChart p y i j) :=
  contDiff_pullback_metric (contMDiff_extChartAt_symm p) i j

private lemma metricInChart_symm
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) (i j : Fin 2) :
    metricInChart p y i j = metricInChart p y j i := by
  simp only [metricInChart, Matrix.of_apply]
  exact real_inner_comm _ _

private lemma metricInChart_pos_00
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) :
    0 < metricInChart p y 0 0 := by
  simp only [metricInChart, Matrix.of_apply]
  rw [real_inner_self_eq_norm_sq]
  have hne : mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 0) ≠ 0 := by
    intro h0
    let A := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)
    have hc0 : A (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 0)) = basisVec2 0 :=
      DFunLike.congr_fun (mfderiv_extChartAt_comp_symm p y) (basisVec2 0)
    have hc : (0 : E2) = basisVec2 0 := ((congr_arg A h0).trans (map_zero A)).symm.trans hc0
    have hb : basisVec2 0 ≠ 0 := by
      intro hb0
      have h00 := congr_arg (fun w : E2 => w 0) hb0
      simp [basisVec2] at h00
    exact hb hc.symm
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma metricInChart_det_pos
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) :
    0 < (metricInChart p y).det := by
  let g := metricInChart p y
  let d := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y
  have hg00 : 0 < g 0 0 := metricInChart_pos_00 p y
  have hsym : g 0 1 = g 1 0 := metricInChart_symm p y 0 1
  let v : E2 := (-g 0 1) • basisVec2 0 + (g 0 0) • basisVec2 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 := congr_arg (fun w : E2 => w 1) hv0
    simp [v, basisVec2] at h1
    linarith
  have hdv_ne : d v ≠ 0 := by
    intro h0
    let A := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)
    have hc0 : A (d (v)) = v :=
      DFunLike.congr_fun (mfderiv_extChartAt_comp_symm p y) (v)
    have hc : (0 : E2) = v := ((congr_arg A h0).trans (map_zero A)).symm.trans hc0
    exact hv_ne hc.symm
  have hpos : 0 < inner ℝ (d v) (d v) := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hdv_ne)
  have hexp : inner ℝ (d v) (d v) = g 0 0 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
    have hdv : d v = (-g 0 1) • d (basisVec2 0) + (g 0 0) • d (basisVec2 1) := by
      exact (map_add d _ _).trans (congr_arg₂ (· + ·) (map_smul d _ _) (map_smul d _ _))
    rw [hdv, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    change (-g 0 1) * ((-g 0 1) * g 0 0) + (-g 0 1) * (g 0 0 * g 0 1) +
        (g 0 0 * ((-g 0 1) * g 1 0) + g 0 0 * (g 0 0 * g 1 1)) = _
    rw [hsym]
    ring
  rw [Matrix.det_fin_two]
  nlinarith

private lemma invMetricInChart_mul
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) :
    invMetricInChart p y * metricInChart p y = 1 ∧
    metricInChart p y * invMetricInChart p y = 1 := by
  have hdet : IsUnit (metricInChart p y).det :=
    isUnit_iff_ne_zero.mpr (metricInChart_det_pos p y).ne'
  exact ⟨Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩

private lemma invMetricInChart_apply_explicit
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) :
    let g := metricInChart p y
    let D := g.det
    invMetricInChart p y 0 0 = g 1 1 / D ∧
    invMetricInChart p y 0 1 = -g 0 1 / D ∧
    invMetricInChart p y 1 0 = -g 1 0 / D ∧
    invMetricInChart p y 1 1 = g 0 0 / D := by
  dsimp only
  have hdef : invMetricInChart p y = (metricInChart p y).det⁻¹ • (metricInChart p y).adjugate := by
    unfold invMetricInChart
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hdef, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [div_eq_inv_mul]

private lemma contDiff_invMetricInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun y : E2 => invMetricInChart p y i j) := by
  have hg := contDiff_metricInChart p
  have hdet : ContDiff ℝ ∞ (fun y : E2 => (metricInChart p y).det) := by
    have : (fun y : E2 => (metricInChart p y).det) =
        fun y => metricInChart p y 0 0 * metricInChart p y 1 1 -
                 metricInChart p y 0 1 * metricInChart p y 1 0 := by
      funext y; exact Matrix.det_fin_two _
    rw [this]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hne : ∀ y : E2, (metricInChart p y).det ≠ 0 := fun y => (metricInChart_det_pos p y).ne'
  match i, j with
  | 0, 0 =>
    have : (fun y => invMetricInChart p y 0 0) = fun y => metricInChart p y 1 1 / (metricInChart p y).det := by
      funext y; exact (invMetricInChart_apply_explicit p y).1
    rw [this]; exact (hg 1 1).div hdet hne
  | 0, 1 =>
    have : (fun y => invMetricInChart p y 0 1) = fun y => -metricInChart p y 0 1 / (metricInChart p y).det := by
      funext y; exact (invMetricInChart_apply_explicit p y).2.1
    rw [this]; exact (hg 0 1).neg.div hdet hne
  | 1, 0 =>
    have : (fun y => invMetricInChart p y 1 0) = fun y => -metricInChart p y 1 0 / (metricInChart p y).det := by
      funext y; exact (invMetricInChart_apply_explicit p y).2.2.1
    rw [this]; exact (hg 1 0).neg.div hdet hne
  | 1, 1 =>
    have : (fun y => invMetricInChart p y 1 1) = fun y => metricInChart p y 0 0 / (metricInChart p y).det := by
      funext y; exact (invMetricInChart_apply_explicit p y).2.2.2
    rw [this]; exact (hg 0 0).div hdet hne

private lemma contDiff_partialDeriv2_infty {φ : E2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 2) :
    ContDiff ℝ ∞ (partialDeriv2 φ i) := by
  unfold partialDeriv2
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec2 i)).contDiff.comp (hφ.fderiv_right (by simp))

private lemma contDiff_partialDeriv2_one {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) (i : Fin 2) :
    ContDiff ℝ 1 (partialDeriv2 φ i) := by
  unfold partialDeriv2
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec2 i)).contDiff.comp
    (hφ.fderiv_right (m := 1) (by rw [one_add_one_eq_two]))

private lemma contDiff_christoffelInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k i j : Fin 2) :
    ContDiff ℝ ∞ (christoffelInChart p k i j) := by
  unfold christoffelInChart
  refine contDiff_const.mul (ContDiff.sum fun l _ => ?_)
  refine (contDiff_invMetricInChart p k l).mul ?_
  exact ((contDiff_partialDeriv2_infty (contDiff_metricInChart p j l) i).add
    (contDiff_partialDeriv2_infty (contDiff_metricInChart p i l) j)).sub
    (contDiff_partialDeriv2_infty (contDiff_metricInChart p i j) l)

private lemma christoffelInChart_symm
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k i j : Fin 2) (y : E2) :
    christoffelInChart p k i j y = christoffelInChart p k j i y := by
  unfold christoffelInChart
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsym : (fun z => metricInChart p z i j) = fun z => metricInChart p z j i := by
    funext z; exact metricInChart_symm p z i j
  rw [hsym]
  ring

private lemma partialDeriv2_add {f g : E2 → ℝ} {i : Fin 2} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    partialDeriv2 (fun z => f z + g z) i y = partialDeriv2 f i y + partialDeriv2 g i y := by
  unfold partialDeriv2
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

private lemma partialDeriv2_sub {f g : E2 → ℝ} {i : Fin 2} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    partialDeriv2 (fun z => f z - g z) i y = partialDeriv2 f i y - partialDeriv2 g i y := by
  unfold partialDeriv2
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

private lemma partialDeriv2_mul {f g : E2 → ℝ} {i : Fin 2} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    partialDeriv2 (fun z => f z * g z) i y =
      partialDeriv2 f i y * g y + f y * partialDeriv2 g i y := by
  unfold partialDeriv2
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  change f y * fderiv ℝ g y (basisVec2 i) + g y * fderiv ℝ f y (basisVec2 i) = _
  ring

private lemma partialDeriv2_sum {ι : Type*} (s : Finset ι) {f : ι → E2 → ℝ} {i : Fin 2} {y : E2}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) y) :
    partialDeriv2 (fun z => ∑ a ∈ s, f a z) i y = ∑ a ∈ s, partialDeriv2 (f a) i y := by
  unfold partialDeriv2
  have h := HasFDerivAt.fun_sum (u := s) (fun a ha => (hf a ha).hasFDerivAt)
  rw [h.fderiv]
  simp

private lemma partialDeriv2_congr_nhds {f g : E2 → ℝ} {i : Fin 2} {y : E2}
    (h : f =ᶠ[𝓝 y] g) : partialDeriv2 f i y = partialDeriv2 g i y := by
  unfold partialDeriv2
  rw [h.fderiv_eq]

private lemma partialDeriv2_comp {φ : E2 → E2} {ψ : E2 → ℝ} {i : Fin 2} {y : E2}
    (hψ : DifferentiableAt ℝ ψ (φ y)) (hφ : DifferentiableAt ℝ φ y) :
    partialDeriv2 (fun z => ψ (φ z)) i y =
      ∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 i) a) * partialDeriv2 ψ a (φ y) := by
  unfold partialDeriv2
  have hcomp := (hψ.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv
  change fderiv ℝ (ψ ∘ φ) y (basisVec2 i) = _
  rw [hcomp, ContinuousLinearMap.comp_apply]
  let w : E2 := fderiv ℝ φ y (basisVec2 i)
  have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := (toE2_eta w).symm
  rw [Fin.sum_univ_two]
  calc fderiv ℝ ψ (φ y) w = fderiv ℝ ψ (φ y) (w 0 • basisVec2 0 + w 1 • basisVec2 1) :=
        congrArg _ hw
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private lemma partialDeriv2_comm {φ : E2 → ℝ} {y : E2} (hφ : ContDiffAt ℝ 2 φ y)
    (i j : Fin 2) :
    partialDeriv2 (partialDeriv2 φ i) j y = partialDeriv2 (partialDeriv2 φ j) i y := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  have h1 : ∀ a b : Fin 2, partialDeriv2 (partialDeriv2 φ a) b y =
      fderiv ℝ (fderiv ℝ φ) y (basisVec2 b) (basisVec2 a) := by
    intro a b
    unfold partialDeriv2
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (basisVec2 a)).hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (basisVec2 a)) ∘ fderiv ℝ φ) y (basisVec2 b) = _
    rw [hcomp]
    rfl
  rw [h1 i j, h1 j i]
  exact (hφ.isSymmSndFDerivAt (by simp)) (basisVec2 j) (basisVec2 i)

namespace RH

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

private lemma sum6_nonneg_of_posDef (g h : Matrix (Fin 2) (Fin 2) ℝ)
    (hg_symm : g 0 1 = g 1 0) (hg0 : 0 < g 0 0) (hg_det : 0 < g 0 0 * g 1 1 - g 0 1 * g 1 0)
    (hh_symm : h 0 1 = h 1 0) (hh0 : 0 < h 0 0) (hh_det : 0 < h 0 0 * h 1 1 - h 0 1 * h 1 0)
    (C : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
      g a b * h i i' * h j j' * C a i j * C b i' j' := by
  let α : Fin 2 → ℝ := ![ (g 0 0)⁻¹, (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g 0 0 ]
  let u : Fin 2 → Fin 2 → ℝ := ![ ![g 0 0, g 0 1], ![0, 1] ]
  let β : Fin 2 → ℝ := ![ (h 0 0)⁻¹, (h 0 0 * h 1 1 - h 0 1 * h 1 0) / h 0 0 ]
  let w : Fin 2 → Fin 2 → ℝ := ![ ![h 0 0, h 0 1], ![0, 1] ]
  have hg_eq : ∀ a b : Fin 2, g a b = ∑ r : Fin 2, α r * u r a * u r b := by
    intro a b
    match a, b with
    | 0, 0 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hg0.ne']; ring
    | 0, 1 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hg0.ne']; ring
    | 1, 0 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hg_symm]; field_simp [hg0.ne']; ring
    | 1, 1 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hg_symm]; field_simp [hg0.ne']; ring
  have hh_eq : ∀ i j : Fin 2, h i j = ∑ r : Fin 2, β r * w r i * w r j := by
    intro i j
    match i, j with
    | 0, 0 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hh0.ne']; ring
    | 0, 1 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hh0.ne']; ring
    | 1, 0 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hh_symm]; field_simp [hh0.ne']; ring
    | 1, 1 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hh_symm]; field_simp [hh0.ne']; ring
  have hα : ∀ r : Fin 2, 0 ≤ α r := by
    intro r; fin_cases r
    · simp [α]; exact hg0.le
    · simp [α]; exact div_nonneg hg_det.le hg0.le
  have hβ : ∀ r : Fin 2, 0 ≤ β r := by
    intro r; fin_cases r
    · simp [β]; exact hh0.le
    · simp [β]; exact div_nonneg hh_det.le hh0.le
  have hid :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
        g a b * h i i' * h j j' * C a i j * C b i' j') =
      ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ r3 : Fin 2,
        α r1 * β r2 * β r3 *
          (∑ a : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, u r1 a * w r2 i * w r3 j * C a i j) ^ 2 := by
    simp only [hg_eq, hh_eq, sq]
    simp only [Fin.sum_univ_two]
    ring
  rw [hid]
  refine Finset.sum_nonneg fun r1 _ => Finset.sum_nonneg fun r2 _ => Finset.sum_nonneg fun r3 _ => ?_
  have h1 := hα r1
  have h2 := hβ r2
  have h3 := hβ r3
  positivity

private lemma codazziNormSq_nonneg
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) :
    0 ≤ codazziNormSq B p := by
  unfold codazziNormSq
  set y := extChartAt (𝓡 2) p p
  set g := metricInChart p y
  set gInv := invMetricInChart p y
  have hy : y ∈ (extChartAt (𝓡 2) p).target := (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  set dInv := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y
  set dFwd := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)
  have hcomp : dFwd.comp dInv = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) :=
    mfderiv_extChartAt_comp_symm p hy
  have hdInv_inj : Function.Injective dInv := by
    intro v1 v2 hv
    have h1 : dFwd (dInv v1) = v1 := congr_arg (fun f => f v1) hcomp
    have h2 : dFwd (dInv v2) = v2 := congr_arg (fun f => f v2) hcomp
    exact h1.symm.trans ((congr_arg dFwd hv).trans h2)
  set v0 := dInv (basisVec2 0)
  set v1 := dInv (basisVec2 1)
  have hg_symm : g 0 1 = g 1 0 := by
    simp only [g, metricInChart, Matrix.of_apply]
    exact real_inner_comm _ _
  have hv0_ne : v0 ≠ 0 := by
    intro h
    have := hdInv_inj (h.trans (map_zero dInv).symm)
    have h0 := congr_arg (fun v : E2 => v 0) this
    simp [basisVec2] at h0
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hg0 : 0 < g 0 0 := by
    simp only [g, metricInChart, Matrix.of_apply]
    exact real_inner_self_pos.mpr hv0_ne
  have hg_det : 0 < g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    have hlin : ∀ c : ℝ, v1 - c • v0 ≠ 0 := by
      intro c hc
      let e0 : TangentSpace (𝓡 2) y := basisVec2 0
      let e1 : TangentSpace (𝓡 2) y := basisVec2 1
      have hsub : dInv (e1 - c • e0) = 0 := by
        rw [map_sub, map_smul]
        exact hc
      have hzero : e1 - c • e0 = 0 := hdInv_inj (hsub.trans (map_zero dInv).symm)
      have h1 := congr_arg (fun v : E2 => v 1) hzero
      have h1' : (basisVec2 1) 1 - c * (basisVec2 0) 1 = (0 : E2) 1 := h1
      simp only [basisVec2, EuclideanSpace.single_apply, Fin.isValue, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero, sub_zero] at h1'
      change (1 : ℝ) = 0 at h1'
      norm_num at h1'
    let c : ℝ := inner ℝ v1 v0 / inner ℝ v0 v0
    have hg0' : 0 < inner ℝ v0 v0 := hg0
    have hpos : 0 < inner ℝ (v1 - c • v0) (v1 - c • v0) := real_inner_self_pos.mpr (hlin c)
    have hexp : inner ℝ (v1 - c • v0) (v1 - c • v0) =
        (inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v1 v0) / inner ℝ v0 v0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_comm v1 v0]
      simp only [conj_trivial, c]
      have hne : inner ℝ v0 v0 ≠ 0 := hg0'.ne'
      field_simp [hne]
      ring
    rw [hexp] at hpos
    have hmul := (div_pos_iff_of_pos_right hg0').mp hpos
    exact hmul
  have hdet_eq : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  have hgInv_eq : gInv = (g.det)⁻¹ • Matrix.adjugate g := by
    show g⁻¹ = (g.det)⁻¹ • Matrix.adjugate g
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hgInv_00 : gInv 0 0 = g 1 1 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hgInv_11 : gInv 1 1 = g 0 0 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hgInv_01 : gInv 0 1 = -g 0 1 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hgInv_10 : gInv 1 0 = -g 1 0 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hh_symm : gInv 0 1 = gInv 1 0 := by
    rw [hgInv_01, hgInv_10, hg_symm]
  have hg11_pos : 0 < g 1 1 := by
    have hsq : 0 ≤ g 0 1 * g 1 0 := by rw [hg_symm]; exact mul_self_nonneg _
    nlinarith
  have hh0 : 0 < gInv 0 0 := by
    rw [hgInv_00, hdet_eq]
    exact div_pos hg11_pos hg_det
  have hh_det : 0 < gInv 0 0 * gInv 1 1 - gInv 0 1 * gInv 1 0 := by
    rw [hgInv_00, hgInv_11, hgInv_01, hgInv_10]
    have hne : g.det ≠ 0 := by rw [hdet_eq]; exact hg_det.ne'
    have hcalc : g 1 1 / g.det * (g 0 0 / g.det) - -g 0 1 / g.det * (-g 1 0 / g.det) = (g.det)⁻¹ := by
      rw [hdet_eq] at hne ⊢
      field_simp [hne]
    rw [hcalc, hdet_eq]
    exact inv_pos.mpr hg_det
  exact sum6_nonneg_of_posDef g gInv hg_symm hg0 hg_det hh_symm hh0 hh_det
    (fun a i j => codazziInChart B p a i j y)

private lemma regularizedObj_nonneg
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (n : ℕ) (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) :
    0 ≤ regularizedObj n A := by
  unfold regularizedObj
  have h1 : 0 ≤ residualObj A := by
    unfold residualObj
    refine MeasureTheory.integral_nonneg fun p => ?_
    refine mul_nonneg ?_ (Real.sqrt_nonneg _)
    have hc := codazziNormSq_nonneg (polyShapeOp A) p
    have hn : 0 ≤ negPartNormSq (polyShapeOp A) p := by
      unfold negPartNormSq
      positivity
    have hs : 0 ≤ ((endomInChart (polyShapeOp A) p (extChartAt (𝓡 2) p p)).det - gaussCurvature p) ^ 2 :=
      sq_nonneg _
    linarith
  have h2 : 0 ≤ tensorH4NormSq A := by
    unfold tensorH4NormSq
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    unfold sphereH4NormSq
    refine MeasureTheory.integral_nonneg fun _ => ?_
    positivity
  have h3 : 0 ≤ ((n + 1 : ℝ)⁻¹) := by positivity
  linarith [mul_nonneg h3 h2]

private lemma exists_isApproxMinimizer
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (n : ℕ) :
    ∃ A₀ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ), IsApproxMinimizer n A₀ := by
  set S : Set ℝ :=
    {r : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
      IsPolySym3 n A ∧ r = regularizedObj n A}
  have hne : S.Nonempty := by
    refine ⟨regularizedObj n 0, 0, ⟨?_, ?_⟩, rfl⟩
    · ext i j; simp
    · intro i j; simp
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨A, -, rfl⟩
    exact regularizedObj_nonneg n A
  have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have hlt : sInf S < sInf S + (n + 1 : ℝ)⁻¹ := lt_add_of_pos_right _ hpos
  obtain ⟨r, ⟨A₀, hA₀, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨A₀, hA₀, le_of_lt hr⟩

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

private lemma endomInChart_trace_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).trace =
      LinearMap.trace ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y))
        (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, ← LinearMap.trace_eq_matrix_trace ℝ (chartBasis p hy)]

private lemma endomInChart_det_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).det =
      LinearMap.det (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, LinearMap.det_toMatrix]

private lemma trace_endom_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {q₁ q₂ : S2} (h : q₁ = q₂) :
    LinearMap.trace ℝ (TangentSpace (𝓡 2) q₁) (B q₁).toLinearMap =
      LinearMap.trace ℝ (TangentSpace (𝓡 2) q₂) (B q₂).toLinearMap := by
  subst h; rfl

private lemma det_endom_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {q₁ q₂ : S2} (h : q₁ = q₂) :
    LinearMap.det (B q₁).toLinearMap = LinearMap.det (B q₂).toLinearMap := by
  subst h; rfl

private lemma finrank_tangentSpace_S2 (p : S2) :
    Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
  show Module.finrank ℝ E2 = 2
  simp [E2]

private noncomputable def orthoBasisAt
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (p : S2) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr (finrank_tangentSpace_S2 p))

private lemma orthoMatrix_entry_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] {p : S2}
    (T : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (i j : Fin 2) :
    LinearMap.toMatrix (orthoBasisAt p).toBasis (orthoBasisAt p).toBasis T.toLinearMap i j =
      inner ℝ (orthoBasisAt p i) (T (orthoBasisAt p j)) := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.coe_coe]

private lemma abs_sub_sqrt_le_sqrt_abs_sub (u v : ℝ) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · rw [← Real.sqrt_sq (abs_nonneg (Real.sqrt u - Real.sqrt v))]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      rcases le_total u v with huv | hvu
      · have hs : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
        rw [abs_of_nonpos (sub_nonpos.mpr huv)]
        have h1 : (Real.sqrt v - Real.sqrt u) ^ 2 ≤ (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
          nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
        have h2 : (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) = v - u := by
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
        nlinarith
      · have hs : Real.sqrt v ≤ Real.sqrt u := Real.sqrt_le_sqrt hvu
        rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
        have h1 : (Real.sqrt u - Real.sqrt v) ^ 2 ≤ (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
          nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
        have h2 : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
        nlinarith
    · push Not at hv
      rw [Real.sqrt_eq_zero_of_nonpos hv.le, sub_zero, abs_of_nonneg (Real.sqrt_nonneg u)]
      refine Real.sqrt_le_sqrt ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
  · push Not at hu
    by_cases hv : 0 ≤ v
    · rw [Real.sqrt_eq_zero_of_nonpos hu.le, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg v)]
      refine Real.sqrt_le_sqrt ?_
      rw [abs_of_nonpos (by linarith)]
      linarith
    · push Not at hv
      rw [Real.sqrt_eq_zero_of_nonpos hu.le, Real.sqrt_eq_zero_of_nonpos hv.le, sub_self, abs_zero]
      exact Real.sqrt_nonneg _

private lemma abs_sub_umbilicDefect_le
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (T₁ T₂ : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) :
    |umbilicDefect T₁ p - umbilicDefect T₂ p| ≤
      Real.sqrt (6 * (‖T₁ p‖ + ‖T₂ p‖) * ‖T₁ p - T₂ p‖) := by
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M₁ := LinearMap.toMatrix ob.toBasis ob.toBasis (T₁ p).toLinearMap
  set M₂ := LinearMap.toMatrix ob.toBasis ob.toBasis (T₂ p).toLinearMap
  have htr₁ : (endomInChart T₁ p (extChartAt (𝓡 2) p p)).trace = M₁.trace := by
    rw [endomInChart_trace_eq T₁ p hy, trace_endom_congr T₁ hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have htr₂ : (endomInChart T₂ p (extChartAt (𝓡 2) p p)).trace = M₂.trace := by
    rw [endomInChart_trace_eq T₂ p hy, trace_endom_congr T₂ hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdet₁ : (endomInChart T₁ p (extChartAt (𝓡 2) p p)).det = M₁.det := by
    rw [endomInChart_det_eq T₁ p hy, det_endom_congr T₁ hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hdet₂ : (endomInChart T₂ p (extChartAt (𝓡 2) p p)).det = M₂.det := by
    rw [endomInChart_det_eq T₂ p hy, det_endom_congr T₂ hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hentry₁ : ∀ i j : Fin 2, |M₁ i j| ≤ ‖T₁ p‖ := by
    intro i j
    rw [show M₁ i j = inner ℝ (ob i) (T₁ p (ob j)) from orthoMatrix_entry_eq (T₁ p) i j]
    calc |inner ℝ (ob i) (T₁ p (ob j))|
        ≤ ‖ob i‖ * ‖T₁ p (ob j)‖ := abs_real_inner_le_norm _ _
      _ = ‖T₁ p (ob j)‖ := by rw [ob.norm_eq_one i, one_mul]
      _ ≤ ‖T₁ p‖ * ‖ob j‖ := (T₁ p).le_opNorm (ob j)
      _ = ‖T₁ p‖ := by rw [ob.norm_eq_one j, mul_one]
  have hentry₂ : ∀ i j : Fin 2, |M₂ i j| ≤ ‖T₂ p‖ := by
    intro i j
    rw [show M₂ i j = inner ℝ (ob i) (T₂ p (ob j)) from orthoMatrix_entry_eq (T₂ p) i j]
    calc |inner ℝ (ob i) (T₂ p (ob j))|
        ≤ ‖ob i‖ * ‖T₂ p (ob j)‖ := abs_real_inner_le_norm _ _
      _ = ‖T₂ p (ob j)‖ := by rw [ob.norm_eq_one i, one_mul]
      _ ≤ ‖T₂ p‖ * ‖ob j‖ := (T₂ p).le_opNorm (ob j)
      _ = ‖T₂ p‖ := by rw [ob.norm_eq_one j, mul_one]
  have hdiff : ∀ i j : Fin 2, |M₁ i j - M₂ i j| ≤ ‖T₁ p - T₂ p‖ := by
    intro i j
    have heq : M₁ i j - M₂ i j = inner ℝ (ob i) ((T₁ p - T₂ p) (ob j)) := by
      rw [show M₁ i j = inner ℝ (ob i) (T₁ p (ob j)) from orthoMatrix_entry_eq (T₁ p) i j,
          show M₂ i j = inner ℝ (ob i) (T₂ p (ob j)) from orthoMatrix_entry_eq (T₂ p) i j,
          ContinuousLinearMap.sub_apply, inner_sub_right]
    rw [heq]
    calc |inner ℝ (ob i) ((T₁ p - T₂ p) (ob j))|
        ≤ ‖ob i‖ * ‖(T₁ p - T₂ p) (ob j)‖ := abs_real_inner_le_norm _ _
      _ = ‖(T₁ p - T₂ p) (ob j)‖ := by rw [ob.norm_eq_one i, one_mul]
      _ ≤ ‖T₁ p - T₂ p‖ * ‖ob j‖ := (T₁ p - T₂ p).le_opNorm (ob j)
      _ = ‖T₁ p - T₂ p‖ := by rw [ob.norm_eq_one j, mul_one]
  unfold umbilicDefect
  simp only [htr₁, htr₂, hdet₁, hdet₂]
  refine (abs_sub_sqrt_le_sqrt_abs_sub _ _).trans (Real.sqrt_le_sqrt ?_)
  have htr_abs₁ : |M₁.trace| ≤ 2 * ‖T₁ p‖ := by
    rw [Matrix.trace_fin_two]
    linarith [abs_add_le (M₁ 0 0) (M₁ 1 1), hentry₁ 0 0, hentry₁ 1 1]
  have htr_abs₂ : |M₂.trace| ≤ 2 * ‖T₂ p‖ := by
    rw [Matrix.trace_fin_two]
    linarith [abs_add_le (M₂ 0 0) (M₂ 1 1), hentry₂ 0 0, hentry₂ 1 1]
  have htr_diff : |M₁.trace - M₂.trace| ≤ 2 * ‖T₁ p - T₂ p‖ := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    have hsplit : M₁ 0 0 + M₁ 1 1 - (M₂ 0 0 + M₂ 1 1) = (M₁ 0 0 - M₂ 0 0) + (M₁ 1 1 - M₂ 1 1) := by ring
    rw [hsplit]
    linarith [abs_add_le (M₁ 0 0 - M₂ 0 0) (M₁ 1 1 - M₂ 1 1), hdiff 0 0, hdiff 1 1]
  have htr_sq : |M₁.trace ^ 2 - M₂.trace ^ 2| ≤ 4 * (‖T₁ p‖ + ‖T₂ p‖) * ‖T₁ p - T₂ p‖ := by
    have hfac : M₁.trace ^ 2 - M₂.trace ^ 2 = (M₁.trace + M₂.trace) * (M₁.trace - M₂.trace) := by ring
    rw [hfac, abs_mul]
    have hsum : |M₁.trace + M₂.trace| ≤ 2 * (‖T₁ p‖ + ‖T₂ p‖) := by
      linarith [abs_add_le M₁.trace M₂.trace]
    nlinarith [abs_nonneg (M₁.trace + M₂.trace), abs_nonneg (M₁.trace - M₂.trace),
      norm_nonneg (T₁ p), norm_nonneg (T₂ p), norm_nonneg (T₁ p - T₂ p)]
  have hdet_diff : |M₁.det - M₂.det| ≤ 2 * (‖T₁ p‖ + ‖T₂ p‖) * ‖T₁ p - T₂ p‖ := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    have hsplit : M₁ 0 0 * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 - (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0) =
        ((M₁ 0 0 - M₂ 0 0) * M₁ 1 1 + M₂ 0 0 * (M₁ 1 1 - M₂ 1 1)) +
        (-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0 - M₂ 0 1 * (M₁ 1 0 - M₂ 1 0)) := by ring
    rw [hsplit]
    have t1 : |(M₁ 0 0 - M₂ 0 0) * M₁ 1 1| ≤ ‖T₁ p - T₂ p‖ * ‖T₁ p‖ := by
      rw [abs_mul]
      exact mul_le_mul (hdiff 0 0) (hentry₁ 1 1) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have t2 : |M₂ 0 0 * (M₁ 1 1 - M₂ 1 1)| ≤ ‖T₂ p‖ * ‖T₁ p - T₂ p‖ := by
      rw [abs_mul]
      exact mul_le_mul (hentry₂ 0 0) (hdiff 1 1) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have t3 : |-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0| ≤ ‖T₁ p - T₂ p‖ * ‖T₁ p‖ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul (hdiff 0 1) (hentry₁ 1 0) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have t4 : |M₂ 0 1 * (M₁ 1 0 - M₂ 1 0)| ≤ ‖T₂ p‖ * ‖T₁ p - T₂ p‖ := by
      rw [abs_mul]
      exact mul_le_mul (hentry₂ 0 1) (hdiff 1 0) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have h12 := abs_add_le ((M₁ 0 0 - M₂ 0 0) * M₁ 1 1) (M₂ 0 0 * (M₁ 1 1 - M₂ 1 1))
    have h34 := abs_sub (-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0) (M₂ 0 1 * (M₁ 1 0 - M₂ 1 0))
    have hall := abs_add_le ((M₁ 0 0 - M₂ 0 0) * M₁ 1 1 + M₂ 0 0 * (M₁ 1 1 - M₂ 1 1))
      (-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0 - M₂ 0 1 * (M₁ 1 0 - M₂ 1 0))
    linarith
  have hQ : |(M₁.trace ^ 2 - 4 * M₁.det) / 2 - (M₂.trace ^ 2 - 4 * M₂.det) / 2| ≤
      (|M₁.trace ^ 2 - M₂.trace ^ 2| + 4 * |M₁.det - M₂.det|) / 2 := by
    have hsplit : (M₁.trace ^ 2 - 4 * M₁.det) / 2 - (M₂.trace ^ 2 - 4 * M₂.det) / 2 =
        ((M₁.trace ^ 2 - M₂.trace ^ 2) - 4 * (M₁.det - M₂.det)) / 2 := by ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs := abs_sub (M₁.trace ^ 2 - M₂.trace ^ 2) (4 * (M₁.det - M₂.det))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hs
    linarith
  linarith

private lemma umbilicDefect_eq_zero_iff
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hSA : IsSelfAdjointEndom B) (p : S2) :
    umbilicDefect B p = 0 ↔ p ∈ umbilicSet B := by
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have htr : (endomInChart B p (extChartAt (𝓡 2) p p)).trace = M.trace := by
    rw [endomInChart_trace_eq B p hy, trace_endom_congr B hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdet : (endomInChart B p (extChartAt (𝓡 2) p p)).det = M.det := by
    rw [endomInChart_det_eq B p hy, det_endom_congr B hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hMsymm : M 0 1 = M 1 0 := by
    rw [show M 0 1 = inner ℝ (ob 0) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 0 1,
        show M 1 0 = inner ℝ (ob 1) (B p (ob 0)) from orthoMatrix_entry_eq (B p) 1 0]
    exact (hSA p (ob 0) (ob 1)).symm.trans (real_inner_comm _ _)
  have hdisc : (M.trace ^ 2 - 4 * M.det) / 2 = ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1) ^ 2) / 2 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, ← hMsymm]; ring
  unfold umbilicDefect
  simp only [htr, hdet, hdisc]
  have hnn : 0 ≤ ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1) ^ 2) / 2 := by positivity
  rw [Real.sqrt_eq_zero hnn]
  constructor
  · intro h0
    have hdiag : M 0 0 = M 1 1 := by nlinarith
    have hoff : M 0 1 = 0 := by nlinarith
    have hoff' : M 1 0 = 0 := by linarith
    refine ⟨M 0 0, ?_⟩
    ext v
    have hv : v = ob.repr v 0 • ob 0 + ob.repr v 1 • ob 1 := by
      have hsum := ob.sum_repr v
      rw [Fin.sum_univ_two] at hsum
      exact hsum.symm
    have hB0 : B p (ob 0) = M 0 0 • ob 0 := by
      have hs := ob.sum_repr (B p (ob 0))
      rw [Fin.sum_univ_two] at hs
      have c0 : ob.repr (B p (ob 0)) 0 = M 0 0 := by
        rw [OrthonormalBasis.repr_apply_apply]; exact (orthoMatrix_entry_eq (B p) 0 0).symm
      have c1 : ob.repr (B p (ob 0)) 1 = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (orthoMatrix_entry_eq (B p) 1 0).symm.trans hoff'
      rw [c0, c1, zero_smul, add_zero] at hs
      exact hs.symm
    have hB1 : B p (ob 1) = M 0 0 • ob 1 := by
      have hs := ob.sum_repr (B p (ob 1))
      rw [Fin.sum_univ_two] at hs
      have c0 : ob.repr (B p (ob 1)) 0 = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (orthoMatrix_entry_eq (B p) 0 1).symm.trans hoff
      have c1 : ob.repr (B p (ob 1)) 1 = M 0 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (orthoMatrix_entry_eq (B p) 1 1).symm.trans hdiag.symm
      rw [c0, c1, zero_smul, zero_add] at hs
      exact hs.symm
    calc B p v = ob.repr v 0 • B p (ob 0) + ob.repr v 1 • B p (ob 1) := by
            conv_lhs => rw [hv]
            rw [map_add, map_smul, map_smul]
      _ = M 0 0 • (ob.repr v 0 • ob 0 + ob.repr v 1 • ob 1) := by
            rw [hB0, hB1, smul_add, smul_comm (ob.repr v 0), smul_comm (ob.repr v 1)]
      _ = (M 0 0 • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p)) v := by
            rw [← hv]; simp
  · rintro ⟨c, hc⟩
    have h00 : M 0 0 = c := by
      rw [show M 0 0 = inner ℝ (ob 0) (B p (ob 0)) from orthoMatrix_entry_eq (B p) 0 0,
        hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, ob.orthonormal.1 0]
      ring
    have h11 : M 1 1 = c := by
      rw [show M 1 1 = inner ℝ (ob 1) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 1 1,
        hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, ob.orthonormal.1 1]
      ring
    have h01 : M 0 1 = 0 := by
      rw [show M 0 1 = inner ℝ (ob 0) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 0 1,
        hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        ob.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero]
    rw [h00, h11, h01]
    ring

private lemma continuous_trace_and_det_of_isC2
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hC2 : IsC2Endom B) :
    Continuous (fun p : S2 => (endomInChart B p (extChartAt (𝓡 2) p p)).trace) ∧
    Continuous (fun p : S2 => (endomInChart B p (extChartAt (𝓡 2) p p)).det) := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro p₀
    have hopen : (extChartAt (𝓡 2) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    have hcont_chart : ContinuousAt (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).trace) p₀ := by
      have h00 : ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0) p₀ := by
        have h1 : ContinuousOn (fun y => endomInChart B p₀ y 0 0) (extChartAt (𝓡 2) p₀).target :=
          (hC2 p₀ 0 0).continuousOn
        have h2 : ContinuousAt (fun y => endomInChart B p₀ y 0 0) (extChartAt (𝓡 2) p₀ p₀) :=
          h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
            ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
        exact h2.comp (continuousAt_extChartAt p₀)
      have h11 : ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1) p₀ := by
        have h1 : ContinuousOn (fun y => endomInChart B p₀ y 1 1) (extChartAt (𝓡 2) p₀).target :=
          (hC2 p₀ 1 1).continuousOn
        have h2 : ContinuousAt (fun y => endomInChart B p₀ y 1 1) (extChartAt (𝓡 2) p₀ p₀) :=
          h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
            ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
        exact h2.comp (continuousAt_extChartAt p₀)
      have heq : (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).trace) =
          (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0 +
            endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1) := by
        ext q; exact Matrix.trace_fin_two _
      rw [heq]
      exact h00.add h11
    refine hcont_chart.congr ?_
    filter_upwards [hopen] with q hq
    have h1 := endomInChart_trace_eq B p₀ ((extChartAt (𝓡 2) p₀).map_source hq)
    have h2 := endomInChart_trace_eq B q ((extChartAt (𝓡 2) q).map_source (mem_extChartAt_source q))
    have hs1 : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) = q := (extChartAt (𝓡 2) p₀).left_inv hq
    have hs2 : (extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) = q :=
      (extChartAt (𝓡 2) q).left_inv (mem_extChartAt_source q)
    rw [h1, h2, trace_endom_congr B hs1, trace_endom_congr B hs2]
  · rw [continuous_iff_continuousAt]
    intro p₀
    have hopen : (extChartAt (𝓡 2) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    have hcont_entry : ∀ k j : Fin 2,
        ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) k j) p₀ := by
      intro k j
      have h1 : ContinuousOn (fun y => endomInChart B p₀ y k j) (extChartAt (𝓡 2) p₀).target :=
        (hC2 p₀ k j).continuousOn
      have h2 : ContinuousAt (fun y => endomInChart B p₀ y k j) (extChartAt (𝓡 2) p₀ p₀) :=
        h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
          ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
      exact h2.comp (continuousAt_extChartAt p₀)
    have hcont_chart : ContinuousAt (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).det) p₀ := by
      have heq : (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).det) =
          (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0 *
              endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1 -
            endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 1 *
              endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 0) := by
        ext q; exact Matrix.det_fin_two _
      rw [heq]
      exact ((hcont_entry 0 0).mul (hcont_entry 1 1)).sub ((hcont_entry 0 1).mul (hcont_entry 1 0))
    refine hcont_chart.congr ?_
    filter_upwards [hopen] with q hq
    have h1 := endomInChart_det_eq B p₀ ((extChartAt (𝓡 2) p₀).map_source hq)
    have h2 := endomInChart_det_eq B q ((extChartAt (𝓡 2) q).map_source (mem_extChartAt_source q))
    have hs1 : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) = q := (extChartAt (𝓡 2) p₀).left_inv hq
    have hs2 : (extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) = q :=
      (extChartAt (𝓡 2) q).left_inv (mem_extChartAt_source q)
    rw [h1, h2, det_endom_congr B hs1, det_endom_congr B hs2]

private lemma exists_opNorm_bound_of_isC2_selfAdjoint
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hC2 : IsC2Endom B) (hSA : IsSelfAdjointEndom B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : S2, ‖B p‖ ≤ C := by
  obtain ⟨htr, hdet⟩ := continuous_trace_and_det_of_isC2 hC2
  let φ : S2 → ℝ := fun p =>
    (endomInChart B p (extChartAt (𝓡 2) p p)).trace ^ 2 -
      2 * (endomInChart B p (extChartAt (𝓡 2) p p)).det
  have hφ_cont : Continuous φ := (htr.pow 2).sub (continuous_const.mul hdet)
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
  refine ⟨Real.sqrt (max C₀ 0), Real.sqrt_nonneg _, fun p => ?_⟩
  have hφ_le : φ p ≤ max C₀ 0 := (le_abs_self (φ p)).trans ((hC₀ p (Set.mem_univ p)).trans (le_max_left _ _))
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have htr_eq : (endomInChart B p (extChartAt (𝓡 2) p p)).trace = M.trace := by
    rw [endomInChart_trace_eq B p hy, trace_endom_congr B hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdet_eq : (endomInChart B p (extChartAt (𝓡 2) p p)).det = M.det := by
    rw [endomInChart_det_eq B p hy, det_endom_congr B hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hMsymm : M 0 1 = M 1 0 := by
    rw [show M 0 1 = inner ℝ (ob 0) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 0 1,
        show M 1 0 = inner ℝ (ob 1) (B p (ob 0)) from orthoMatrix_entry_eq (B p) 1 0]
    exact (hSA p (ob 0) (ob 1)).symm.trans (real_inner_comm _ _)
  have hφ_eq : φ p = (M 0 0) ^ 2 + 2 * (M 0 1) ^ 2 + (M 1 1) ^ 2 := by
    dsimp only [φ]
    rw [htr_eq, hdet_eq, Matrix.trace_fin_two, Matrix.det_fin_two, ← hMsymm]
    ring
  refine ContinuousLinearMap.opNorm_le_bound (B p) (Real.sqrt_nonneg _) fun v => ?_
  have hv_norm : ‖v‖ ^ 2 = (ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2 := by
    have h1 := ob.repr.norm_map v
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hBv_norm : ‖B p v‖ ^ 2 = (ob.repr (B p v) 0) ^ 2 + (ob.repr (B p v) 1) ^ 2 := by
    have h1 := ob.repr.norm_map (B p v)
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin 2, ob.repr (B p v) i = M i 0 * ob.repr v 0 + M i 1 * ob.repr v 1 := by
    intro i
    have hv_sum := ob.sum_repr v
    rw [Fin.sum_univ_two] at hv_sum
    have hBv : B p v = ob.repr v 0 • B p (ob 0) + ob.repr v 1 • B p (ob 1) := by
      conv_lhs => rw [← hv_sum]
      rw [map_add, map_smul, map_smul]
    rw [hBv, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
    rw [← orthoMatrix_entry_eq (B p) i 0, ← orthoMatrix_entry_eq (B p) i 1]
    ring
  have hsq_bound : ‖B p v‖ ^ 2 ≤ (Real.sqrt (max C₀ 0) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right C₀ 0), hBv_norm, hv_norm, hcoord 0, hcoord 1]
    have hcs1 : (M 0 0 * ob.repr v 0 + M 0 1 * ob.repr v 1) ^ 2 ≤
        ((M 0 0) ^ 2 + (M 0 1) ^ 2) * ((ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2) := by
      nlinarith [sq_nonneg (M 0 0 * ob.repr v 1 - M 0 1 * ob.repr v 0)]
    have hcs2 : (M 1 0 * ob.repr v 0 + M 1 1 * ob.repr v 1) ^ 2 ≤
        ((M 1 0) ^ 2 + (M 1 1) ^ 2) * ((ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2) := by
      nlinarith [sq_nonneg (M 1 0 * ob.repr v 1 - M 1 1 * ob.repr v 0)]
    rw [← hMsymm] at hcs2 ⊢
    nlinarith [hφ_eq, hφ_le, sq_nonneg (ob.repr v 0), sq_nonneg (ob.repr v 1)]
  nlinarith [norm_nonneg (B p v), mul_nonneg (Real.sqrt_nonneg (max C₀ 0)) (norm_nonneg v)]

end RH

private lemma two_le_inf : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private noncomputable def dval (p : S2) : TangentSpace (𝓡 2) p →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p

private noncomputable def matCLM (T : Matrix (Fin 3) (Fin 3) ℝ) : E3 →L[ℝ] E3 :=
  ∑ i : Fin 3, ∑ j : Fin 3, T i j • (EuclideanSpace.proj j).smulRight (basisVec3 i)

private noncomputable def shapeOf
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (T : S2 → Matrix (Fin 3) (Fin 3) ℝ) (p : S2) :
    TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  letI : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let dι : TangentSpace (𝓡 2) p →L[ℝ] E3 :=
    mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p
  dι.adjoint.comp ((matCLM (T p)).comp dι)

private lemma polyShapeOp_eq_shapeOf
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) :
    polyShapeOp A = shapeOf (evalPolyMat A) := rfl

private lemma inner_shapeOf
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (T : S2 → Matrix (Fin 3) (Fin 3) ℝ) (p : S2) (u v : TangentSpace (𝓡 2) p) :
    inner ℝ (shapeOf T p u) v = inner ℝ (matCLM (T p) (dval p u)) (dval p v) := by
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  letI : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  exact ContinuousLinearMap.adjoint_inner_left (dval p) v (matCLM (T p) (dval p u))

private lemma matCLM_apply (T : Matrix (Fin 3) (Fin 3) ℝ) (a : E3) (i : Fin 3) :
    matCLM T a i = ∑ j : Fin 3, T i j * a j := by
  simp only [matCLM, basisVec3, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp

private lemma inner_matCLM (T : Matrix (Fin 3) (Fin 3) ℝ) (a b : E3) :
    inner ℝ (matCLM T a) b = ∑ i : Fin 3, ∑ j : Fin 3, T i j * a j * b i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matCLM_apply]
  simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma dval_orth (p : S2) (v : TangentSpace (𝓡 2) p) :
    ∑ i : Fin 3, dval p v i * (p : E3) i = 0 := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have hr := range_mfderiv_coe_sphere (E := E3) (n := 2) p
  have hm : dval p v ∈ (ℝ ∙ (p : E3))ᗮ := by
    rw [← hr]
    exact ⟨v, rfl⟩
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm
  rw [PiLp.inner_apply] at h
  simpa [mul_comm] using h

private lemma tang_sum (T : Matrix (Fin 3) (Fin 3) ℝ) (x : S2) (a b : E3)
    (ha : ∑ i : Fin 3, a i * (x : E3) i = 0) (hb : ∑ i : Fin 3, b i * (x : E3) i = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, (tangProj x * T * tangProj x) i j * a j * b i =
      ∑ i : Fin 3, ∑ j : Fin 3, T i j * a j * b i := by
  have h1 : Matrix.mulVec (tangProj x) (fun j => a j) = fun j => a j := by
    funext i
    simp only [Matrix.mulVec, dotProduct, tangProj, Matrix.of_apply]
    have : ∀ j, ((if i = j then (1 : ℝ) else 0) - (x : E3) i * (x : E3) j) * a j =
        (if i = j then a j else 0) - (x : E3) i * (a j * (x : E3) j) := by
      intro j; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha]
    simp
  have h2 : Matrix.vecMul (fun j => b j) (tangProj x) = fun j => b j := by
    funext i
    simp only [Matrix.vecMul, dotProduct, tangProj, Matrix.of_apply]
    have : ∀ j, b j * ((if j = i then (1 : ℝ) else 0) - (x : E3) j * (x : E3) i) =
        (if j = i then b j else 0) - (x : E3) i * (b j * (x : E3) j) := by
      intro j; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hb]
    simp
  have hgen : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      ∑ i : Fin 3, ∑ j : Fin 3, M i j * a j * b i = dotProduct (fun j => b j) (Matrix.mulVec M (fun j => a j)) := by
    intro M
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hgen, hgen, ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h2]

private lemma polyShapeOp_eq_tang
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) :
    polyShapeOp A = shapeOf (tangAmbientMatrix A) := by
  rw [polyShapeOp_eq_shapeOf]
  funext p
  ext1 u
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_shapeOf, inner_shapeOf, inner_matCLM, inner_matCLM]
  exact (tang_sum _ p _ _ (dval_orth p u) (dval_orth p v)).symm

private noncomputable def psi (p : S2) (y : E2) : E3 := ((extChartAt (𝓡 2) p).symm y : S2)

private lemma contDiff_psi (p : S2) : ContDiff ℝ ∞ (psi p) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ (psi p) :=
    (contMDiff_coe_sphere (n := 2) (E := E3)).comp (contMDiff_extChartAt_symm p)
  exact contMDiff_iff_contDiff.mp h

private lemma dval_dInv (p : S2) (y w : E2) :
    dval ((extChartAt (𝓡 2) p).symm y) (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y w) =
      fderiv ℝ (psi p) y w := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y :=
    (contMDiff_extChartAt_symm p y).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3)
      ((extChartAt (𝓡 2) p).symm y) :=
    ((contMDiff_coe_sphere (n := 2) (E := E3) (m := ∞)) _).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) y h2 h1 w
  unfold dval
  refine hcomp.symm.trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

private lemma metric_mul_endom
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ : S2) (y : E2) (a b : Fin 2) :
    (metricInChart p₀ y * endomInChart B p₀ y) a b =
      inner ℝ (B ((extChartAt (𝓡 2) p₀).symm y)
          (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y (basisVec2 b)))
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y (basisVec2 a)) := by
  let e := extChartAt (𝓡 2) p₀
  let q := e.symm y
  let dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd := mfderiv (𝓡 2) (𝓡 2) e q
  have hB_exp : ∀ j : Fin 2, B q (dInv (basisVec2 j)) =
      ∑ k : Fin 2, endomInChart B p₀ y k j • dInv (basisVec2 k) := by
    intro j
    have h1 := congr_arg (fun T => T (B q (dInv (basisVec2 j)))) (mfderiv_extChartAt_symm_comp p₀ y)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    let v : E2 := dFwd (B q (dInv (basisVec2 j)))
    have hv : v = v 0 • basisVec2 0 + v 1 • basisVec2 1 := (toE2_eta v).symm
    calc B q (dInv (basisVec2 j)) = dInv v := h1.symm
      _ = dInv (v 0 • basisVec2 0 + v 1 • basisVec2 1) := by rw [← hv]
      _ = v 0 • dInv (basisVec2 0) + v 1 • dInv (basisVec2 1) :=
          (map_add dInv _ _).trans (congr_arg₂ (· + ·) (map_smul dInv _ _) (map_smul dInv _ _))
      _ = ∑ k : Fin 2, endomInChart B p₀ y k j • dInv (basisVec2 k) :=
          (Fin.sum_univ_two (fun k => endomInChart B p₀ y k j • dInv (basisVec2 k))).symm
  change _ = inner ℝ (B q (dInv (basisVec2 b))) (dInv (basisVec2 a))
  rw [real_inner_comm, hB_exp b, inner_sum]
  simp only [Matrix.mul_apply, metricInChart, Matrix.of_apply, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Smooth coefficient functions in the chart formula. -/
private noncomputable def coef
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k b : Fin 2) (r s : Fin 3) (y : E2) : ℝ :=
  ∑ a : Fin 2, invMetricInChart p y k a *
    (fderiv ℝ (psi p) y (basisVec2 a) r * fderiv ℝ (psi p) y (basisVec2 b) s)

private lemma contDiff_dpsi (p : S2) (a : Fin 2) (r : Fin 3) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ (psi p) y (basisVec2 a) r) := by
  have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ (psi p) y (basisVec2 a)) :=
    (ContinuousLinearMap.apply ℝ E3 (basisVec2 a)).contDiff.comp
      ((contDiff_psi p).fderiv_right (by simp))
  exact (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.comp h1

private lemma contDiff_coef
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k b : Fin 2) (r s : Fin 3) : ContDiff ℝ ∞ (coef p k b r s) := by
  unfold coef
  exact ContDiff.sum fun a _ => (contDiff_invMetricInChart p k a).mul
    ((contDiff_dpsi p a r).mul (contDiff_dpsi p b s))

private lemma endom_shapeOf
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (T : S2 → Matrix (Fin 3) (Fin 3) ℝ) (p : S2) (k b : Fin 2) (y : E2) :
    endomInChart (shapeOf T) p y k b =
      ∑ r : Fin 3, ∑ s : Fin 3, T ((extChartAt (𝓡 2) p).symm y) r s * coef p k b r s y := by
  have h : endomInChart (shapeOf T) p y =
      invMetricInChart p y * (metricInChart p y * endomInChart (shapeOf T) p y) := by
    rw [← Matrix.mul_assoc, (invMetricInChart_mul p y).1, Matrix.one_mul]
  rw [h, Matrix.mul_apply]
  simp_rw [metric_mul_endom, inner_shapeOf, dval_dInv, inner_matCLM]
  simp only [coef, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

private lemma psi_ne (p : S2) (y : E2) : psi p y ≠ 0 := by
  have h : ‖psi p y‖ = 1 := by simp [psi]
  intro h0
  rw [h0, norm_zero] at h
  exact zero_ne_one h

private lemma radial_val (f : S2 → ℝ) (x : S2) : radialExtend f (x : E3) = f x := by
  have hx : ‖(x : E3)‖ = 1 := by simp
  have h0 : (x : E3) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
  unfold radialExtend
  rw [dif_neg h0]
  congr 1
  apply Subtype.ext
  simp [hx]

private lemma comp_symm_eq (f : S2 → ℝ) (p : S2) :
    (fun y => f ((extChartAt (𝓡 2) p).symm y)) = fun y => radialExtend f (psi p y) := by
  funext y
  exact (radial_val f _).symm

private lemma contDiff_comp_symm {f : S2 → ℝ} (hf : ContDiffOn ℝ 2 (radialExtend f) {0}ᶜ)
    (p : S2) : ContDiff ℝ 2 (fun y => f ((extChartAt (𝓡 2) p).symm y)) := by
  rw [comp_symm_eq, ← contDiffOn_univ]
  exact hf.comp ((contDiff_psi p).of_le two_le_inf).contDiffOn (fun y _ => psi_ne p y)

private lemma partial_comp_symm {f : S2 → ℝ} (hf : ContDiffOn ℝ 2 (radialExtend f) {0}ᶜ)
    (p : S2) (i : Fin 2) (y : E2) :
    partialDeriv2 (fun y => f ((extChartAt (𝓡 2) p).symm y)) i y =
      ∑ m : Fin 3, partialDeriv3 (radialExtend f) m
        (((extChartAt (𝓡 2) p).symm y : S2) : E3) * fderiv ℝ (psi p) y (basisVec2 i) m := by
  rw [comp_symm_eq]
  have h1 : DifferentiableAt ℝ (radialExtend f) (psi p y) :=
    (hf.contDiffAt (isOpen_compl_singleton.mem_nhds (psi_ne p y))).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (psi p) y := (contDiff_psi p).differentiable (by simp) y
  have hc := (h1.hasFDerivAt.comp y h2.hasFDerivAt).fderiv
  unfold partialDeriv2 partialDeriv3
  change fderiv ℝ (radialExtend f ∘ psi p) y (basisVec2 i) = _
  rw [hc, ContinuousLinearMap.comp_apply]
  set w : E3 := fderiv ℝ (psi p) y (basisVec2 i)
  have hw : w = ∑ m : Fin 3, w m • basisVec3 m := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, basisVec3]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma isC2_shapeOf
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    {T : S2 → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ r s, ContDiffOn ℝ 2 (radialExtend (fun x => T x r s)) {0}ᶜ) :
    IsC2Endom (shapeOf T) := by
  intro p k j
  refine ContDiff.contDiffOn ?_
  simp_rw [endom_shapeOf]
  exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
    (contDiff_comp_symm (hT r s) p).mul ((contDiff_coef p k j r s).of_le two_le_inf)

private lemma contDiffOn_eval {s : Set E3} {g : Fin 3 → E3 → ℝ}
    (hg : ∀ k, ContDiffOn ℝ 2 (g k) s) (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => g k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hg n)

private lemma radial_poly {f : S2 → ℝ} (P : MvPolynomial (Fin 3) ℝ)
    (hP : ∀ x : S2, f x = MvPolynomial.eval (fun k => (x : E3) k) P) :
    ContDiffOn ℝ 2 (radialExtend f) {0}ᶜ := by
  have h : ContDiffOn ℝ 2 (fun y : E3 =>
      MvPolynomial.eval (fun k => ‖y‖⁻¹ * y k) P) {0}ᶜ := by
    refine contDiffOn_eval (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_) (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend
  rw [dif_neg (show ¬ y = 0 from hy), hP]
  simp

private lemma tang_poly
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (r s : Fin 3) :
    ∃ P : MvPolynomial (Fin 3) ℝ, ∀ x : S2,
      tangAmbientMatrix A x r s = MvPolynomial.eval (fun k => (x : E3) k) P := by
  let Q : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) :=
    Matrix.of fun i j => (if i = j then 1 else 0) - MvPolynomial.X i * MvPolynomial.X j
  refine ⟨(Q * A * Q) r s, fun x => ?_⟩
  have hQ : ∀ i j, tangProj x i j = MvPolynomial.eval (fun k => (x : E3) k) (Q i j) := by
    intro i j
    simp only [tangProj, Q, Matrix.of_apply, map_sub, map_mul, MvPolynomial.eval_X]
    split_ifs <;> simp
  simp only [tangAmbientMatrix, Matrix.mul_apply, map_sum, map_mul, hQ, evalPolyMat,
    Matrix.of_apply]

private lemma radial_tang (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (r s : Fin 3) :
    ContDiffOn ℝ 2 (radialExtend (fun x => tangAmbientMatrix A x r s)) {0}ᶜ := by
  obtain ⟨P, hP⟩ := tang_poly A r s
  exact radial_poly P hP

private lemma isC2_polyShapeOp
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : IsC2Endom (polyShapeOp A) := by
  rw [polyShapeOp_eq_tang]
  exact isC2_shapeOf (radial_tang A)

private lemma isSelfAdjoint_shapeOf
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {T : S2 → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ x r s, T x r s = T x s r) :
    IsSelfAdjointEndom (shapeOf T) := by
  intro p u v
  rw [real_inner_comm (shapeOf T p v) u, inner_shapeOf, inner_shapeOf, inner_matCLM, inner_matCLM, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hT p j i]; ring

private lemma isSelfAdjoint_polyShapeOp
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)} (hA : A.IsSymm) :
    IsSelfAdjointEndom (polyShapeOp A) := by
  rw [polyShapeOp_eq_shapeOf]
  refine isSelfAdjoint_shapeOf fun x r s => ?_
  simp only [evalPolyMat, Matrix.of_apply]
  rw [hA.apply s r]

private lemma tang_symm {A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)} (hA : A.IsSymm)
    (x : S2) (r s : Fin 3) : tangAmbientMatrix A x r s = tangAmbientMatrix A x s r := by
  have hP : (tangProj x).transpose = tangProj x := by
    ext i j
    simp only [tangProj, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
    ring
  have hE : (evalPolyMat A x).transpose = evalPolyMat A x := by
    ext i j
    simp only [evalPolyMat, Matrix.transpose_apply, Matrix.of_apply]
    rw [hA.apply i j]
  have h : (tangAmbientMatrix A x).transpose = tangAmbientMatrix A x := by
    unfold tangAmbientMatrix
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hP, hE, Matrix.mul_assoc]
  exact congr_fun (congr_fun h s) r

private lemma abs_inner_matCLM_le (T : Matrix (Fin 3) (Fin 3) ℝ) {δ : ℝ}
    (hT : ∀ i j, |T i j| ≤ δ) (a b : E3) :
    |inner ℝ (matCLM T a) b| ≤ 9 * δ * (‖a‖ * ‖b‖) := by
  rw [inner_matCLM]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hT 0 0)
  have hn : ∀ (c : E3) (i : Fin 3), |c i| ≤ ‖c‖ := fun c i => by
    simpa using PiLp.norm_apply_le c i
  have ht : ∀ i j, |T i j * a j * b i| ≤ δ * (‖a‖ * ‖b‖) := by
    intro i j
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul (hT i j) (mul_le_mul (hn a j) (hn b i) (abs_nonneg _) (norm_nonneg _))
      (by positivity) hδ
  calc |∑ i : Fin 3, ∑ j : Fin 3, T i j * a j * b i|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, |T i j * a j * b i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, δ * (‖a‖ * ‖b‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = 9 * δ * (‖a‖ * ‖b‖) := by simp; ring

private lemma dval_bound
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : S2) (v : TangentSpace (𝓡 2) p), ‖dval p v‖ ≤ C * ‖v‖ := by
  let T : S2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1
  have hC2 : IsC2Endom (shapeOf T) := isC2_shapeOf fun r s =>
    radial_poly (MvPolynomial.C ((1 : Matrix (Fin 3) (Fin 3) ℝ) r s)) (fun x => by simp [T])
  have hSA : IsSelfAdjointEndom (shapeOf T) := isSelfAdjoint_shapeOf fun x r s => by
    simp [T, Matrix.one_apply, eq_comm]
  obtain ⟨C, hC0, hC⟩ := RH.exists_opNorm_bound_of_isC2_selfAdjoint hC2 hSA
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun p v => ?_⟩
  have h1 : inner ℝ (shapeOf T p v) v = ‖dval p v‖ ^ 2 := by
    rw [inner_shapeOf, ← real_inner_self_eq_norm_sq]
    congr 1
    ext i
    rw [matCLM_apply]
    simp [T, Matrix.one_apply]
  have h2 : ‖dval p v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    rw [← h1]
    calc inner ℝ (shapeOf T p v) v ≤ ‖shapeOf T p v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (C * ‖v‖) * ‖v‖ := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hC p)
      _ = C * ‖v‖ ^ 2 := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hC0]
  exact h2

private theorem h3_main : OMA.R_mo_283568_R1_H4_R1.H3 := by
  intro _ _ A T hA hTC hTU hTD
  let TT : S2 → Matrix (Fin 3) (Fin 3) ℝ := fun x => Matrix.of fun r s => T r s x
  have hTT : ∀ r s, ContDiffOn ℝ 2 (radialExtend (fun x => TT x r s)) {0}ᶜ := hTC
  have hsymm : ∀ x r s, TT x r s = TT x s r := by
    intro x r s
    refine tendsto_nhds_unique ((hTU r s).tendsto_at x) ?_
    have h := (hTU s r).tendsto_at x
    refine h.congr fun n => ?_
    exact tang_symm (hA n) x s r
  refine ⟨shapeOf TT, isC2_shapeOf hTT, isSelfAdjoint_shapeOf hsymm, ?_, ?_⟩
  · intro ε hε
    obtain ⟨C, hC0, hC⟩ := dval_bound
    set δ : ℝ := ε / (2 * (9 * C ^ 2 + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hev : ∀ᶠ n in atTop, ∀ (rs : Fin 3 × Fin 3) (x : S2),
        |tangAmbientMatrix (A n) x rs.1 rs.2 - TT x rs.1 rs.2| < δ := by
      rw [eventually_all]
      intro rs
      filter_upwards [Metric.tendstoUniformly_iff.mp (hTU rs.1 rs.2) δ hδ0] with n hn x
      have := hn x
      rw [dist_comm, Real.dist_eq] at this
      exact this
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn p => ?_⟩
    have hb : ‖polyShapeOp (A n) p - shapeOf TT p‖ ≤ 9 * δ * C ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      set D : TangentSpace (𝓡 2) p := (polyShapeOp (A n) p - shapeOf TT p) u with hD
      have h1 : inner ℝ D D =
          inner ℝ (matCLM (tangAmbientMatrix (A n) p - TT p) (dval p u)) (dval p D) := by
        conv_lhs => rw [show inner ℝ D D = inner ℝ ((polyShapeOp (A n) p - shapeOf TT p) u) D from rfl]
        rw [sub_apply, inner_sub_left, polyShapeOp_eq_tang, inner_shapeOf,
          inner_shapeOf, inner_matCLM, inner_matCLM, inner_matCLM, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.sub_apply]; ring
      have h2 := abs_inner_matCLM_le (tangAmbientMatrix (A n) p - TT p) (δ := δ)
        (fun i j => (hN n hn (i, j) p).le) (dval p u) (dval p D)
      rw [← h1, abs_of_nonneg real_inner_self_nonneg, real_inner_self_eq_norm_sq] at h2
      have h3 : ‖dval p u‖ * ‖dval p D‖ ≤ (C * ‖u‖) * (C * ‖D‖) :=
        mul_le_mul (hC p u) (hC p D) (norm_nonneg _) (by positivity)
      have h4 : ‖D‖ ^ 2 ≤ (9 * δ * C ^ 2 * ‖u‖) * ‖D‖ := by
        refine h2.trans ?_
        calc 9 * δ * (‖dval p u‖ * ‖dval p D‖) ≤ 9 * δ * ((C * ‖u‖) * (C * ‖D‖)) := by gcongr
          _ = _ := by ring
      rcases (norm_nonneg D).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · rw [sq] at h4
        exact le_of_mul_le_mul_right h4 h0
    refine hb.trans_lt ?_
    have hden : (0 : ℝ) < 2 * (9 * C ^ 2 + 1) := by positivity
    have : δ * (2 * (9 * C ^ 2 + 1)) = ε := by rw [hδ]; field_simp
    nlinarith [sq_nonneg C, mul_nonneg hδ0.le (sq_nonneg C)]
  · intro p k j i
    set y := extChartAt (𝓡 2) p p
    have hform : ∀ {T' : S2 → Matrix (Fin 3) (Fin 3) ℝ},
        (∀ r s, ContDiffOn ℝ 2 (radialExtend (fun x => T' x r s)) {0}ᶜ) →
        partialDeriv2 (fun y => endomInChart (shapeOf T') p y k j) i y =
          ∑ r : Fin 3, ∑ s : Fin 3,
            ((∑ m : Fin 3, partialDeriv3 (radialExtend (fun x => T' x r s)) m
              (((extChartAt (𝓡 2) p).symm y : S2) : E3) *
                fderiv ℝ (psi p) y (basisVec2 i) m) * coef p k j r s y +
              T' ((extChartAt (𝓡 2) p).symm y) r s * partialDeriv2 (coef p k j r s) i y) := by
      intro T' hT'
      simp_rw [endom_shapeOf]
      have hd1 : ∀ r s, DifferentiableAt ℝ
          (fun y => T' ((extChartAt (𝓡 2) p).symm y) r s) y := fun r s =>
        (contDiff_comp_symm (hT' r s) p).differentiable (by simp) y
      have hd2 : ∀ r s, DifferentiableAt ℝ (coef p k j r s) y := fun r s =>
        (contDiff_coef p k j r s).differentiable (by simp) y
      rw [partialDeriv2_sum Finset.univ
        (f := fun r y => ∑ s : Fin 3, T' ((extChartAt (𝓡 2) p).symm y) r s * coef p k j r s y)
        (fun r _ => DifferentiableAt.fun_sum fun s _ => (hd1 r s).mul (hd2 r s))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [partialDeriv2_sum Finset.univ
        (f := fun s y => T' ((extChartAt (𝓡 2) p).symm y) r s * coef p k j r s y) (fun s _ => (hd1 r s).mul (hd2 r s))]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [partialDeriv2_mul (hd1 r s) (hd2 r s), partial_comp_symm (hT' r s)]
    rw [hform hTT]
    simp_rw [polyShapeOp_eq_tang]
    refine Tendsto.congr (fun n => (hform (radial_tang (A n))).symm) ?_
    refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ?_
    refine ((tendsto_finsetSum _ fun m _ => (hTD r s m _).mul_const _).mul_const _).add ?_
    exact ((hTU r s).tendsto_at _).mul_const _

end OMA.P_mo_283568_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1.H3 := OMA.P_mo_283568_R1_H4_R1_H3.h3_main
