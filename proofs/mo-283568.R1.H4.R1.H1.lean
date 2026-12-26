import OMAReductions.R_mo_283568_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H1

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


private lemma fact_finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩


/-- Radial projection from the punctured space `ℝ³ \ {0}` onto `S²` is smooth. -/
private def nzOpens : TopologicalSpace.Opens E3 := ⟨{y : E3 | y ≠ 0}, isOpen_ne⟩

private noncomputable def radProjOpen (y : nzOpens) : S2 :=
  ⟨‖(y : E3)‖⁻¹ • (y : E3), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)⟩

private lemma contMDiff_radProjOpen (m : ℕ∞) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 2) m radProjOpen := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  let ρ : nzOpens → E3 := fun y => ‖(y : E3)‖⁻¹ • (y : E3)
  have hρ_mem : ∀ y : nzOpens, ρ y ∈ Metric.sphere (0 : E3) 1 := fun y => by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [ρ]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)
  have hρ_md : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) m ρ := by
    intro y
    refine (contMDiffAt_subtype_iff (U := nzOpens) (f := fun w : E3 => ‖w‖⁻¹ • w)).mpr ?_
    rw [contMDiffAt_iff_contDiffAt]
    have hnorm : ContDiffAt ℝ m (fun w : E3 => ‖w‖) (y : E3) :=
      contDiffAt_id.norm ℝ y.2
    have hinv : ContDiffAt ℝ m (fun w : E3 => ‖w‖⁻¹) (y : E3) :=
      hnorm.inv (norm_ne_zero_iff.mpr y.2)
    exact hinv.smul contDiffAt_id
  exact hρ_md.codRestrict_sphere hρ_mem

private lemma contDiffAt_radialExtend {h : S2 → ℝ} {m : ℕ∞}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) m h) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ m (radialExtend h) y := by
  have hcomp : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) m (h ∘ radProjOpen) :=
    hh.comp (contMDiff_radProjOpen m)
  let y' : nzOpens := ⟨y, hy⟩
  have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) m (fun z : nzOpens => radialExtend h (z : E3)) y' := by
    have heq : (fun z : nzOpens => radialExtend h (z : E3)) = h ∘ radProjOpen := by
      funext z
      dsimp only [radialExtend, Function.comp_apply, radProjOpen]
      rw [dif_neg z.2]
    rw [heq]
    exact hcomp y'
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp h1)


private noncomputable def qk (z : E3) : ℝ := 1 - ‖z‖ ^ 2 / 16
private noncomputable def kk (M : ℕ) (z : E3) : ℝ := (max (qk z) 0) ^ (M + 1)

private lemma qk_cont : Continuous qk := by unfold qk; fun_prop
private lemma kk_cont (M : ℕ) : Continuous (kk M) := (qk_cont.max continuous_const).pow _
private lemma kk_nonneg (M : ℕ) (z : E3) : 0 ≤ kk M z := pow_nonneg (le_max_right _ _) _
private lemma kk_zero (M : ℕ) {z : E3} (hz : 4 ≤ ‖z‖) : kk M z = 0 := by
  unfold kk
  rw [max_eq_right (by unfold qk; nlinarith), zero_pow (Nat.succ_ne_zero _)]
private lemma kk_supp (M : ℕ) : HasCompactSupport (kk M) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) 4) fun z hz => kk_zero M ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact hz.le
private lemma kk_int (M : ℕ) : Integrable (kk M) (volume : Measure E3) :=
  (kk_cont M).integrable_of_hasCompactSupport (kk_supp M)
private lemma kk_pos (M : ℕ) : 0 < ∫ z : E3, kk M z := by
  refine (kk_cont M).integral_pos_of_hasCompactSupport_nonneg_nonzero (kk_supp M) (kk_nonneg M)
    (x := 0) ?_
  simp [kk, qk]

private lemma one_dim (M : ℕ) :
    (M + 2 : ℝ) * ∫ r in (0 : ℝ)..4, r ^ 4 * (1 - r ^ 2 / 16) ^ (M + 1) ≤
      24 * ∫ r in (0 : ℝ)..4, r ^ 2 * (1 - r ^ 2 / 16) ^ (M + 1) := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 4, HasDerivAt (fun r : ℝ => r ^ 3 * (1 - r ^ 2 / 16) ^ (M + 2))
      (3 * r ^ 2 * (1 - r ^ 2 / 16) ^ (M + 2)
        - (M + 2 : ℝ) / 8 * (r ^ 4 * (1 - r ^ 2 / 16) ^ (M + 1))) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / 16) (-(2 * r / 16)) r := by
      have := ((hasDerivAt_pow 2 r).div_const 16).const_sub 1
      simpa using this
    have h2 := (hasDerivAt_pow 3 r).mul (h1.pow (M + 2))
    refine h2.congr_deriv ?_
    push_cast
    simp only [Pi.pow_apply, show M + 2 - 1 = M + 1 by omega]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h
  have hz : (4 : ℝ) ^ 3 * (1 - 4 ^ 2 / 16) ^ (M + 2) - 0 ^ 3 * (1 - 0 ^ 2 / 16) ^ (M + 2) = 0 := by
    norm_num
  rw [hz] at h
  have hm : ∫ r in (0 : ℝ)..4, 3 * r ^ 2 * (1 - r ^ 2 / 16) ^ (M + 2) ≤
      ∫ r in (0 : ℝ)..4, 3 * (r ^ 2 * (1 - r ^ 2 / 16) ^ (M + 1)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => ?_
    have hu : 0 ≤ 1 - r ^ 2 / 16 := by nlinarith [hr.1, hr.2]
    have hu1 : 1 - r ^ 2 / 16 ≤ 1 := by nlinarith [sq_nonneg r]
    have := pow_le_pow_of_le_one hu hu1 (show M + 1 ≤ M + 2 by omega)
    nlinarith [sq_nonneg r]
  rw [intervalIntegral.integral_const_mul] at hm
  linarith

private lemma polar (M j : ℕ) :
    ∫ z : E3, ‖z‖ ^ j * kk M z =
      (3 * (volume : Measure E3).real (Metric.ball 0 1)) *
        ∫ r in (0 : ℝ)..4, r ^ (j + 2) * (1 - r ^ 2 / 16) ^ (M + 1) := by
  have h := integral_fun_norm_addHaar (volume : Measure E3)
    (fun r : ℝ => r ^ j * (max (1 - r ^ 2 / 16) 0) ^ (M + 1))
  have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  simp only [h3, smul_eq_mul, nsmul_eq_mul] at h
  have hL : ∫ z : E3, ‖z‖ ^ j * kk M z =
      ∫ z : E3, ‖z‖ ^ j * (max (1 - ‖z‖ ^ 2 / 16) 0) ^ (M + 1) := rfl
  rw [hL, h]
  have hI : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) * (y ^ j * (max (1 - y ^ 2 / 16) 0) ^ (M + 1)) =
      ∫ r in (0 : ℝ)..4, r ^ (j + 2) * (1 - r ^ 2 / 16) ^ (M + 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    have e := MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := (volume : Measure ℝ))
      (f := fun y : ℝ => y ^ (3 - 1) * (y ^ j * (max (1 - y ^ 2 / 16) 0) ^ (M + 1)))
      (measurableSet_Ioi (a := (0 : ℝ))) (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 4 ⊆ Set.Ioi 0)
      (fun r hr => by
        have h4 : 4 < r := by
          by_contra hc
          exact hr.2 ⟨hr.1, not_lt.mp hc⟩
        have h5 : 1 - r ^ 2 / 16 ≤ 0 := by nlinarith
        show r ^ (3 - 1) * (r ^ j * (max (1 - r ^ 2 / 16) 0) ^ (M + 1)) = 0
        rw [max_eq_right h5, zero_pow (Nat.succ_ne_zero _), mul_zero, mul_zero])
    refine e.trans (setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_)
    have h5 : 0 ≤ 1 - r ^ 2 / 16 := by nlinarith [hr.1, hr.2]
    show r ^ (3 - 1) * (r ^ j * (max (1 - r ^ 2 / 16) 0) ^ (M + 1)) = _
    rw [max_eq_left h5]
    norm_num
    ring
  rw [hI]
  push_cast
  ring

private lemma second_moment (M : ℕ) :
    (M + 2 : ℝ) * ∫ z : E3, ‖z‖ ^ 2 * kk M z ≤ 24 * ∫ z : E3, kk M z := by
  have h0 := polar M 0
  have h2 := polar M 2
  simp only [pow_zero, one_mul] at h0
  rw [h0, h2]
  have hc : 0 ≤ 3 * (volume : Measure E3).real (Metric.ball 0 1) := by positivity
  have := mul_le_mul_of_nonneg_left (one_dim M) hc
  simp only [zero_add]
  norm_num at this ⊢
  linarith

private lemma first_moment (M : ℕ) :
    ∫ z : E3, kk M z * ‖z‖ ≤ 13 / Real.sqrt (M + 2) * ∫ z : E3, kk M z := by
  have hs : 0 < Real.sqrt (M + 2 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hss : Real.sqrt (M + 2 : ℝ) ^ 2 = M + 2 := Real.sq_sqrt (by positivity)
  set s := Real.sqrt (M + 2 : ℝ)
  have i2 : Integrable (fun z : E3 => ‖z‖ ^ 2 * kk M z) volume :=
    ((continuous_norm.pow 2).mul (kk_cont M)).integrable_of_hasCompactSupport (kk_supp M).mul_left
  have i1 : Integrable (fun z : E3 => kk M z * ‖z‖) volume :=
    ((kk_cont M).mul continuous_norm).integrable_of_hasCompactSupport (kk_supp M).mul_right
  have h1 : ∫ z : E3, kk M z * ‖z‖ ≤
      ∫ z : E3, (s / 2 * (‖z‖ ^ 2 * kk M z) + 1 / (2 * s) * kk M z) := by
    refine integral_mono i1 ((i2.const_mul _).add ((kk_int M).const_mul _)) fun z => ?_
    have hk := kk_nonneg M z
    have h : ‖z‖ ≤ s / 2 * ‖z‖ ^ 2 + 1 / (2 * s) := by
      have : s / 2 * ‖z‖ ^ 2 + 1 / (2 * s) - ‖z‖ = (s * ‖z‖ - 1) ^ 2 / (2 * s) := by
        field_simp
        ring
      have h' : 0 ≤ (s * ‖z‖ - 1) ^ 2 / (2 * s) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h hk
    simp only
    linarith
  rw [integral_add (i2.const_mul _) ((kk_int M).const_mul _), integral_const_mul,
    integral_const_mul] at h1
  have h2 := second_moment M
  rw [← hss] at h2
  have h3 : s / 2 * ∫ z : E3, ‖z‖ ^ 2 * kk M z ≤ 12 / s * ∫ z : E3, kk M z := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hs]
    nlinarith
  have hp := (kk_pos M).le
  have h4 : 1 / (2 * s) * ∫ z : E3, kk M z ≤ 1 / s * ∫ z : E3, kk M z := by
    refine mul_le_mul_of_nonneg_right ?_ hp
    exact one_div_le_one_div_of_le hs (by linarith)
  calc _ ≤ _ := h1
    _ ≤ 12 / s * (∫ z : E3, kk M z) + 1 / s * ∫ z : E3, kk M z := add_le_add h3 h4
    _ = _ := by ring


/-- Smoothing by the truncated kernel. -/
private noncomputable def smo (M : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E3 → V) (x : E3) : V := ∫ t : E3, kk M t • f (x - t)

private lemma smo_int (M : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E3 → V} (hf : Continuous f) (x : E3) :
    Integrable (fun t : E3 => kk M t • f (x - t)) volume :=
  ((kk_cont M).smul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (kk_supp M).smul_right

private lemma smo_fderiv (M : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    {f : E3 → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : E3) :
    HasFDerivAt (smo M f) (smo M (fderiv ℝ f) x) x := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (kk_int M).locallyIntegrable (hf.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 f) x
  exact h

private lemma smo_bound (M j : ℕ) : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    {f : E3 → V} (_ : ContDiff ℝ ∞ f) (_ : HasCompactSupport f) (C : ℝ)
    (_ : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C) (x : E3),
    ‖iteratedFDeriv ℝ j (smo M f) x‖ ≤ (∫ t : E3, kk M t) * C := by
  induction j with
  | zero =>
    intro V _ _ _ f hf hc C hC x
    simp only [norm_iteratedFDeriv_zero] at hC ⊢
    unfold smo
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((kk_int M).mul_const C) (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Real.norm_of_nonneg (kk_nonneg M t)]
    exact mul_le_mul_of_nonneg_left (hC _) (kk_nonneg M t)
  | succ j ih =>
    intro V _ _ _ f hf hc C hC x
    have h1 : fderiv ℝ (smo M f) = smo M (fderiv ℝ f) :=
      funext fun x => (smo_fderiv M hf hc x).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h1]
    refine ih (hf.fderiv_right (by simp)) (hc.fderiv (𝕜 := ℝ)) C (fun y => ?_) x
    rw [norm_iteratedFDeriv_fderiv]
    exact hC y

private lemma smo_err (M : ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    {f : E3 → V} (hf : ContDiff ℝ ∞ f) (C : ℝ) (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (x : E3) :
    ‖smo M f x - (∫ t : E3, kk M t) • f x‖ ≤
      C * (13 / Real.sqrt (M + 2) * ∫ z : E3, kk M z) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : smo M f x - (∫ t : E3, kk M t) • f x = ∫ t : E3, kk M t • (f (x - t) - f x) := by
    unfold smo
    rw [← integral_smul_const, ← integral_sub (smo_int M hf.continuous x)
      ((kk_int M).smul_const _)]
    simp only [smul_sub]
  rw [h1]
  have i1 : Integrable (fun z : E3 => kk M z * ‖z‖) volume :=
    ((kk_cont M).mul continuous_norm).integrable_of_hasCompactSupport (kk_supp M).mul_right
  calc _ ≤ ∫ t : E3, C * (kk M t * ‖t‖) := by
        refine norm_integral_le_of_norm_le (i1.const_mul C) (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg (kk_nonneg M t)]
        have hl := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := C)
          (s := Set.univ) (x := x) (y := x - t)
          (fun y _ => (hf.differentiable (by simp)) y) (fun y _ => hC y) convex_univ
          (Set.mem_univ _) (Set.mem_univ _)
        have ht : ‖x - t - x‖ = ‖t‖ := by rw [sub_sub_cancel_left, norm_neg]
        rw [ht] at hl
        have := mul_le_mul_of_nonneg_left hl (kk_nonneg M t)
        linarith
    _ = C * ∫ t : E3, kk M t * ‖t‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (first_moment M) hC0


private noncomputable def ev (P : MvPolynomial (Fin 3) ℝ) (x : E3) : ℝ :=
  MvPolynomial.eval (fun k => x k) P

private lemma ev_contDiff (P : MvPolynomial (Fin 3) ℝ) : ContDiff ℝ ∞ (ev P) := by
  unfold ev
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (by fun_prop)

private def Sep (N : ℕ) (q : E3 → E3 → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → MvPolynomial (Fin 3) ℝ) (c : ι → E3 → ℝ),
    (∀ i, (P i).totalDegree ≤ N) ∧ (∀ i, Continuous (c i)) ∧
    ∀ x y, q x y = ∑ i, ev (P i) x * c i y

private lemma Sep.mul {N N' : ℕ} {q q' : E3 → E3 → ℝ} (h : Sep N q) (h' : Sep N' q') :
    Sep (N + N') (fun x y => q x y * q' x y) := by
  obtain ⟨ι, _, P, c, h1, h2, h3⟩ := h
  obtain ⟨κ, _, P', c', h1', h2', h3'⟩ := h'
  refine ⟨ι × κ, inferInstance, fun a => P a.1 * P' a.2, fun a y => c a.1 y * c' a.2 y,
    fun a => (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h1 _) (h1' _)),
    fun a => (h2 _).mul (h2' _), fun x y => ?_⟩
  show q x y * q' x y = _
  rw [h3, h3', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ev, map_mul]
  ring

private lemma sep_one : Sep 0 (fun _ _ => 1) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 1, by simp, fun _ => continuous_const,
    by simp [ev]⟩

private lemma Sep.pow {N : ℕ} {q : E3 → E3 → ℝ} (h : Sep N q) (m : ℕ) :
    Sep (m * N) (fun x y => q x y ^ m) := by
  induction m with
  | zero => simpa using sep_one
  | succ m ih =>
    have := ih.mul h
    simpa [pow_succ, Nat.succ_mul] using this

private lemma sep_base : Sep 2 (fun x y => qk (x - y)) := by
  refine ⟨Option (Option (Fin 3)), inferInstance,
    fun a => match a with
      | none => 1 - MvPolynomial.C (1 / 16) * ∑ k : Fin 3, MvPolynomial.X k ^ 2
      | some none => 1
      | some (some k) => MvPolynomial.X k,
    fun a y => match a with
      | none => 1
      | some none => - (∑ k : Fin 3, y k ^ 2) / 16
      | some (some k) => y k / 8, ?_, ?_, ?_⟩
  · intro a
    rcases a with _ | _ | k
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k _ => ?_)
      simp [MvPolynomial.totalDegree_X_pow]
    · simp
    · simp [MvPolynomial.totalDegree_X]
  · intro a
    rcases a with _ | _ | k
    · exact continuous_const
    · exact Continuous.div_const (Continuous.neg (continuous_finset_sum _ fun k _ => by fun_prop)) _
    · show Continuous fun y : E3 => y k / 8
      fun_prop
  · intro x y
    simp only [Fintype.sum_option, ev, qk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, map_sub, map_mul, map_add, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, map_one]
    ring

private lemma smo_poly (M : ℕ) {f : E3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ y, 2 ≤ ‖y‖ → f y = 0) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ 2 * (M + 1) ∧
      ∀ x : E3, ‖x‖ < 2 → smo M f x = ev P x := by
  obtain ⟨ι, _, P, c, h1, h2, h3⟩ := sep_base.pow (M + 1)
  refine ⟨∑ i, MvPolynomial.C (∫ y : E3, c i y * f y) * P i, ?_, fun x hx => ?_⟩
  · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (h1 i).trans (by omega)
  · have e1 : smo M f x = ∫ y : E3, kk M (x - y) • f y := by
      unfold smo
      rw [← integral_sub_left_eq_self (fun y => kk M (x - y) • f y) volume x]
      simp only [sub_sub_cancel]
    have e2 : ∀ y : E3, kk M (x - y) • f y = ∑ i, ev (P i) x * (c i y * f y) := by
      intro y
      by_cases hy : 2 ≤ ‖y‖
      · simp [hs y hy]
      · have hxy : ‖x - y‖ < 4 := (norm_sub_le _ _).trans_lt (by linarith [not_le.mp hy])
        have hq : 0 ≤ qk (x - y) := by unfold qk; nlinarith [norm_nonneg (x - y)]
        have : qk (x - y) ^ (M + 1) = ∑ i, ev (P i) x * c i y := h3 x y
        simp only [kk, max_eq_left hq, smul_eq_mul]
        rw [this, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]
    simp only [e2]
    rw [integral_finset_sum]
    · simp only [ev, map_sum, map_mul, MvPolynomial.eval_C, integral_const_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro i _
      exact (((h2 i).mul hf).integrable_of_hasCompactSupport hc.mul_left).const_mul _


private lemma cs_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E3 → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have h1 : Continuous (iteratedFDeriv ℝ j f) := hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous h1
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private theorem approx {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ y, 2 ≤ ‖y‖ → f y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ n ∧
      ∀ x : E3, ‖x‖ < 2 →
        |ev P x - f x| ≤ C / Real.sqrt (n + 1) ∧
        ‖fderiv ℝ (ev P) x - fderiv ℝ f x‖ ≤ C / Real.sqrt (n + 1) ∧
        ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (ev P) x‖ ≤ C := by
  choose D hD0 hD using fun j => cs_bound hf hc j
  set S : ℝ := D 0 + D 1 + D 2 + D 3 + D 4 with hS
  have hSj : ∀ j ≤ 4, D j ≤ S := by
    intro j hj
    have := hD0 0; have := hD0 1; have := hD0 2; have := hD0 3; have := hD0 4
    interval_cases j <;> linarith
  have hS0 : 0 ≤ S := (hD0 0).trans (hSj 0 (by norm_num))
  have hd1 : ∀ x, ‖fderiv ℝ f x‖ ≤ S := fun x => by
    have := hD 1 x
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    exact this.trans (hSj 1 (by norm_num))
  have hd2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ S := fun x => by
    have := hD 2 x
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    exact this.trans (hSj 2 (by norm_num))
  have hd0 : ∀ x, |f x| ≤ S := fun x => by
    have := hD 0 x
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (hSj 0 (by norm_num))
  refine ⟨26 * S, by positivity, fun n => ?_⟩
  have hsn : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  by_cases hn : n < 2
  · refine ⟨0, by simp, fun x _ => ?_⟩
    have hz : ev 0 = fun _ => (0 : ℝ) := by ext x; simp [ev]
    have hs2 : Real.sqrt (n + 1 : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) < 2 := by exact_mod_cast hn
      linarith
    have hle : S ≤ 26 * S / Real.sqrt (n + 1) := by
      rw [le_div_iff₀ hsn]
      nlinarith
    rw [hz]
    refine ⟨?_, ?_, fun j _ => ?_⟩
    · simpa using (hd0 x).trans hle
    · simpa using (hd1 x).trans hle
    · have : iteratedFDeriv ℝ j (fun _ : E3 => (0 : ℝ)) x = 0 := by
        have := iteratedFDeriv_zero_fun (𝕜 := ℝ) (E := E3) (F := ℝ) (n := j)
        exact congrFun this x
      rw [this, norm_zero]
      positivity
  · obtain ⟨M, hM⟩ : ∃ M, M = n / 2 - 1 := ⟨_, rfl⟩
    have hM1 : 2 * (M + 1) ≤ n := by omega
    have hM2 : n + 1 ≤ 2 * (M + 2) := by omega
    obtain ⟨Q, hQd, hQ⟩ := smo_poly M hf.continuous hc hs
    have hI := kk_pos M
    set I := ∫ t : E3, kk M t with hIdef
    have hevP : ∀ x : E3, ‖x‖ < 2 → ev (MvPolynomial.C I⁻¹ * Q) x = I⁻¹ • smo M f x := by
      intro x hx
      rw [hQ x hx]
      simp [ev]
    have hrate : 13 / Real.sqrt (M + 2 : ℝ) ≤ 26 / Real.sqrt (n + 1) := by
      have hsM : 0 < Real.sqrt (M + 2 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ hsM hsn]
      have : Real.sqrt (n + 1 : ℝ) ≤ 2 * Real.sqrt (M + 2) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        have : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (M + 2) : ℕ) : ℝ) := by exact_mod_cast hM2
        push_cast at this
        linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
      linarith
    have herr : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V),
        ‖a - I • b‖ ≤ S * (13 / Real.sqrt (M + 2) * I) →
        ‖I⁻¹ • a - b‖ ≤ 26 * S / Real.sqrt (n + 1) := by
      intro V _ _ a b h
      have e : I⁻¹ • a - b = I⁻¹ • (a - I • b) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hI.ne', one_smul]
      rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hI).le]
      calc I⁻¹ * ‖a - I • b‖ ≤ I⁻¹ * (S * (13 / Real.sqrt (M + 2) * I)) :=
            mul_le_mul_of_nonneg_left h (inv_pos.mpr hI).le
        _ = S * (13 / Real.sqrt (M + 2)) := by field_simp
        _ ≤ S * (26 / Real.sqrt (n + 1)) := mul_le_mul_of_nonneg_left hrate hS0
        _ = _ := by ring
    refine ⟨MvPolynomial.C I⁻¹ * Q, ?_, fun x hx => ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      omega
    · have hnh : ev (MvPolynomial.C I⁻¹ * Q) =ᶠ[𝓝 x] I⁻¹ • smo M f := by
        have : Metric.ball (0 : E3) 2 ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simpa using hx)
        filter_upwards [this] with y hy
        exact hevP y (by simpa using hy)
      have hsm := smo_fderiv M hf hc x
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · rw [hevP x hx]
        exact herr _ _ (smo_err M hf S hd1 x)
      · rw [hnh.fderiv_eq, fderiv_const_smul hsm.differentiableAt, hsm.fderiv]
        exact herr _ _ (smo_err M (hf.fderiv_right (by simp)) S hd2 x)
      · rw [(hnh.iteratedFDeriv ℝ j).eq_of_nhds]
        have hcd : ContDiffAt ℝ j (smo M f) x := by
          have : ContDiff ℝ ∞ (smo M f) :=
            hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
              (kk_int M).locallyIntegrable hf
          exact (this.of_le (by exact_mod_cast le_top)).contDiffAt
        rw [iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hI).le]
        have hb := smo_bound M j hf hc (D j) (hD j) x
        calc I⁻¹ * _ ≤ I⁻¹ * (I * D j) := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hI).le
          _ = D j := by field_simp
          _ ≤ 26 * S := (hSj j hj).trans (by linarith)

private def UU : Set E3 := {0}ᶜ
private lemma UU_open : IsOpen UU := isOpen_compl_singleton
private lemma mem_UU {x : E3} (hx : ‖x‖ = 1) : x ∈ UU := by
  intro h
  rw [Set.mem_singleton_iff] at h
  rw [h, norm_zero] at hx
  exact zero_ne_one hx

private lemma itW {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E3 → V) (j : ℕ)
    {x : E3} (hx : x ∈ UU) : iteratedFDerivWithin ℝ j f UU x = iteratedFDeriv ℝ j f x :=
  iteratedFDerivWithin_of_isOpen j UU_open hx

private lemma fix_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E3 → V}
    (hf : ContDiffOn ℝ ∞ f UU) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, ‖x‖ = 1 → ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  have h1 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E3, ‖x‖ = 1 → ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    intro j
    have hc : ContinuousOn (iteratedFDerivWithin ℝ j f UU) (Metric.sphere (0 : E3) 1) :=
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) UU_open.uniqueDiffOn).mono
        fun x hx => mem_UU (by simpa using hx)
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn hc
    refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
    rw [← itW f j (mem_UU hx)]
    exact (hC x (by simpa using hx)).trans (le_max_left _ _)
  choose C hC0 hC using h1
  refine ⟨∑ j ∈ Finset.range (k + 1), C j, Finset.sum_nonneg fun j _ => hC0 j, fun x hx j hj => ?_⟩
  exact (hC j x hx).trans (Finset.single_le_sum (f := C) (fun j _ => hC0 j)
    (Finset.mem_range.mpr (by omega)))

private def BO {ι : Type} (k : ℕ) (f : ι → E3 → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (f i) UU) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖x‖ = 1 → ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C

private lemma BO.fix {ι : Type} {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f UU) (k : ℕ) :
    BO k (fun _ : ι => f) := by
  obtain ⟨C, h0, hC⟩ := fix_bound hf k
  exact ⟨fun _ => hf, C, h0, fun _ => hC⟩

private lemma BO.congr {ι : Type} {k : ℕ} {f g : ι → E3 → ℝ} (h : BO k f)
    (hfg : ∀ i, ∀ x ∈ UU, g i x = f i x) : BO k g := by
  obtain ⟨h1, C, h0, hC⟩ := h
  refine ⟨fun i => (h1 i).congr (hfg i), C, h0, fun i x hx j hj => ?_⟩
  have : g i =ᶠ[𝓝 x] f i := by
    filter_upwards [UU_open.mem_nhds (mem_UU hx)] with y hy using hfg i y hy
  rw [(this.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hC i x hx j hj

private lemma BO.add {ι : Type} {k : ℕ} {f g : ι → E3 → ℝ} (hf : BO k f) (hg : BO k g) :
    BO k (fun i x => f i x + g i x) := by
  obtain ⟨h1, C, h0, hC⟩ := hf
  obtain ⟨h1', C', h0', hC'⟩ := hg
  refine ⟨fun i => (h1 i).add (h1' i), C + C', by positivity, fun i x hx j hj => ?_⟩
  have a1 : ContDiffAt ℝ j (f i) x :=
    ((h1 i).contDiffAt (UU_open.mem_nhds (mem_UU hx))).of_le (by exact_mod_cast le_top)
  have a2 : ContDiffAt ℝ j (g i) x :=
    ((h1' i).contDiffAt (UU_open.mem_nhds (mem_UU hx))).of_le (by exact_mod_cast le_top)
  have e : iteratedFDeriv ℝ j (fun x => f i x + g i x) x =
      iteratedFDeriv ℝ j (f i) x + iteratedFDeriv ℝ j (g i) x := iteratedFDeriv_add_apply a1 a2
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hC i x hx j hj) (hC' i x hx j hj))

private lemma BO.sum {ι κ : Type} {k : ℕ} (s : Finset κ) {f : κ → ι → E3 → ℝ}
    (hf : ∀ a, BO k (f a)) : BO k (fun i x => ∑ a ∈ s, f a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BO.fix (ι := ι) (contDiffOn_const (c := (0 : ℝ))) k
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma BO.mul {ι : Type} {k : ℕ} {f g : ι → E3 → ℝ} (hf : BO k f) (hg : BO k g) :
    BO k (fun i x => f i x * g i x) := by
  obtain ⟨h1, C, h0, hC⟩ := hf
  obtain ⟨h1', C', h0', hC'⟩ := hg
  refine ⟨fun i => (h1 i).mul (h1' i), 2 ^ k * (C * C'), by positivity, fun i x hx j hj => ?_⟩
  have hU := mem_UU hx
  have h := norm_iteratedFDerivWithin_mul_le (h1 i) (h1' i) UU_open.uniqueDiffOn hU (n := j)
    (by exact_mod_cast le_top)
  simp only [itW _ _ hU] at h
  refine h.trans ?_
  calc _ ≤ ∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ) * (C * C') := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (hC i x hx a (by omega)) (hC' i x hx (j - a) (by omega))
          (norm_nonneg _) h0
    _ = 2 ^ j * (C * C') := by
        rw [← Finset.sum_mul]
        have := Nat.sum_range_choose j
        have h2 : (∑ a ∈ Finset.range (j + 1), (j.choose a : ℝ)) = 2 ^ j := by exact_mod_cast this
        rw [h2]
    _ ≤ 2 ^ k * (C * C') :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)

private noncomputable def rdir (y : E3) : E3 := ‖y‖⁻¹ • y

private lemma rho_cd : ContDiffOn ℝ ∞ rdir UU := by
  intro y hy
  have hn : ContDiffAt ℝ ∞ (fun w : E3 => ‖w‖) y := contDiffAt_id.norm ℝ hy
  exact ((hn.inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id).contDiffWithinAt

private lemma rho_norm {y : E3} (hy : y ∈ UU) : ‖rdir y‖ = 1 := by
  unfold rdir
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)

private lemma rho_one {y : E3} (hy : ‖y‖ = 1) : rdir y = y := by simp [rdir, hy]

private lemma BO.rho {ι : Type} {k : ℕ} {f : ι → E3 → ℝ} (hf : BO k f) :
    BO k (fun i x => f i (rdir x)) := by
  obtain ⟨h1, C, h0, hC⟩ := hf
  obtain ⟨D, hD0, hD⟩ := fix_bound rho_cd k
  have hm : Set.MapsTo rdir UU UU := fun y hy => mem_UU (rho_norm hy)
  refine ⟨fun i => (h1 i).comp rho_cd hm, k.factorial * C * (max 1 D) ^ k, by positivity,
    fun i x hx j hj => ?_⟩
  have hU := mem_UU hx
  have h := norm_iteratedFDerivWithin_comp_le (h1 i) rho_cd (n := j)
    (by exact_mod_cast le_top) UU_open.uniqueDiffOn UU_open.uniqueDiffOn hm hU
    (C := C) (D := max 1 D)
    (fun a ha => by
      rw [rho_one hx, itW _ _ hU]
      exact hC i x hx a (ha.trans hj))
    (fun a ha1 ha => by
      rw [itW _ _ hU]
      refine (hD x hx a (ha.trans hj)).trans ((le_max_right 1 D).trans ?_)
      exact le_self_pow₀ (le_max_left _ _) (by omega))
  rw [itW _ _ hU] at h
  refine h.trans ?_
  have hf1 : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
  have hf2 : (max 1 D) ^ j ≤ (max 1 D) ^ k := pow_le_pow_right₀ (le_max_left _ _) hj
  gcongr

private lemma BO.pd {ι : Type} {k : ℕ} {f : ι → E3 → ℝ} (hf : BO (k + 1) f) (m : Fin 3) :
    BO k (fun i => partialDeriv3 (f i) m) := by
  obtain ⟨h1, C, h0, hC⟩ := hf
  have hcd : ∀ i, ContDiffOn ℝ ∞ (fderiv ℝ (f i)) UU := fun i =>
    (h1 i).fderiv_of_isOpen UU_open (by simp)
  refine ⟨fun i => (hcd i).clm_apply contDiffOn_const, C, h0, fun i x hx j hj => ?_⟩
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (f i)) x := (hcd i).contDiffAt (UU_open.mem_nhds (mem_UU hx))
  have h := norm_iteratedFDeriv_clm_apply_const (c := basisVec3 m) h2 (n := j)
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  have h3 : ‖basisVec3 m‖ = 1 := by simp [basisVec3]
  rw [h3, one_mul] at h
  exact h.trans (hC i x hx (j + 1) (by omega))

private lemma radial_eq (f : S2 → ℝ) (g : E3 → ℝ) (h : ∀ x : S2, f x = g x) :
    ∀ y ∈ UU, radialExtend f y = g (rdir y) := by
  intro y hy
  have hy0 : y ≠ 0 := hy
  unfold radialExtend
  rw [dif_neg hy0, h]
  rfl

private lemma BO.lap {ι : Type} {k : ℕ} {f : ι → S2 → ℝ}
    (hf : BO (k + 2) (fun i => radialExtend (f i))) :
    BO k (fun i => radialExtend (sphereLaplacian (f i))) := by
  have h1 : BO k (fun i y => ∑ m : Fin 3,
      partialDeriv3 (partialDeriv3 (radialExtend (f i)) m) m y) :=
    BO.sum _ fun m => (BO.pd (k := k + 1) hf m).pd m
  exact h1.rho.congr fun i y hy => radial_eq (sphereLaplacian (f i))
    (fun y => ∑ m : Fin 3, partialDeriv3 (partialDeriv3 (radialExtend (f i)) m) m y)
    (fun x => rfl) y hy

private lemma BO.val {ι : Type} {k : ℕ} {f : ι → E3 → ℝ} (hf : BO k f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (x : E3), ‖x‖ = 1 → |f i x| ≤ C := by
  obtain ⟨-, C, h0, hC⟩ := hf
  refine ⟨C, h0, fun i x hx => ?_⟩
  have := hC i x hx 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero] at this

private lemma h4_bound {ι : Type} {f : ι → S2 → ℝ} (g : ι → E3 → ℝ)
    (hg : BO 4 g) (hfg : ∀ i (x : S2), f i x = g i x) :
    ∃ C : ℝ, ∀ i, sphereH4NormSq (f i) ≤ C := by
  have b0 : BO 4 (fun i => radialExtend (f i)) :=
    hg.rho.congr fun i y hy => radial_eq _ _ (hfg i) y hy
  have b1 := BO.lap (k := 2) b0
  have b2 := BO.lap (k := 0) b1
  obtain ⟨C0, c0, h0⟩ := b0.val
  obtain ⟨C1, c1, h1⟩ := b1.val
  obtain ⟨C2, c2, h2⟩ := b2.val
  refine ⟨(C0 ^ 2 + C1 ^ 2 + C2 ^ 2) * ((volume : Measure E3).toSphere).real Set.univ,
    fun i => ?_⟩
  unfold sphereH4NormSq
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => ?_)
  have hx : ‖(x : E3)‖ = 1 := by simp
  have e0 := h0 i x hx
  have e1 := h1 i x hx
  have e2 := h2 i x hx
  rw [radial_val] at e0 e1 e2
  rw [Real.norm_of_nonneg (by positivity)]
  have s : ∀ {a c : ℝ}, |a| ≤ c → a ^ 2 ≤ c ^ 2 := fun h => sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  exact add_le_add (add_le_add (s e0) (s e1)) (s e2)

/-- Weighted bound of a family. -/
private def W {ι : Type} (w : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C * w i

private lemma W.congr {ι : Type} {w f g : ι → ℝ} (h : W w f) (hg : ∀ i, g i = f i) : W w g := by
  obtain rfl : g = f := funext hg
  exact h

private lemma W.zero {ι : Type} {w : ι → ℝ} : W w (fun _ => 0) := ⟨0, le_rfl, fun i => by simp⟩

private lemma W.add {ι : Type} {w f g : ι → ℝ} (hf : W w f) (hg : W w g) :
    W w (fun i => f i + g i) := by
  obtain ⟨C, h0, h⟩ := hf
  obtain ⟨D, k0, k⟩ := hg
  exact ⟨C + D, by positivity, fun i => (abs_add_le _ _).trans (by linarith [h i, k i])⟩

private lemma W.neg {ι : Type} {w f : ι → ℝ} (hf : W w f) : W w (fun i => -f i) := by
  obtain ⟨C, h0, h⟩ := hf
  exact ⟨C, h0, fun i => by rw [abs_neg]; exact h i⟩

private lemma W.sub {ι : Type} {w f g : ι → ℝ} (hf : W w f) (hg : W w g) :
    W w (fun i => f i - g i) := (hf.add hg.neg).congr fun i => sub_eq_add_neg _ _

private lemma W.sum {ι κ : Type} {w : ι → ℝ} (s : Finset κ) {f : κ → ι → ℝ}
    (hf : ∀ a, W w (f a)) : W w (fun i => ∑ a ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma W.mul {ι : Type} {w v f g : ι → ℝ} (hf : W w f) (hg : W v g) :
    W (fun i => w i * v i) (fun i => f i * g i) := by
  obtain ⟨C, h0, h⟩ := hf
  obtain ⟨D, k0, k⟩ := hg
  refine ⟨C * D, by positivity, fun i => ?_⟩
  rw [abs_mul]
  calc |f i| * |g i| ≤ (C * w i) * (D * v i) :=
        mul_le_mul (h i) (k i) (abs_nonneg _) ((abs_nonneg _).trans (h i))
    _ = _ := by ring

private lemma W.wmono {ι : Type} {w v f : ι → ℝ} (hf : W w f) (h : ∀ i, w i ≤ v i) : W v f := by
  obtain ⟨C, h0, hC⟩ := hf
  exact ⟨C, h0, fun i => (hC i).trans (mul_le_mul_of_nonneg_left (h i) h0)⟩

private lemma W.const {ι : Type} (c : ℝ) : W (fun _ : ι => 1) (fun _ => c) :=
  ⟨|c|, abs_nonneg _, fun i => by simp⟩

private lemma W.mul1 {ι : Type} {f g : ι → ℝ} (hf : W (fun _ => 1) f) (hg : W (fun _ => 1) g) :
    W (fun _ => 1) (fun i => f i * g i) := (hf.mul hg).wmono fun _ => by norm_num

private lemma W.mulr {ι : Type} {w f g : ι → ℝ} (hf : W (fun _ => 1) f) (hg : W w g) :
    W w (fun i => f i * g i) := (hf.mul hg).wmono fun _ => by simp

private lemma W.mull {ι : Type} {w f g : ι → ℝ} (hf : W w f) (hg : W (fun _ => 1) g) :
    W w (fun i => f i * g i) := (hf.mul hg).wmono fun _ => by simp

private lemma W.inv {ι : Type} {f : ι → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ i, c ≤ f i) :
    W (fun _ => 1) (fun i => (f i)⁻¹) := by
  refine ⟨c⁻¹, (inv_pos.mpr hc).le, fun i => ?_⟩
  rw [abs_of_pos (inv_pos.mpr (hc.trans_le (h i))), mul_one]
  exact inv_anti₀ hc (h i)

private lemma pd_inv {f : E2 → ℝ} {l : Fin 2} {y : E2} (hf : DifferentiableAt ℝ f y)
    (h0 : f y ≠ 0) :
    DifferentiableAt ℝ (fun z => (f z)⁻¹) y ∧
    partialDeriv2 (fun z => (f z)⁻¹) l y = -((f y)⁻¹ * (f y)⁻¹ * partialDeriv2 f l y) := by
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt y hf.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  unfold partialDeriv2
  have h' : fderiv ℝ (fun z => (f z)⁻¹) y = -(f y ^ 2)⁻¹ • fderiv ℝ f y := h.fderiv
  rw [h']
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [pow_two, mul_inv]
  ring

/-- Families with a uniformly bounded first jet at the origin. -/
private def BJ {ι : Type} (f : ι → E2 → ℝ) : Prop :=
  (∀ i, DifferentiableAt ℝ (f i) 0) ∧ W (fun _ => 1) (fun i => f i 0) ∧
    ∀ l, W (fun _ => 1) (fun i => partialDeriv2 (f i) l 0)

private lemma BJ.congr {ι : Type} {f g : ι → E2 → ℝ} (h : BJ f) (hg : ∀ i y, g i y = f i y) :
    BJ g := by
  obtain rfl : g = f := funext fun i => funext (hg i)
  exact h

private lemma BJ.add {ι : Type} {f g : ι → E2 → ℝ} (hf : BJ f) (hg : BJ g) :
    BJ (fun i y => f i y + g i y) :=
  ⟨fun i => (hf.1 i).add (hg.1 i), hf.2.1.add hg.2.1, fun l =>
    ((hf.2.2 l).add (hg.2.2 l)).congr fun i => partialDeriv2_add (hf.1 i) (hg.1 i)⟩

private lemma BJ.sub {ι : Type} {f g : ι → E2 → ℝ} (hf : BJ f) (hg : BJ g) :
    BJ (fun i y => f i y - g i y) :=
  ⟨fun i => (hf.1 i).sub (hg.1 i), hf.2.1.sub hg.2.1, fun l =>
    ((hf.2.2 l).sub (hg.2.2 l)).congr fun i => partialDeriv2_sub (hf.1 i) (hg.1 i)⟩

private lemma BJ.mul {ι : Type} {f g : ι → E2 → ℝ} (hf : BJ f) (hg : BJ g) :
    BJ (fun i y => f i y * g i y) :=
  ⟨fun i => (hf.1 i).mul (hg.1 i), hf.2.1.mul1 hg.2.1, fun l =>
    (((hf.2.2 l).mul1 hg.2.1).add (hf.2.1.mul1 (hg.2.2 l))).congr fun i =>
      partialDeriv2_mul (hf.1 i) (hg.1 i)⟩

private lemma BJ.const {ι : Type} (c : ℝ) : BJ (fun (_ : ι) (_ : E2) => c) := by
  refine ⟨fun i => differentiableAt_const _, W.const c, fun l => W.zero.congr fun i => ?_⟩
  simp [partialDeriv2]

private lemma BJ.neg {ι : Type} {f : ι → E2 → ℝ} (hf : BJ f) : BJ (fun i y => -f i y) :=
  ((BJ.const 0).sub hf).congr fun i y => by simp

private lemma BJ.sum {ι κ : Type} (s : Finset κ) {f : κ → ι → E2 → ℝ}
    (hf : ∀ a, BJ (f a)) : BJ (fun i y => ∑ a ∈ s, f a i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BJ.const (ι := ι) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma BJ.inv {ι : Type} {f : ι → E2 → ℝ} (hf : BJ f) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ f i 0) : BJ (fun i y => (f i y)⁻¹) := by
  have hn : ∀ i, f i 0 ≠ 0 := fun i => (hc.trans_le (h i)).ne'
  have hi := W.inv hc h
  exact ⟨fun i => (pd_inv (l := 0) (hf.1 i) (hn i)).1, hi, fun l =>
    ((hi.mul1 hi).mul1 (hf.2.2 l)).neg.congr fun i => (pd_inv (hf.1 i) (hn i)).2⟩

private lemma sq_form_det {A B D : ℝ} (h : ∀ a b : ℝ, 0 ≤ a ^ 2 * A + 2 * (a * b) * B + b ^ 2 * D) :
    0 ≤ A ∧ 0 ≤ D ∧ B * B ≤ A * D := by
  have hA : 0 ≤ A := by simpa using h 1 0
  have hD : 0 ≤ D := by simpa using h 0 1
  refine ⟨hA, hD, ?_⟩
  have := discrim_le_zero (a := A) (b := 2 * B) (c := D) fun x => by
    have := h x 1
    nlinarith
  unfold discrim at this
  nlinarith

private lemma det_lower {A B D κ : ℝ} (hκ : 0 < κ)
    (h : ∀ a b : ℝ, κ * (a ^ 2 + b ^ 2) ≤ a ^ 2 * A + 2 * (a * b) * B + b ^ 2 * D) :
    κ ^ 2 ≤ A * D - B * B := by
  obtain ⟨h1, h2, h3⟩ := sq_form_det (A := A - κ) (B := B) (D := D - κ) fun a b => by
    have := h a b
    nlinarith
  nlinarith

private noncomputable def cc (y : E2) : E2 × ℝ :=
  ((4 * (‖y‖ ^ 2 + 4)⁻¹) • y, (‖y‖ ^ 2 + 4)⁻¹ * (4 - ‖y‖ ^ 2))

private lemma cc_cd : ContDiff ℝ ∞ cc := by
  have h1 : ContDiff ℝ ∞ (fun y : E2 => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have h2 : ContDiff ℝ ∞ (fun y : E2 => (‖y‖ ^ 2 + 4)⁻¹) :=
    (h1.add contDiff_const).inv fun y => by positivity
  exact ((contDiff_const.mul h2).smul contDiff_id).prodMk (h2.mul (contDiff_const.sub h1))

private lemma cc_fderiv (v : E2) : fderiv ℝ cc 0 v = (v, 0) := by
  have h0 : HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) (0 : E2 →L[ℝ] ℝ) 0 := by
    have := (hasStrictFDerivAt_norm_sq (0 : E2)).hasFDerivAt
    simpa using this
  have h1 : HasFDerivAt (fun y : E2 => (‖y‖ ^ 2 + 4)⁻¹) (0 : E2 →L[ℝ] ℝ) 0 := by
    have := (hasDerivAt_inv (x := ‖(0 : E2)‖ ^ 2 + 4) (by positivity)).comp_hasFDerivAt (0 : E2)
      (h0.add_const 4)
    exact this.congr_fderiv (smul_zero _)
  have h2 : HasFDerivAt (fun y : E2 => (4 * (‖y‖ ^ 2 + 4)⁻¹) • y)
      (ContinuousLinearMap.id ℝ E2) 0 := by
    have := (h1.const_mul 4).smul (hasFDerivAt_id (0 : E2))
    refine this.congr_fderiv ?_
    ext w
    simp
  have h3 : HasFDerivAt (fun y : E2 => (‖y‖ ^ 2 + 4)⁻¹ * (4 - ‖y‖ ^ 2)) (0 : E2 →L[ℝ] ℝ) 0 := by
    have := h1.mul (h0.const_sub 4)
    refine this.congr_fderiv ?_
    simp
  have h4 : HasFDerivAt cc _ 0 := h2.prodMk h3
  rw [h4.fderiv]
  simp

private lemma psi_form (p : S2) : ∃ N : E2 × ℝ →L[ℝ] E3, ‖N‖ ≤ 2 ∧ (∀ y, psi p y = N (cc y)) ∧
    (∀ v w : E2, inner ℝ (N (v, 0)) (N (w, 0)) = (inner ℝ v w : ℝ)) ∧ N (0, 1) = (p : E3) := by
  haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (ne_zero_of_mem_unit_sphere (-p))).repr
  let L : E2 →L[ℝ] E3 := (Submodule.subtypeL _).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ v, L v = ((U.symm v : _) : E3) := fun v => rfl
  have hLn : ∀ v, ‖L v‖ = ‖v‖ := fun v => by
    rw [hL]
    exact U.symm.norm_map v
  let N : E2 × ℝ →L[ℝ] E3 := L.comp (ContinuousLinearMap.fst ℝ E2 ℝ) +
    (ContinuousLinearMap.snd ℝ E2 ℝ).smulRight (p : E3)
  have hN : ∀ v (t : ℝ), N (v, t) = L v + t • (p : E3) := fun v t => rfl
  refine ⟨N, ?_, fun y => ?_, fun v w => ?_, ?_⟩
  · refine N.opNorm_le_bound (by norm_num) fun x => ?_
    obtain ⟨v, t⟩ := x
    rw [hN]
    refine (norm_add_le _ _).trans ?_
    have hp : ‖(p : E3)‖ = 1 := by simp
    rw [hLn, norm_smul, hp, mul_one]
    have h1 : ‖v‖ ≤ ‖(v, t)‖ := norm_fst_le (v, t)
    have h2 : ‖t‖ ≤ ‖(v, t)‖ := norm_snd_le (v, t)
    linarith
  · have h := stereographic'_symm_apply (n := 2) (E := E3) (-p) y
    have h' : psi p y = ((stereographic' 2 (-p)).symm y : E3) := rfl
    rw [h', h]
    show _ = N (_, _)
    rw [hN, map_smul]
    have hn := hLn y
    rw [hL] at hn ⊢
    simp only
    have hn' : ‖((U.symm y : _) : E3)‖ = ‖y‖ := hn
    change (‖((U.symm y : _) : E3)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • ((U.symm y : _) : E3) +
      (‖((U.symm y : _) : E3)‖ ^ 2 + 4)⁻¹ • (‖((U.symm y : _) : E3)‖ ^ 2 - 4) • (-p : S2).val = _
    rw [hn']
    have hneg : (-p : S2).val = -(p : E3) := rfl
    generalize ((U.symm y : _) : E3) = w
    rw [hneg]
    module
  · rw [hN, hN, zero_smul, add_zero, add_zero, hL, hL, ← Submodule.coe_inner, U.symm.inner_map_map]
  · rw [hN, map_zero, zero_add, one_smul]

private lemma psi_zero (p : S2) : psi p 0 = p := by
  obtain ⟨N, -, h, -, h1⟩ := psi_form p
  rw [h, ← h1]
  congr 1
  simp [cc]

private lemma ext_self (p : S2) : extChartAt (𝓡 2) p p = 0 := by
  have h : (extChartAt (𝓡 2) p).symm 0 = p := Subtype.ext (psi_zero p)
  have h2 := (extChartAt (𝓡 2) p).right_inv (x := 0) (by rw [extChartAt_target_S2]; trivial)
  rwa [h] at h2

private lemma dpsi_inner (p : S2) (v w : E2) :
    inner ℝ (fderiv ℝ (psi p) 0 v) (fderiv ℝ (psi p) 0 w) = (inner ℝ v w : ℝ) := by
  obtain ⟨N, -, h, h2, -⟩ := psi_form p
  have e : psi p = N ∘ cc := funext h
  have h3 : fderiv ℝ (psi p) 0 = N.comp (fderiv ℝ cc 0) := by
    rw [e]
    exact (N.hasFDerivAt.comp (0 : E2) (cc_cd.differentiable (by simp) 0).hasFDerivAt).fderiv
  rw [h3]
  simp only [ContinuousLinearMap.comp_apply, cc_fderiv, h2]

private lemma psi_bound : ∃ D : ℝ, 1 ≤ D ∧ ∀ p : S2, ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (psi p) 0‖ ≤ D := by
  let c : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ j cc 0‖
  refine ⟨1 + 2 * (c 0 + c 1 + c 2), ?_, fun p j hj => ?_⟩
  · have : 0 ≤ c 0 + c 1 + c 2 := by positivity
    linarith
  · obtain ⟨N, hN, h, -, -⟩ := psi_form p
    have e : psi p = N ∘ cc := funext h
    rw [e]
    refine (N.norm_iteratedFDeriv_comp_left (N := ∞) cc_cd.contDiffAt (by exact_mod_cast le_top)).trans ?_
    have h1 : ‖N‖ * ‖iteratedFDeriv ℝ j cc 0‖ ≤ 2 * c j :=
      mul_le_mul_of_nonneg_right hN (norm_nonneg _)
    have a0 : 0 ≤ c 0 := norm_nonneg _
    have a1 : 0 ≤ c 1 := norm_nonneg _
    have a2 : 0 ≤ c 2 := norm_nonneg _
    refine h1.trans ?_
    interval_cases j <;> linarith

/-- First jet of a directional derivative of a composition with the charts. -/
private lemma jet_comp {ι : Type} (P : ι → S2) {G : ι → E3 → ℝ}
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) UU) {C : ℝ}
    (hC : ∀ i (x : E3), ‖x‖ = 1 → ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (G i) x‖ ≤ C) (a : Fin 2) :
    BJ (fun i y => partialDeriv2 (fun z => G i (psi (P i) z)) a y) := by
  obtain ⟨D, hD1, hD⟩ := psi_bound
  have hcd : ∀ i, ContDiff ℝ ∞ (fun z => G i (psi (P i) z)) := fun i => by
    rw [← contDiffOn_univ]
    exact (hG i).comp (contDiff_psi (P i)).contDiffOn fun y _ => psi_ne (P i) y
  have hb : ∀ i, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun z => G i (psi (P i) z)) 0‖ ≤ 2 * |C| * D ^ 2 := by
    intro i j hj
    have hx : ‖psi (P i) 0‖ = 1 := by rw [psi_zero]; simp
    have h := norm_iteratedFDerivWithin_comp_le (hG i) (contDiff_psi (P i)).contDiffOn (n := j)
      (by exact_mod_cast le_top) UU_open.uniqueDiffOn uniqueDiffOn_univ
      (fun y _ => psi_ne (P i) y) (Set.mem_univ 0) (C := |C|) (D := D)
      (fun k hk => by
        rw [itW _ _ (mem_UU hx)]
        exact (hC i _ hx k (hk.trans hj)).trans (le_abs_self _))
      (fun k hk1 hk => by
        rw [iteratedFDerivWithin_univ]
        exact (hD (P i) k (hk.trans hj)).trans (le_self_pow₀ hD1 (by omega)))
    rw [iteratedFDerivWithin_univ] at h
    refine h.trans ?_
    have hf1 : (j.factorial : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.factorial_le hj)
    have hf2 : D ^ j ≤ D ^ 2 := pow_le_pow_right₀ hD1 hj
    gcongr
  have hbas : ∀ l : Fin 2, ‖basisVec2 l‖ = 1 := fun l => by simp [basisVec2]
  refine ⟨fun i => ((contDiff_partialDeriv2_infty (hcd i) a).differentiable (by simp)) 0,
    ⟨2 * |C| * D ^ 2, by positivity, fun i => ?_⟩, fun l => ⟨2 * |C| * D ^ 2, by positivity, fun i => ?_⟩⟩
  · have h1 := hb i 1 (by norm_num)
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
    rw [mul_one, ← Real.norm_eq_abs]
    unfold partialDeriv2
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hbas, mul_one]
    exact h1
  · have h1 := hb i 2 le_rfl
    rw [← norm_iteratedFDeriv_fderiv] at h1
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fun z => G i (psi (P i) z))) 0 :=
      ((hcd i).fderiv_right (by simp)).contDiffAt
    have h3 := norm_iteratedFDeriv_clm_apply_const (c := basisVec2 a) h2 (n := 1)
      (by exact_mod_cast le_top)
    rw [hbas, one_mul, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h3
    rw [mul_one, ← Real.norm_eq_abs]
    unfold partialDeriv2
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hbas, mul_one]
    exact h3.trans h1

section Geo
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma metric_form (p : S2) (y : E2) (a b : ℝ) :
    a ^ 2 * metricInChart p y 0 0 + 2 * (a * b) * metricInChart p y 0 1 +
      b ^ 2 * metricInChart p y 1 1 =
      ‖mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (toE2 a b)‖ ^ 2 := by
  have h : mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (toE2 a b) =
      a • mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 0) +
      b • mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 1) := by
    unfold toE2
    exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
  rw [h, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have hs := metricInChart_symm p y 0 1
  have e : ∀ i j : Fin 2, inner ℝ (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 i))
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 j)) = metricInChart p y i j :=
    fun i j => rfl
  rw [e, e, e, e, ← hs]
  ring

private lemma metric_lower : ∃ κ : ℝ, 0 < κ ∧ ∀ (p : S2) (a b : ℝ),
    κ * (a ^ 2 + b ^ 2) ≤ a ^ 2 * metricInChart p 0 0 0 + 2 * (a * b) * metricInChart p 0 0 1 +
      b ^ 2 * metricInChart p 0 1 1 := by
  obtain ⟨C, hC0, hC⟩ := dval_bound
  refine ⟨((C + 1) ^ 2)⁻¹, by positivity, fun p a b => ?_⟩
  rw [metric_form]
  have h1 := hC _ (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm 0 (toE2 a b))
  rw [dval_dInv] at h1
  have h2 : ‖fderiv ℝ (psi p) 0 (toE2 a b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, dpsi_inner, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, toE2_apply_zero, toE2_apply_one]
    simp
  rw [← h2]
  set X := ‖mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm 0 (toE2 a b)‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have h3 : ‖fderiv ℝ (psi p) 0 (toE2 a b)‖ ≤ (C + 1) * X := h1.trans (by nlinarith)
  rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

private lemma round_det (p : S2) : (roundMetricInChart p 0).det = 1 := by
  have h : ∀ i j, roundMetricInChart p 0 i j = (inner ℝ (basisVec2 i) (basisVec2 j) : ℝ) :=
    fun i j => dpsi_inner p _ _
  rw [Matrix.det_fin_two, h, h, h, h]
  simp [basisVec2, EuclideanSpace.inner_single_left]

/-- The metric of an isometric embedding in the charts. -/
private lemma metric_emb {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hiso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (p : S2) (y : E2) (i j : Fin 2) :
    metricInChart p y i j = ∑ m : Fin 3,
      partialDeriv2 (fun z => radialExtend (fun q => F q m) (psi p z)) i y *
      partialDeriv2 (fun z => radialExtend (fun q => F q m) (psi p z)) j y := by
  have hcm : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ (F ∘ (extChartAt (𝓡 2) p).symm) :=
    hF.comp (contMDiff_extChartAt_symm p)
  have hcd : ContDiff ℝ ∞ (F ∘ (extChartAt (𝓡 2) p).symm) := contMDiff_iff_contDiff.mp hcm
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y :=
    (contMDiff_extChartAt_symm p y).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) F ((extChartAt (𝓡 2) p).symm y) :=
    (hF _).mdifferentiableAt (by simp)
  have hd : ∀ w : E2, mfderiv (𝓡 2) 𝓘(ℝ, E3) F ((extChartAt (𝓡 2) p).symm y)
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y w) =
      fderiv ℝ (F ∘ (extChartAt (𝓡 2) p).symm) y w := by
    intro w
    have hcomp := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) y h2 h1 w
    refine hcomp.symm.trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  have hc : ∀ (m : Fin 3) (i : Fin 2),
      partialDeriv2 (fun z => radialExtend (fun q => F q m) (psi p z)) i y =
        fderiv ℝ (F ∘ (extChartAt (𝓡 2) p).symm) y (basisVec2 i) m := by
    intro m i
    have e : (fun z => radialExtend (fun q => F q m) (psi p z)) =
        (EuclideanSpace.proj m : E3 →L[ℝ] ℝ) ∘ (F ∘ (extChartAt (𝓡 2) p).symm) :=
      funext fun z => radial_val (fun q => F q m) _
    unfold partialDeriv2
    rw [e, ((EuclideanSpace.proj m : E3 →L[ℝ] ℝ).hasFDerivAt.comp y
      (hcd.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  have hg : metricInChart p y i j =
      inner ℝ (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 i))
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 j)) := rfl
  rw [hg, ← hiso]
  refine (congrArg₂ (fun a b : E3 => (inner ℝ a b : ℝ)) (hd _) (hd _)).trans ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hc, hc]
  simp [mul_comm]

/-- Everything about the charts that the residual needs, uniformly in the base point. -/
private lemma chart_data {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hiso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v) :
    (∀ i j, BJ (fun (p : S2) y => metricInChart p y i j)) ∧
    (∀ i j, BJ (fun (p : S2) y => invMetricInChart p y i j)) ∧
    (∀ k b r s, BJ (fun (p : S2) y => coef p k b r s y)) ∧
    (∀ (r : Fin 3) (a : Fin 2),
      BJ (fun (p : S2) y => fderiv ℝ (psi p) y (basisVec2 a) r)) ∧
    ∀ k i j, W (fun _ : S2 => 1) (fun p => christoffelInChart p k i j 0) := by
  have jc : ∀ {G : E3 → ℝ}, ContDiffOn ℝ ∞ G UU → ∀ a : Fin 2,
      BJ (fun (p : S2) y => partialDeriv2 (fun z => G (psi p z)) a y) := by
    intro G hG a
    obtain ⟨C, -, hC⟩ := fix_bound hG 2
    exact jet_comp (fun p => p) (fun _ => hG) (fun _ => hC) a
  have hFm : ∀ m : Fin 3, ContDiffOn ℝ ∞ (radialExtend (fun q => F q m)) UU := by
    intro m y hy
    have hm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => F q m) :=
      (EuclideanSpace.proj m : E3 →L[ℝ] ℝ).contMDiff.comp hF
    exact (contDiffAt_radialExtend (m := ⊤) hm hy).contDiffWithinAt
  have hg : ∀ i j, BJ (fun (p : S2) y => metricInChart p y i j) := fun i j =>
    (BJ.sum Finset.univ fun m => (jc (hFm m) i).mul (jc (hFm m) j)).congr
      fun p y => metric_emb hF hiso p y i j
  obtain ⟨κ, hκ, hlow⟩ := metric_lower
  have hdet : BJ (fun (p : S2) y => (metricInChart p y).det) :=
    (((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))).congr
      fun p y => Matrix.det_fin_two _
  have hdinv := hdet.inv (c := κ ^ 2) (by positivity) fun p => by
    have := det_lower hκ (hlow p)
    rw [Matrix.det_fin_two, ← metricInChart_symm p 0 0 1]
    exact this
  have hinv : ∀ i j, BJ (fun (p : S2) y => invMetricInChart p y i j) := by
    intro i j
    have h := fun (p : S2) (y : E2) => invMetricInChart_apply_explicit p y
    fin_cases i <;> fin_cases j
    · exact ((hg 1 1).mul hdinv).congr fun p y => (h p y).1.trans (div_eq_mul_inv _ _)
    · exact ((hg 0 1).neg.mul hdinv).congr fun p y => (h p y).2.1.trans (div_eq_mul_inv _ _)
    · exact ((hg 1 0).neg.mul hdinv).congr fun p y => (h p y).2.2.1.trans (div_eq_mul_inv _ _)
    · exact ((hg 0 0).mul hdinv).congr fun p y => (h p y).2.2.2.trans (div_eq_mul_inv _ _)
  have hdp : ∀ (r : Fin 3) (a : Fin 2),
      BJ (fun (p : S2) y => fderiv ℝ (psi p) y (basisVec2 a) r) := by
    intro r a
    have hG : ContDiffOn ℝ ∞ (fun x : E3 => x r) UU := by
      have : ContDiff ℝ ∞ (fun x : E3 => x r) := by fun_prop
      exact this.contDiffOn
    refine (jc hG a).congr fun p y => ?_
    unfold partialDeriv2
    have e : (fun z => psi p z r) = (EuclideanSpace.proj r : E3 →L[ℝ] ℝ) ∘ psi p := rfl
    rw [e, ((EuclideanSpace.proj r : E3 →L[ℝ] ℝ).hasFDerivAt.comp y
      ((contDiff_psi p).differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  refine ⟨hg, hinv, fun k b r s => ?_, hdp, fun k i j => ?_⟩
  · exact BJ.sum Finset.univ fun a => (hinv k a).mul ((hdp r a).mul (hdp s b))
  · refine (W.const (1 / 2 : ℝ)).mul1 (W.sum Finset.univ fun l => ((hinv k l).2.1).mul1 ?_)
    exact (((hg j l).2.2 i).add ((hg i l).2.2 j)).sub ((hg i j).2.2 l)
end Geo

/-- The differential of a map to the ambient space, with values in the ambient space. -/
private noncomputable def dmap (F : S2 → E3) (p : S2) : TangentSpace (𝓡 2) p →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E3) F p

private lemma comp_deriv {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F) (p : S2)
    (v : TangentSpace (𝓡 2) p) (m : Fin 3) :
    dmap F p v m =
      ∑ r : Fin 3, partialDeriv3 (radialExtend (fun q => F q m)) r (p : E3) * dval p v r := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  have hm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => F q m) :=
    (EuclideanSpace.proj m : E3 →L[ℝ] ℝ).contMDiff.comp hF
  have hp : (p : E3) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have h1 : DifferentiableAt ℝ (radialExtend (fun q => F q m)) (p : E3) :=
    (contDiffAt_radialExtend (m := ⊤) hm hp).differentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p :=
    ((contMDiff_coe_sphere (n := 2) (E := E3) (m := ∞)) _).mdifferentiableAt (by simp)
  have a1 : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => F q m) p v : ℝ) =
      dmap F p v m := by
    have hc := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, ℝ)) p
      ((EuclideanSpace.proj m : E3 →L[ℝ] ℝ).mdifferentiableAt (x := F p))
      ((hF p).mdifferentiableAt (by simp)) v
    refine Eq.trans hc ?_
    rw [ContinuousLinearMap.mfderiv_eq]
    rfl
  have a2 : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q => F q m) p v : ℝ) =
      fderiv ℝ (radialExtend (fun q => F q m)) (p : E3) (dval p v) := by
    have e : (fun q => F q m) = radialExtend (fun q => F q m) ∘ (Subtype.val : S2 → E3) :=
      funext fun q => (radial_val (fun q => F q m) q).symm
    have hc := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, ℝ)) p
      h1.mdifferentiableAt h2 v
    rw [← e] at hc
    refine Eq.trans hc ?_
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← a1, a2]
  have hs : dval p v = ∑ r : Fin 3, dval p v r • basisVec3 r := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, basisVec3]
  conv_lhs => rw [hs]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private lemma cutoff : ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, ‖x‖ = 1 → χ x = 1) ∧
    (∀ x, 2 ≤ ‖x‖ → χ x = 0) ∧ ∀ᶠ x in 𝓝 (0 : E3), χ x = 0 := by
  let f : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ContDiffBump (0 : E3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x => f x - g x, f.contDiff.sub g.contDiff, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have h1 : f x = 1 := f.one_of_mem_closedBall (by simp [f, hx])
    have h2 : g x = 0 := g.zero_of_le_dist (by simp only [g, dist_zero_right, hx]; norm_num)
    simp only [h1, h2, sub_zero]
  · have h1 : f x = 0 := f.zero_of_le_dist (by simpa only [f, dist_zero_right] using hx)
    have h2 : g x = 0 := g.zero_of_le_dist (by simp only [g, dist_zero_right]; linarith)
    simp only [h1, h2, sub_zero]
  · filter_upwards [Metric.closedBall_mem_nhds (0 : E3) (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
    have hx' : ‖x‖ ≤ 1 / 4 := by simpa using hx
    have h1 : f x = 1 := f.one_of_mem_closedBall (by
      simp only [f, Metric.mem_closedBall, dist_zero_right]; linarith)
    have h2 : g x = 1 := g.one_of_mem_closedBall hx
    simp only [h1, h2, sub_self]

private lemma ext_data [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F N : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F) (hN : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ N)
    (hiso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hNB : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hB : IsSelfAdjointEndom B) :
    ∃ G : Fin 3 → Fin 3 → E3 → ℝ, (∀ r s, ContDiff ℝ ∞ (G r s)) ∧
      (∀ r s x, 2 ≤ ‖x‖ → G r s x = 0) ∧ (∀ r s x, G r s x = G s r x) ∧
      B = shapeOf (fun x => Matrix.of fun r s => G r s (x : E3)) := by
  obtain ⟨χ, hχ, hχ1, hχ2, hχ0⟩ := cutoff
  let NN : Fin 3 → Fin 3 → E3 → ℝ := fun m r => partialDeriv3 (radialExtend (fun q => N q m)) r
  let FF : Fin 3 → Fin 3 → E3 → ℝ := fun m r => partialDeriv3 (radialExtend (fun q => F q m)) r
  have hsm : ∀ {H : S2 → E3}, ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ H → ∀ m r,
      ContDiffOn ℝ ∞ (partialDeriv3 (radialExtend (fun q => H q m)) r) UU := by
    intro H hH m r
    have hm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => H q m) :=
      (EuclideanSpace.proj m : E3 →L[ℝ] ℝ).contMDiff.comp hH
    have h1 : ContDiffOn ℝ ∞ (radialExtend (fun q => H q m)) UU := fun y hy =>
      (contDiffAt_radialExtend (m := ⊤) hm hy).contDiffWithinAt
    exact (h1.fderiv_of_isOpen UU_open (by simp)).clm_apply contDiffOn_const
  let G : Fin 3 → Fin 3 → E3 → ℝ := fun r s x =>
    χ x * ((∑ m, NN m s x * FF m r x + ∑ m, NN m r x * FF m s x) / 2)
  refine ⟨G, fun r s => ?_, fun r s x hx => ?_, fun r s x => ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · have : G r s =ᶠ[𝓝 x] fun _ => 0 := by
        rw [hx]
        filter_upwards [hχ0] with y hy
        simp only [G, hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have h1 : ContDiffOn ℝ ∞ (G r s) UU :=
        hχ.contDiffOn.mul (((ContDiffOn.sum fun m _ => (hsm hN m s).mul (hsm hF m r)).add
          (ContDiffOn.sum fun m _ => (hsm hN m r).mul (hsm hF m s))).div_const 2)
      exact h1.contDiffAt (UU_open.mem_nhds hx)
  · simp only [G, hχ2 x hx, zero_mul]
  · simp only [G]
    rw [add_comm]
  · funext p
    ext1 u
    refine ext_inner_right ℝ fun v => ?_
    have key : ∀ a b : TangentSpace (𝓡 2) p, inner ℝ (B p a) b =
        ∑ m : Fin 3, (∑ r, NN m r p * dval p a r) * (∑ s, FF m s p * dval p b s) := by
      intro a b
      have hi : (inner ℝ (B p a) b : ℝ) = inner ℝ (dmap N p a) (dmap F p b) := by
        have e1 : dmap N p a = dmap F p (B p a) := hNB p a
        rw [e1]
        exact (hiso p (B p a) b).symm
      rw [hi, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← comp_deriv hN p a m, ← comp_deriv hF p b m]
      exact mul_comm _ _
    have k1 := key u v
    have k2 := key v u
    rw [hB p v u, real_inner_comm] at k2
    rw [inner_shapeOf, inner_matCLM]
    have hx : χ (p : E3) = 1 := hχ1 _ (by simp)
    have e : (inner ℝ (B p u) v : ℝ) = (inner ℝ (B p u) v + inner ℝ (B p u) v) / 2 := by ring
    rw [e]
    nth_rw 1 [k1]
    rw [k2]
    simp only [G, Matrix.of_apply, hx, Fin.sum_univ_three]
    ring

private lemma neg_alg {g00 g01 g11 m00 m01 m10 m11 t : ℝ} (hg00 : 0 < g00) (hg11 : 0 ≤ g11)
    (hD : 0 < g00 * g11 - g01 * g01)
    (hsym : g00 * m01 + g01 * m11 = g01 * m00 + g11 * m10)
    (hq : ∀ a b : ℝ, 0 ≤ a ^ 2 * (g00 * m00 + g01 * m10 + t * g00) +
      2 * (a * b) * (g00 * m01 + g01 * m11 + t * g01) +
      b ^ 2 * (g01 * m01 + g11 * m11 + t * g11)) :
    0 ≤ (m00 + m11) + 2 * t ∧ 0 ≤ (m00 * m11 - m01 * m10) + t * (m00 + m11) + t ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := sq_form_det hq
  set s00 := g00 * m00 + g01 * m10 + t * g00 with e00
  set s01 := g00 * m01 + g01 * m11 + t * g01 with e01
  set s11 := g01 * m01 + g11 * m11 + t * g11 with e11
  have e10 : s01 = g01 * m00 + g11 * m10 + t * g01 := by rw [e01, hsym]
  constructor
  · have hT : (g00 * g11 - g01 * g01) * ((m00 + m11) + 2 * t) =
        g11 * s00 + g00 * s11 - 2 * (g01 * s01) := by
      have : 2 * (g01 * s01) = g01 * s01 + g01 * (g01 * m00 + g11 * m10 + t * g01) := by
        rw [← e10]; ring
      rw [this, e00, e01, e11]
      ring
    have hX : 0 ≤ g11 * s00 := mul_nonneg hg11 h1
    have hY : 0 ≤ g00 * s11 := mul_nonneg hg00.le h2
    have hZ : (g01 * s01) ^ 2 ≤ (g11 * s00) * (g00 * s11) := by
      have a1 : g01 * g01 ≤ g00 * g11 := by linarith
      have := mul_le_mul a1 h3 (mul_self_nonneg _) (by positivity)
      nlinarith
    have hZ2 : 2 * (g01 * s01) ≤ g11 * s00 + g00 * s11 := by
      refine le_of_sq_le_sq ?_ (add_nonneg hX hY)
      nlinarith [sq_nonneg (g11 * s00 - g00 * s11)]
    have : 0 ≤ (g00 * g11 - g01 * g01) * ((m00 + m11) + 2 * t) := by rw [hT]; linarith
    exact nonneg_of_mul_nonneg_right this hD
  · have hT : (g00 * g11 - g01 * g01) * ((m00 * m11 - m01 * m10) + t * (m00 + m11) + t ^ 2) =
        s00 * s11 - s01 * s01 := by
      have : s01 * s01 = s01 * (g01 * m00 + g11 * m10 + t * g01) := by rw [← e10]
      rw [this, e00, e01, e11]
      ring
    have : 0 ≤ (g00 * g11 - g01 * g01) *
        ((m00 * m11 - m01 * m10) + t * (m00 + m11) + t ^ 2) := by rw [hT]; linarith
    exact nonneg_of_mul_nonneg_right this hD

private lemma neg_real {T D t : ℝ} (ht : 0 ≤ t) (h1 : 0 ≤ T + 2 * t) (h2 : 0 ≤ D + t * T + t ^ 2) :
    (max (-((T - Real.sqrt (T ^ 2 - 4 * D)) / 2)) 0) ^ 2 +
      (max (-((T + Real.sqrt (T ^ 2 - 4 * D)) / 2)) 0) ^ 2 ≤ 2 * t ^ 2 := by
  set s := Real.sqrt (T ^ 2 - 4 * D) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have key : s ≤ T + 2 * t := by
    rw [hs]
    refine Real.sqrt_le_iff.mpr ⟨h1, ?_⟩
    nlinarith
  have a1 : max (-((T - s) / 2)) 0 ≤ t := max_le (by linarith) ht
  have a2 : max (-((T + s) / 2)) 0 ≤ t := max_le (by linarith) ht
  have b1 := pow_le_pow_left₀ (le_max_right (-((T - s) / 2)) 0) a1 2
  have b2 := pow_le_pow_left₀ (le_max_right (-((T + s) / 2)) 0) a2 2
  linarith

section Res
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]

private noncomputable def wt (i : ℕ × S2) : ℝ := (Real.sqrt (i.1 + 1 : ℝ))⁻¹

private lemma wt_nonneg (i : ℕ × S2) : 0 ≤ wt i := inv_nonneg.mpr (Real.sqrt_nonneg _)
private lemma wt_le (i : ℕ × S2) : wt i ≤ 1 := by
  refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_)
  have : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  linarith
private lemma wt_sq (i : ℕ × S2) : wt i * wt i = (i.1 + 1 : ℝ)⁻¹ := by
  unfold wt
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

private lemma W.pull {w f : S2 → ℝ} (h : W w f) :
    W (fun i : ℕ × S2 => w i.2) (fun i : ℕ × S2 => f i.2) := by
  obtain ⟨C, h0, hC⟩ := h
  exact ⟨C, h0, fun i => hC i.2⟩

/-- Linear part of the covariant derivative at the origin of a chart. -/
private noncomputable def cE (Γ : Fin 2 → Fin 2 → Fin 2 → ℝ) (e : Fin 2 → Fin 2 → ℝ)
    (de : Fin 2 → Fin 2 → Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  de k j i + ∑ l : Fin 2, Γ k i l * e l j - ∑ l : Fin 2, Γ l i j * e k l

/-- The difference of two shape operators in the charts. -/
private noncomputable def EE (D : Fin 3 → Fin 3 → E3 → ℝ) (p : S2) (k b : Fin 2) (y : E2) : ℝ :=
  ∑ r : Fin 3, ∑ s : Fin 3, D r s (psi p y) * coef p k b r s y

private lemma cov_split {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {p : S2} {E : Fin 2 → Fin 2 → E2 → ℝ}
    (h : ∀ k b y, endomInChart B' p y k b = endomInChart B p y k b + E k b y)
    (hB : ∀ k b, DifferentiableAt ℝ (fun y => endomInChart B p y k b) 0)
    (hE : ∀ k b, DifferentiableAt ℝ (E k b) 0) (k i j : Fin 2) :
    covDerivEndomInChart B' p k i j 0 = covDerivEndomInChart B p k i j 0 +
      cE (fun k i j => christoffelInChart p k i j 0) (fun k b => E k b 0)
        (fun k b l => partialDeriv2 (E k b) l 0) k i j := by
  unfold covDerivEndomInChart cE
  have e : (fun z => endomInChart B' p z k j) = fun z => endomInChart B p z k j + E k j z :=
    funext fun z => h k j z
  rw [e, partialDeriv2_add (hB k j) (hE k j)]
  simp only [h, Fin.sum_univ_two]
  ring

private lemma jets {A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)}
    {G : Fin 3 → Fin 3 → E3 → ℝ} (hGs : ∀ r s, ContDiff ℝ ∞ (G r s)) {C : ℝ} (hC0 : 0 ≤ C)
    (hA : ∀ r s n (x : E3), ‖x‖ < 2 → |ev (A n r s) x - G r s x| ≤ C / Real.sqrt (n + 1) ∧
      ‖fderiv ℝ (ev (A n r s)) x - fderiv ℝ (G r s) x‖ ≤ C / Real.sqrt (n + 1)) (r s : Fin 3) :
    (∀ i : ℕ × S2, DifferentiableAt ℝ
      (fun y => ev (A i.1 r s) (psi i.2 y) - G r s (psi i.2 y)) 0) ∧
    W wt (fun i => ev (A i.1 r s) (psi i.2 0) - G r s (psi i.2 0)) ∧
    ∀ l, W wt (fun i => partialDeriv2 (fun y => ev (A i.1 r s) (psi i.2 y) - G r s (psi i.2 y))
      l 0) := by
  have hx : ∀ p : S2, ‖psi p 0‖ < 2 := fun p => by rw [psi_zero]; simp
  have hf : ∀ i : ℕ × S2, HasFDerivAt (fun y => ev (A i.1 r s) (psi i.2 y) - G r s (psi i.2 y))
      ((fderiv ℝ (ev (A i.1 r s)) (psi i.2 0) - fderiv ℝ (G r s) (psi i.2 0)).comp
        (fderiv ℝ (psi i.2) 0)) 0 := by
    intro i
    have h1 := (((ev_contDiff (A i.1 r s)).differentiable (by simp)) (psi i.2 0)).hasFDerivAt
    have h2 := (((hGs r s).differentiable (by simp)) (psi i.2 0)).hasFDerivAt
    exact (h1.sub h2).comp (0 : E2)
      (((contDiff_psi i.2).differentiable (by simp)) 0).hasFDerivAt
  refine ⟨fun i => (hf i).differentiableAt, ⟨C, hC0, fun i =>
    (hA r s i.1 _ (hx i.2)).1.trans_eq (div_eq_mul_inv _ _)⟩, fun l =>
    ⟨C, hC0, fun i => ?_⟩⟩
  have e : partialDeriv2 (fun y => ev (A i.1 r s) (psi i.2 y) - G r s (psi i.2 y)) l 0 =
      (fderiv ℝ (ev (A i.1 r s)) (psi i.2 0) - fderiv ℝ (G r s) (psi i.2 0))
        (fderiv ℝ (psi i.2) 0 (basisVec2 l)) := by
    unfold partialDeriv2
    rw [(hf i).fderiv]
    rfl
  show |partialDeriv2 (fun y => ev (A i.1 r s) (psi i.2 y) - G r s (psi i.2 y)) l 0| ≤ C * wt i
  rw [e, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hn : ‖fderiv ℝ (psi i.2) 0 (basisVec2 l)‖ = 1 := by
    have h := dpsi_inner i.2 (basisVec2 l) (basisVec2 l)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have hb : ‖basisVec2 l‖ = 1 := by simp [basisVec2]
    rw [hb, one_pow] at h
    have hnn : 0 ≤ ‖fderiv ℝ (psi i.2) 0 (basisVec2 l)‖ := norm_nonneg _
    nlinarith
  rw [hn, mul_one]
  exact (hA r s i.1 _ (hx i.2)).2.trans_eq (div_eq_mul_inv _ _)

private lemma EE_jets {D : ℕ → Fin 3 → Fin 3 → E3 → ℝ}
    (hD : ∀ r s, (∀ i : ℕ × S2, DifferentiableAt ℝ (fun y => D i.1 r s (psi i.2 y)) 0) ∧
      W wt (fun i => D i.1 r s (psi i.2 0)) ∧
      ∀ l, W wt (fun i => partialDeriv2 (fun y => D i.1 r s (psi i.2 y)) l 0))
    (hc : ∀ k b r s, BJ (fun (p : S2) y => coef p k b r s y)) (k b : Fin 2) :
    (∀ i : ℕ × S2, DifferentiableAt ℝ (EE (D i.1) i.2 k b) 0) ∧
    W wt (fun i => EE (D i.1) i.2 k b 0) ∧
    ∀ l, W wt (fun i => partialDeriv2 (EE (D i.1) i.2 k b) l 0) := by
  have hdm : ∀ (i : ℕ × S2) r s, DifferentiableAt ℝ
      (fun y => D i.1 r s (psi i.2 y) * coef i.2 k b r s y) 0 :=
    fun i r s => ((hD r s).1 i).mul ((hc k b r s).1 i.2)
  have hds : ∀ (i : ℕ × S2) r, DifferentiableAt ℝ
      (fun y => ∑ s : Fin 3, D i.1 r s (psi i.2 y) * coef i.2 k b r s y) 0 :=
    fun i r => DifferentiableAt.fun_sum fun s _ => hdm i r s
  refine ⟨fun i => DifferentiableAt.fun_sum fun r _ => hds i r, ?_, fun l => ?_⟩
  · exact W.sum Finset.univ fun r => W.sum Finset.univ fun s =>
      (hD r s).2.1.mull (hc k b r s).2.1.pull
  · have h : W wt (fun i : ℕ × S2 => ∑ r : Fin 3, ∑ s : Fin 3,
        (partialDeriv2 (fun y => D i.1 r s (psi i.2 y)) l 0 * coef i.2 k b r s 0 +
          D i.1 r s (psi i.2 0) * partialDeriv2 (coef i.2 k b r s) l 0)) :=
      W.sum Finset.univ fun r => W.sum Finset.univ fun s =>
        (((hD r s).2.2 l).mull (hc k b r s).2.1.pull).add
          ((hD r s).2.1.mull ((hc k b r s).2.2 l).pull)
    refine h.congr fun i => ?_
    unfold EE
    rw [partialDeriv2_sum _ fun r _ => hds i r]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [partialDeriv2_sum _ fun s _ => hdm i r s]
    exact Finset.sum_congr rfl fun s _ => partialDeriv2_mul ((hD r s).1 i) ((hc k b r s).1 i.2)

private lemma metric_mul_entry (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) (a b : Fin 2) :
    metricInChart p 0 a 0 * endomInChart B p 0 0 b + metricInChart p 0 a 1 * endomInChart B p 0 1 b =
      inner ℝ (B ((extChartAt (𝓡 2) p).symm 0)
          (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm 0 (basisVec2 b)))
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm 0 (basisVec2 a)) := by
  rw [← metric_mul_endom, Matrix.mul_apply, Fin.sum_univ_two]

private lemma metric_mul_symm {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB : IsSelfAdjointEndom B) (p : S2) (a b : Fin 2) :
    metricInChart p 0 a 0 * endomInChart B p 0 0 b + metricInChart p 0 a 1 * endomInChart B p 0 1 b =
    metricInChart p 0 b 0 * endomInChart B p 0 0 a +
      metricInChart p 0 b 1 * endomInChart B p 0 1 a := by
  rw [metric_mul_entry, metric_mul_entry, hB, real_inner_comm]

private lemma form_nonneg {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hS : IsSelfAdjointEndom B) (hB : IsPosSemidefEndom B) (p : S2) (a b : ℝ) :
    0 ≤ a ^ 2 * (metricInChart p 0 0 0 * endomInChart B p 0 0 0 +
        metricInChart p 0 0 1 * endomInChart B p 0 1 0) +
      2 * (a * b) * (metricInChart p 0 0 0 * endomInChart B p 0 0 1 +
        metricInChart p 0 0 1 * endomInChart B p 0 1 1) +
      b ^ 2 * (metricInChart p 0 1 0 * endomInChart B p 0 0 1 +
        metricInChart p 0 1 1 * endomInChart B p 0 1 1) := by
  have h10 := metric_mul_symm hS p 1 0
  rw [metric_mul_entry, metric_mul_entry] at h10
  rw [metric_mul_entry, metric_mul_entry, metric_mul_entry]
  set u := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm 0 (basisVec2 0)
  set v := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm 0 (basisVec2 1)
  have h := hB ((extChartAt (𝓡 2) p).symm 0) (a • u + b • v)
  have e : (B ((extChartAt (𝓡 2) p).symm 0)) (a • u + b • v) =
      a • (B ((extChartAt (𝓡 2) p).symm 0)) u + b • (B ((extChartAt (𝓡 2) p).symm 0)) v := by
    rw [map_add, map_smul, map_smul]
  rw [e, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h10] at h
  linarith
end Res

section Res2
variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma neg_part_bound {κ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ (p : S2) (a b : ℝ),
      κ * (a ^ 2 + b ^ 2) ≤ a ^ 2 * metricInChart p 0 0 0 + 2 * (a * b) * metricInChart p 0 0 1 +
        b ^ 2 * metricInChart p 0 1 1)
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hS : IsSelfAdjointEndom B) (hP : IsPosSemidefEndom B) (hS' : IsSelfAdjointEndom B')
    {p : S2} {e : Fin 2 → Fin 2 → ℝ}
    (h : ∀ k b, endomInChart B' p 0 k b = endomInChart B p 0 k b + e k b) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ a b, |metricInChart p 0 a 0 * e 0 b + metricInChart p 0 a 1 * e 1 b| ≤ δ) :
    |negPartNormSq B' p| ≤ 2 * (2 * δ / κ) ^ 2 := by
  have ht : 0 ≤ 2 * δ / κ := by positivity
  set t := 2 * δ / κ with htd
  have htk : t * κ = 2 * δ := by rw [htd]; field_simp
  have hD := det_lower hκ (hlow p)
  have hg := metricInChart_symm p 0 0 1
  have hsym := metric_mul_symm hS' p 0 1
  rw [← hg] at hsym
  have key := neg_alg (g00 := metricInChart p 0 0 0) (g01 := metricInChart p 0 0 1)
    (g11 := metricInChart p 0 1 1) (m00 := endomInChart B' p 0 0 0) (m01 := endomInChart B' p 0 0 1)
    (m10 := endomInChart B' p 0 1 0) (m11 := endomInChart B' p 0 1 1) (t := t)
    (metricInChart_pos_00 p 0) (by have := hlow p 0 1; nlinarith)
    (lt_of_lt_of_le (by positivity) hD) hsym (fun a b => by
      have h1 := form_nonneg hS hP p a b
      rw [← hg] at h1
      have h2 := hlow p a b
      have h3 := mul_le_mul_of_nonneg_left h2 ht
      have e00 := (abs_le.mp (he 0 0)).1
      have e01 := abs_le.mp (he 0 1)
      have e11 := (abs_le.mp (he 1 1)).1
      rw [← hg] at e11
      rw [h, h, h, h]
      set g00 := metricInChart p 0 0 0
      set g01 := metricInChart p 0 0 1
      set g11 := metricInChart p 0 1 1
      have q1 : -δ * a ^ 2 ≤ a ^ 2 * (g00 * e 0 0 + g01 * e 1 0) := by nlinarith [sq_nonneg a]
      have q3 : -δ * b ^ 2 ≤ b ^ 2 * (g01 * e 0 1 + g11 * e 1 1) := by nlinarith [sq_nonneg b]
      have q2 : -δ * (a ^ 2 + b ^ 2) ≤ 2 * (a * b) * (g00 * e 0 1 + g01 * e 1 1) := by
        have : 0 ≤ (δ + (g00 * e 0 1 + g01 * e 1 1)) * (a + b) ^ 2 +
            (δ - (g00 * e 0 1 + g01 * e 1 1)) * (a - b) ^ 2 :=
          add_nonneg (mul_nonneg (by linarith [e01.1]) (sq_nonneg _))
            (mul_nonneg (by linarith [e01.2]) (sq_nonneg _))
        nlinarith
      have h4 : t * (κ * (a ^ 2 + b ^ 2)) = 2 * δ * (a ^ 2 + b ^ 2) := by rw [← mul_assoc, htk]
      rw [h4] at h3
      nlinarith)
  have hn : 0 ≤ negPartNormSq B' p := by
    unfold negPartNormSq
    positivity
  rw [abs_of_nonneg hn]
  unfold negPartNormSq
  rw [ext_self]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
  exact neg_real ht key.1 key.2

private theorem residual_bound
    {F : S2 → E3} (hF : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ F)
    (hiso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hBi : IsIntrinsicShapeOperator B)
    {A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)} (hAs : ∀ n, (A n).IsSymm)
    {G : Fin 3 → Fin 3 → E3 → ℝ} (hGs : ∀ r s, ContDiff ℝ ∞ (G r s))
    (hBG : B = shapeOf (fun x => Matrix.of fun r s => G r s (x : E3))) {C : ℝ} (hC0 : 0 ≤ C)
    (hA : ∀ r s n (x : E3), ‖x‖ < 2 → |ev (A n r s) x - G r s x| ≤ C / Real.sqrt (n + 1) ∧
      ‖fderiv ℝ (ev (A n r s)) x - fderiv ℝ (G r s) x‖ ≤ C / Real.sqrt (n + 1)) :
    ∃ K : ℝ, ∀ n : ℕ, residualObj (A n) ≤ K * (n + 1 : ℝ)⁻¹ := by
  obtain ⟨hC2, hSA, hPS, hGauss, hCod⟩ := hBi
  obtain ⟨hg, hinv, hcoef, -, hΓ⟩ := chart_data hF hiso
  obtain ⟨κ, hκ, hlow⟩ := metric_lower
  let D : ℕ → Fin 3 → Fin 3 → E3 → ℝ := fun n r s x => ev (A n r s) x - G r s x
  have hE := EE_jets (D := D) (jets hGs hC0 hA) hcoef
  have hsplit : ∀ (n : ℕ) (p : S2) k b y, endomInChart (polyShapeOp (A n)) p y k b =
      endomInChart B p y k b + EE (D n) p k b y := by
    intro n p k b y
    rw [polyShapeOp_eq_shapeOf, hBG, endom_shapeOf, endom_shapeOf]
    unfold EE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    show ev (A n r s) (psi p y) * _ = G r s (psi p y) * _ +
      (ev (A n r s) (psi p y) - G r s (psi p y)) * _
    ring
  have hBd : ∀ p k b, DifferentiableAt ℝ (fun y => endomInChart B p y k b) 0 := by
    intro p k b
    have h := hC2 p k b
    rw [extChartAt_target_S2, contDiffOn_univ] at h
    exact h.differentiable (by norm_num) 0
  -- values of `B`
  have hBv : ∀ k b, W (fun _ : ℕ × S2 => 1) (fun i => endomInChart B i.2 0 k b) := by
    intro k b
    have hGv : ∀ r s, W (fun _ : S2 => 1) (fun p => G r s (psi p 0)) := by
      intro r s
      obtain ⟨M, -, hM⟩ := fix_bound (hGs r s).contDiffOn 0
      refine ⟨|M|, abs_nonneg _, fun p => ?_⟩
      have := hM (psi p 0) (by rw [psi_zero]; simp) 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at this
      rw [mul_one]
      exact this.trans (le_abs_self _)
    have h : W (fun _ : S2 => 1) (fun p => ∑ r : Fin 3, ∑ s : Fin 3,
        G r s (psi p 0) * coef p k b r s 0) :=
      W.sum Finset.univ fun r => W.sum Finset.univ fun s => (hGv r s).mul1 (hcoef k b r s).2.1
    refine h.pull.congr fun i => ?_
    rw [hBG, endom_shapeOf]
    rfl
  have hw1 : ∀ {f : ℕ × S2 → ℝ}, W wt f → W (fun _ => 1) f := fun h => h.wmono wt_le
  have hgv : ∀ a b, W (fun _ : ℕ × S2 => 1) (fun i => metricInChart i.2 0 a b) :=
    fun a b => (hg a b).2.1.pull
  have hiv : ∀ a b, W (fun _ : ℕ × S2 => 1) (fun i => invMetricInChart i.2 0 a b) :=
    fun a b => (hinv a b).2.1.pull
  -- determinant
  have hdet : W wt (fun i : ℕ × S2 =>
      (endomInChart (polyShapeOp (A i.1)) i.2 (extChartAt (𝓡 2) i.2 i.2)).det -
        gaussCurvature i.2) := by
    have h := (((hBv 0 0).mulr (hE 1 1).2.1).add (((hE 0 0).2.1.mull (hBv 1 1)).add
      ((hw1 (hE 0 0).2.1).mulr (hE 1 1).2.1))).sub
      (((hBv 0 1).mulr (hE 1 0).2.1).add (((hE 0 1).2.1.mull (hBv 1 0)).add
      ((hw1 (hE 0 1).2.1).mulr (hE 1 0).2.1)))
    refine h.congr fun i => ?_
    rw [← hGauss, ext_self, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [hsplit]
    ring
  -- Codazzi
  have hcod : ∀ k i j, W wt (fun q : ℕ × S2 =>
      codazziInChart (polyShapeOp (A q.1)) q.2 k i j 0) := by
    have hc : ∀ k i j, W wt (fun q : ℕ × S2 =>
        cE (fun k i j => christoffelInChart q.2 k i j 0) (fun k b => EE (D q.1) q.2 k b 0)
          (fun k b l => partialDeriv2 (EE (D q.1) q.2 k b) l 0) k i j) := by
      intro k i j
      exact (((hE k j).2.2 i).add (W.sum Finset.univ fun l => (hΓ k i l).pull.mulr (hE l j).2.1)).sub
        (W.sum Finset.univ fun l => (hΓ l i j).pull.mulr (hE k l).2.1)
    intro k i j
    refine ((hc k i j).sub (hc k j i)).congr fun q => ?_
    have h0 := hCod q.2 k i j
    rw [ext_self] at h0
    unfold codazziInChart at h0 ⊢
    rw [cov_split (hsplit q.1 q.2) (hBd q.2) (fun k b => (hE k b).1 q),
      cov_split (hsplit q.1 q.2) (hBd q.2) (fun k b => (hE k b).1 q)]
    linarith
  have hcodsq : W (fun q => wt q * wt q) (fun q : ℕ × S2 =>
      codazziNormSq (polyShapeOp (A q.1)) q.2) := by
    have h : W (fun q => wt q * wt q) (fun q : ℕ × S2 =>
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
          metricInChart q.2 0 a b * invMetricInChart q.2 0 i i' * invMetricInChart q.2 0 j j' *
            codazziInChart (polyShapeOp (A q.1)) q.2 a i j 0 *
            codazziInChart (polyShapeOp (A q.1)) q.2 b i' j' 0) :=
      W.sum _ fun a => W.sum _ fun b => W.sum _ fun i => W.sum _ fun i' => W.sum _ fun j =>
        W.sum _ fun j' =>
          ((((hgv a b).mul1 (hiv i i')).mul1 (hiv j j')).mulr (hcod a i j)).mul (hcod b i' j')
    refine h.congr fun q => ?_
    unfold codazziNormSq
    rw [ext_self]
  -- negative part
  have hneg : W (fun q => wt q * wt q) (fun q : ℕ × S2 =>
      negPartNormSq (polyShapeOp (A q.1)) q.2) := by
    have hb : ∀ a b, W wt (fun q : ℕ × S2 => metricInChart q.2 0 a 0 * EE (D q.1) q.2 0 b 0 +
        metricInChart q.2 0 a 1 * EE (D q.1) q.2 1 b 0) := fun a b =>
      ((hgv a 0).mulr (hE 0 b).2.1).add ((hgv a 1).mulr (hE 1 b).2.1)
    choose c hc0 hc using hb
    set S := ∑ a, ∑ b, c a b with hS
    have hcS : ∀ a b, c a b ≤ S := fun a b =>
      (Finset.single_le_sum (f := fun b => c a b) (fun b _ => hc0 a b) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, c a b)
          (fun a _ => Finset.sum_nonneg fun b _ => hc0 a b) (Finset.mem_univ a))
    have hS0 : 0 ≤ S := (hc0 0 0).trans (hcS 0 0)
    refine ⟨2 * (2 * S / κ) ^ 2, by positivity, fun q => ?_⟩
    have h := neg_part_bound hκ hlow hSA hPS (isSelfAdjoint_polyShapeOp (hAs q.1))
      (e := fun k b => EE (D q.1) q.2 k b 0) (fun k b => hsplit q.1 q.2 k b 0)
      (δ := S * wt q) (mul_nonneg hS0 (wt_nonneg q))
      (fun a b => (hc a b q).trans (mul_le_mul_of_nonneg_right (hcS a b) (wt_nonneg q)))
    refine h.trans (le_of_eq ?_)
    ring
  -- area density
  have harea : W (fun _ : ℕ × S2 => 1) (fun q => areaDensity q.2) := by
    obtain ⟨M, hM0, hM⟩ := ((hgv 0 0).mul1 (hgv 1 1)).sub ((hgv 0 1).mul1 (hgv 1 0))
    refine ⟨Real.sqrt M, Real.sqrt_nonneg _, fun q => ?_⟩
    unfold areaDensity
    simp only [ext_self, round_det, div_one, mul_one]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Matrix.det_fin_two]
    refine Real.sqrt_le_sqrt ?_
    have := (le_abs_self _).trans (hM q)
    rwa [mul_one] at this
  obtain ⟨M, hM0, hM⟩ := (((hdet.mul hdet).add hcodsq).add hneg).mull harea
  refine ⟨M * ((volume : Measure E3).toSphere).real Set.univ, fun n => ?_⟩
  unfold residualObj
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M * (n + 1 : ℝ)⁻¹)
    (Eventually.of_forall fun p => ?_)).trans (le_of_eq (by ring))
  have h := hM (n, p)
  change _ ≤ M * (wt (n, p) * wt (n, p)) at h
  rw [wt_sq] at h
  rw [Real.norm_eq_abs, pow_two]
  exact h
end Res2

private lemma tang_h4 {A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hA : ∀ r s n (x : E3), ‖x‖ < 2 → ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (ev (A n r s)) x‖ ≤ C) :
    ∃ K : ℝ, ∀ n, tensorH4NormSq (A n) ≤ K := by
  have hev : ∀ r s, BO 4 (fun n => ev (A n r s)) := fun r s =>
    ⟨fun n => (ev_contDiff _).contDiffOn, C, hC0, fun n x hx j hj =>
      hA r s n x (by rw [hx]; norm_num) j hj⟩
  let pr3 : Fin 3 → Fin 3 → E3 → ℝ := fun i j y => (if i = j then (1 : ℝ) else 0) - y i * y j
  have hpr : ∀ i j, BO 4 (fun _ : ℕ => pr3 i j) := fun i j => by
    have : ContDiff ℝ ∞ (pr3 i j) := by
      simp only [pr3]
      fun_prop
    exact BO.fix this.contDiffOn 4
  have hrs : ∀ r s, ∃ K : ℝ, ∀ n, sphereH4NormSq (fun x => tangAmbientMatrix (A n) x r s) ≤ K := by
    intro r s
    refine h4_bound (fun n y => ∑ j : Fin 3, (∑ i : Fin 3, pr3 r i y * ev (A n i j) y) * pr3 j s y)
      (BO.sum _ fun j => (BO.sum _ fun i => (hpr r i).mul (hev i j)).mul (hpr j s)) fun n x => ?_
    simp only [tangAmbientMatrix, Matrix.mul_apply]
    rfl
  choose K hK using hrs
  exact ⟨∑ r, ∑ s, K r s, fun n => Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hK r s n⟩

private theorem h1_main : OMA.R_mo_283568_R1_H4_R1.H1 := by
  intro _ _ K F B hF hBe hBi
  obtain ⟨-, -, -, hFs, -, -, hiso⟩ := hF
  obtain ⟨N, ⟨hNs, -⟩, hNB⟩ := hBe
  obtain ⟨G, hGs, hG2, hGsym, hBG⟩ := ext_data hFs hNs hiso hNB hBi.2.1
  have hGc : ∀ r s, HasCompactSupport (G r s) := fun r s =>
    HasCompactSupport.intro (isCompact_closedBall (0 : E3) 2) fun x hx => hG2 r s x (by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le)
  have hap := fun r s => approx (hGs r s) (hGc r s) (hG2 r s)
  choose c hc0 Q hQd hQ using hap
  set C := ∑ r, ∑ s, c r s with hC
  have hcC : ∀ r s, c r s ≤ C := fun r s =>
    (Finset.single_le_sum (f := fun s => c r s) (fun s _ => hc0 r s) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (f := fun r => ∑ s, c r s)
        (fun r _ => Finset.sum_nonneg fun s _ => hc0 r s) (Finset.mem_univ r))
  have hC0 : 0 ≤ C := (hc0 0 0).trans (hcC 0 0)
  let A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) := fun n =>
    Matrix.of fun r s => Q (min r s) (max r s) n
  have hAs : ∀ n, (A n).IsSymm := fun n => by
    refine Matrix.IsSymm.ext fun r s => ?_
    simp only [A, Matrix.of_apply, min_comm, max_comm]
  have hGm : ∀ r s, G r s = G (min r s) (max r s) := by
    intro r s
    rcases le_total r s with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact funext fun x => hGsym r s x
  have hdiv : ∀ r s (n : ℕ), c r s / Real.sqrt (n + 1) ≤ C / Real.sqrt (n + 1) := fun r s n =>
    div_le_div_of_nonneg_right (hcC r s) (Real.sqrt_nonneg _)
  have hA1 : ∀ r s n (x : E3), ‖x‖ < 2 → |ev (A n r s) x - G r s x| ≤ C / Real.sqrt (n + 1) ∧
      ‖fderiv ℝ (ev (A n r s)) x - fderiv ℝ (G r s) x‖ ≤ C / Real.sqrt (n + 1) := by
    intro r s n x hx
    rw [hGm r s]
    have h := hQ (min r s) (max r s) n x hx
    exact ⟨h.1.trans (hdiv _ _ _), h.2.1.trans (hdiv _ _ _)⟩
  obtain ⟨K1, hK1⟩ := residual_bound hFs hiso hBi hAs hGs hBG hC0 hA1
  obtain ⟨K2, hK2⟩ := tang_h4 (A := A) hC0 fun r s n x hx j hj =>
    ((hQ (min r s) (max r s) n x hx).2.2 j hj).trans (hcC _ _)
  refine ⟨K1 + K2, fun n => ⟨A n, ⟨hAs n, fun r s => hQd _ _ n⟩, ?_⟩⟩
  unfold regularizedObj
  have hp : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left (hK2 n) hp
  linarith [hK1 n]

end OMA.P_mo_283568_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1.H1 := OMA.P_mo_283568_R1_H4_R1_H1.h1_main
