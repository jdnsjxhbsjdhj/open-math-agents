import OMAReductions.R_mo_283568_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H4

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

private lemma one_row (X : Fin 2 → ℝ) (r : Fin 2) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) r 0 * X 0 + (1 : Matrix (Fin 2) (Fin 2) ℝ) r 1 * X 1 = X r := by
  match r with
  | 0 => simp
  | 1 => simp

private lemma inv_contract (G H : Matrix (Fin 2) (Fin 2) ℝ) (h : G * H = 1) (X : Fin 2 → ℝ)
    (r : Fin 2) :
    ∑ m : Fin 2, G r m * ((1 / 2 : ℝ) * ∑ l : Fin 2, H m l * X l) = (1 / 2 : ℝ) * X r := by
  have h0 := congrFun (congrFun h r) 0
  have h1 := congrFun (congrFun h r) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have e : ∑ m : Fin 2, G r m * ((1 / 2 : ℝ) * ∑ l : Fin 2, H m l * X l) =
      (1 / 2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) r 0 * X 0 +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) r 1 * X 1) := by
    rw [← h0, ← h1]
    simp only [Fin.sum_univ_two]
    ring
  rw [e, one_row X r]

private lemma inv_contract2 (H G : Matrix (Fin 2) (Fin 2) ℝ) (h : H * G = 1) (v : Fin 2 → ℝ)
    (k : Fin 2) :
    (1 / 2 : ℝ) * ∑ l : Fin 2, H k l * (2 * ∑ m : Fin 2, G l m * v m) = v k := by
  have h0 := congrFun (congrFun h k) 0
  have h1 := congrFun (congrFun h k) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have e : (1 / 2 : ℝ) * ∑ l : Fin 2, H k l * (2 * ∑ m : Fin 2, G l m * v m) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) k 0 * v 0 + (1 : Matrix (Fin 2) (Fin 2) ℝ) k 1 * v 1 := by
    rw [← h0, ← h1]
    simp only [Fin.sum_univ_two]
    ring
  rw [e, one_row v k]

private lemma metric_compat
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (i a b : Fin 2) (y : E2) :
    partialDeriv2 (fun z => metricInChart p z a b) i y =
      ∑ m : Fin 2, metricInChart p y a m * christoffelInChart p m i b y +
      ∑ m : Fin 2, metricInChart p y b m * christoffelInChart p m i a y := by
  have hmul := (invMetricInChart_mul p y).2
  have hterm : ∀ r s : Fin 2,
      ∑ m : Fin 2, metricInChart p y r m * christoffelInChart p m i s y =
        (1 / 2 : ℝ) *
          (partialDeriv2 (fun z => metricInChart p z s r) i y +
           partialDeriv2 (fun z => metricInChart p z i r) s y -
           partialDeriv2 (fun z => metricInChart p z i s) r y) := by
    intro r s
    unfold christoffelInChart
    exact inv_contract _ _ hmul (fun l => partialDeriv2 (fun z => metricInChart p z s l) i y +
      partialDeriv2 (fun z => metricInChart p z i l) s y -
      partialDeriv2 (fun z => metricInChart p z i s) l y) r
  rw [hterm a b, hterm b a]
  have hs1 : (fun z => metricInChart p z b a) = fun z => metricInChart p z a b := by
    funext z; exact metricInChart_symm p z b a
  have hs2 : (fun z => metricInChart p z i a) = fun z => metricInChart p z a i := by
    funext z; exact metricInChart_symm p z i a
  have hs3 : (fun z => metricInChart p z i b) = fun z => metricInChart p z b i := by
    funext z; exact metricInChart_symm p z i b
  rw [hs1]
  ring


-- Derivatives of 2x2 matrix functions, for the change of chart
private noncomputable def partialMat2 (A : E2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (y : E2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c => partialDeriv2 (fun z => A z r c) i y

private lemma partialMat2_congr_nhds {A B : E2 → Matrix (Fin 2) (Fin 2) ℝ} {i : Fin 2} {y : E2}
    (h : A =ᶠ[𝓝 y] B) : partialMat2 A i y = partialMat2 B i y := by
  ext r c
  exact partialDeriv2_congr_nhds (h.mono fun z hz =>
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M r c) hz)

private lemma partialMat2_mul {A B : E2 → Matrix (Fin 2) (Fin 2) ℝ} {i : Fin 2} {y : E2}
    (hA : ∀ r c, DifferentiableAt ℝ (fun z => A z r c) y)
    (hB : ∀ r c, DifferentiableAt ℝ (fun z => B z r c) y) :
    partialMat2 (fun z => A z * B z) i y =
      partialMat2 A i y * B y + A y * partialMat2 B i y := by
  ext r c
  have h1 : partialDeriv2 (fun z => (A z * B z) r c) i y =
      ∑ m : Fin 2, (partialDeriv2 (fun z => A z r m) i y * B y m c +
        A y r m * partialDeriv2 (fun z => B z m c) i y) := by
    have hfun : (fun z => (A z * B z) r c) = fun z => ∑ m : Fin 2, A z r m * B z m c := by
      funext z; exact Matrix.mul_apply
    rw [hfun]
    refine (partialDeriv2_sum (f := fun m z => A z r m * B z m c) Finset.univ
      (fun m _ => (hA r m).fun_mul (hB m c))).trans ?_
    exact Finset.sum_congr rfl fun m _ => partialDeriv2_mul (hA r m) (hB m c)
  refine h1.trans ?_
  change _ = (partialMat2 A i y * B y) r c + (A y * partialMat2 B i y) r c
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  rfl

private lemma partialMat2_transpose {A : E2 → Matrix (Fin 2) (Fin 2) ℝ} {i : Fin 2} {y : E2} :
    partialMat2 (fun z => (A z).transpose) i y = (partialMat2 A i y).transpose := by
  ext r c; rfl

private lemma partialMat2_comp {φ : E2 → E2} {A : E2 → Matrix (Fin 2) (Fin 2) ℝ}
    {i : Fin 2} {y : E2}
    (hA : ∀ r c, DifferentiableAt ℝ (fun w => A w r c) (φ y))
    (hφ : DifferentiableAt ℝ φ y) :
    partialMat2 (fun z => A (φ z)) i y =
      ∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 i) a) • partialMat2 A a (φ y) := by
  ext r c
  simp only [partialMat2, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact partialDeriv2_comp (hA r c) hφ

private lemma partialMat2_inv_eq {J K : E2 → Matrix (Fin 2) (Fin 2) ℝ} {i : Fin 2} {y : E2}
    (hKJ : (fun z => K z * J z) =ᶠ[𝓝 y] fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hJ : ∀ r c, DifferentiableAt ℝ (fun z => J z r c) y)
    (hK : ∀ r c, DifferentiableAt ℝ (fun z => K z r c) y) :
    partialMat2 K i y = -(K y * partialMat2 J i y * K y) := by
  have h0 : partialMat2 (fun z => K z * J z) i y = 0 := by
    rw [partialMat2_congr_nhds hKJ]
    ext r c
    simp [partialMat2, partialDeriv2]
  rw [partialMat2_mul hK hJ] at h0
  have h1 : partialMat2 K i y * J y = -(K y * partialMat2 J i y) := eq_neg_of_add_eq_zero_left h0
  have hKJ_y : K y * J y = 1 := hKJ.self_of_nhds
  have hJK_y : J y * K y = 1 := by
    first
      | exact mul_eq_one_comm.mp hKJ_y
      | exact Matrix.mul_eq_one_comm.mp hKJ_y
  calc partialMat2 K i y = partialMat2 K i y * (J y * K y) := by rw [hJK_y, Matrix.mul_one]
    _ = (partialMat2 K i y * J y) * K y := by rw [Matrix.mul_assoc]
    _ = -(K y * partialMat2 J i y) * K y := by rw [h1]
    _ = -(K y * partialMat2 J i y * K y) := by rw [Matrix.neg_mul]

-- Koszul uniqueness: any torsion-free metric-compatible connection equals christoffelInChart
private lemma koszul_unique
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) (Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : ∀ k i j : Fin 2, Γ i k j = Γ j k i)
    (hcompat : ∀ i : Fin 2,
      partialMat2 (metricInChart p) i y =
        (Γ i).transpose * metricInChart p y + metricInChart p y * Γ i) :
    ∀ k i j : Fin 2, Γ i k j = christoffelInChart p k i j y := by
  have hg_sym : ∀ r s, metricInChart p y r s = metricInChart p y s r := metricInChart_symm p y
  have hmc : ∀ i a b : Fin 2,
      partialDeriv2 (fun z => metricInChart p z a b) i y =
        ∑ m : Fin 2, (metricInChart p y a m * Γ i m b + metricInChart p y b m * Γ i m a) := by
    intro i a b
    have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b) (hcompat i)
    simp only [partialMat2, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply] at h
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by rw [hg_sym m b]; ring
  intro k i j
  unfold christoffelInChart
  have hcomb : ∀ l : Fin 2,
      partialDeriv2 (fun z => metricInChart p z j l) i y +
      partialDeriv2 (fun z => metricInChart p z i l) j y -
      partialDeriv2 (fun z => metricInChart p z i j) l y =
      2 * ∑ m : Fin 2, metricInChart p y l m * Γ i m j := by
    intro l
    rw [hmc i j l, hmc j i l, hmc l i j]
    simp only [Fin.sum_univ_two]
    rw [hsym 0 j i, hsym 1 j i, hsym 0 l i, hsym 1 l i, hsym 0 l j, hsym 1 l j]
    ring
  have hinv := (invMetricInChart_mul p y).1
  exact ((congrArg (fun q => (1 / 2 : ℝ) * q) (Finset.sum_congr rfl fun l _ =>
    congrArg (fun q => invMetricInChart p y k l * q) (hcomb l))).trans
      (inv_contract2 _ _ hinv (fun m => Γ i m j) k)).symm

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

private lemma lin_expand (D : E2 →L[ℝ] E2) (v : E2) :
    D v = v 0 • D (basisVec2 0) + v 1 • D (basisVec2 1) := by
  conv_lhs => rw [← toE2_eta v]
  unfold toE2
  rw [map_add, map_smul, map_smul]

private noncomputable def matO (L : E2 →L[ℝ] E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => L (basisVec2 j) i

private lemma matO_comp (L M : E2 →L[ℝ] E2) : matO (L.comp M) = matO L * matO M := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h : L (M (basisVec2 j)) i =
      (M (basisVec2 j) 0 • L (basisVec2 0) + M (basisVec2 j) 1 • L (basisVec2 1)) i :=
    congrArg (fun v : E2 => v i) (lin_expand L (M (basisVec2 j)))
  refine h.trans ?_
  change M (basisVec2 j) 0 * L (basisVec2 0) i + M (basisVec2 j) 1 * L (basisVec2 1) i =
    L (basisVec2 0) i * M (basisVec2 j) 0 + L (basisVec2 1) i * M (basisVec2 j) 1
  ring

private lemma matO_id : matO (ContinuousLinearMap.id ℝ E2) = 1 := by
  ext i j
  change (basisVec2 j) i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [basisVec2]

private lemma matO_inv {L M : E2 →L[ℝ] E2} (h : L.comp M = ContinuousLinearMap.id ℝ E2) :
    matO L * matO M = 1 := by
  rw [← matO_comp, h, matO_id]

private lemma gram_change {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d0 d : Fin 2 → H) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i, d0 i = J 0 i • d 0 + J 1 i • d 1) :
    (Matrix.of fun i j => (inner ℝ (d0 i) (d0 j) : ℝ)) =
      J.transpose * (Matrix.of fun i j => (inner ℝ (d i) (d j) : ℝ)) * J := by
  ext i j
  rw [Matrix.of_apply, h i, h j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma metric_change_aux [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {q q' : S2} (hq : q = q') (e0 e : Fin 2 → E2) (J : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i, e0 i = J 0 i • e 0 + J 1 i • e 1) :
    (Matrix.of fun i j => (@inner ℝ (TangentSpace (𝓡 2) q) _ (e0 i) (e0 j) : ℝ)) =
      J.transpose * (Matrix.of fun i j => (@inner ℝ (TangentSpace (𝓡 2) q') _ (e i) (e j) : ℝ)) * J := by
  subst hq
  exact gram_change (H := TangentSpace (𝓡 2) q) e0 e J h

private lemma endom_change_aux
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {q q' : S2} (hq : q = q') (A0 A D0 D F G : E2 →L[ℝ] E2)
    (hA : A0 = G.comp A) (hD : D0 = D.comp F) (b b' : E2 →L[ℝ] E2)
    (hb : b = B q) (hb' : b' = B q') :
    matO (A0.comp (b.comp D0)) = matO G * matO (A.comp (b'.comp D)) * matO F := by
  subst hq
  rw [← matO_comp, ← matO_comp, hA, hD, hb, hb']
  rfl

private lemma compat_algebra (K J dJ G : Matrix (Fin 2) (Fin 2) ℝ)
    (dG Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (hJK : J * K = 1)
    (hdG : ∀ a, dG a = (Γ a).transpose * G + G * Γ a) :
    (dJ.transpose * G + J.transpose * ∑ a, c a • dG a) * J + J.transpose * G * dJ =
      (K * dJ + ∑ a, c a • (K * Γ a * J)).transpose * (J.transpose * G * J) +
        (J.transpose * G * J) * (K * dJ + ∑ a, c a • (K * Γ a * J)) := by
  have h1 : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, J * (K * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJK, Matrix.one_mul]
  have h2 : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, K.transpose * (J.transpose * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hJK, Matrix.transpose_one, Matrix.one_mul]
  simp only [Fin.sum_univ_two, hdG, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, h1, h2, smul_add]
  abel

private lemma cov_algebra (K J dJ b : Matrix (Fin 2) (Fin 2) ℝ)
    (dB Γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (hJK : J * K = 1) :
    (-(K * dJ * K) * b + K * ∑ a, c a • dB a) * J + K * b * dJ +
        (K * dJ + ∑ a, c a • (K * Γ a * J)) * (K * b * J) -
        (K * b * J) * (K * dJ + ∑ a, c a • (K * Γ a * J)) =
      ∑ a, c a • (K * (dB a + Γ a * b - b * Γ a) * J) := by
  have h1 : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, J * (K * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hJK, Matrix.one_mul]
  simp only [Fin.sum_univ_two, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h1, smul_add, smul_sub]
  abel

private lemma mfd_comp_fwd {f h : S2 → E2} {g : E2 → E2} {q : S2} (hev : f =ᶠ[𝓝 q] (g ∘ h))
    (h1 : MDifferentiableAt (𝓡 2) (𝓡 2) g (h q)) (h2 : MDifferentiableAt (𝓡 2) (𝓡 2) h q) :
    (mfderiv (𝓡 2) (𝓡 2) f q : E2 →L[ℝ] E2) =
      (fderiv ℝ g (h q)).comp (mfderiv (𝓡 2) (𝓡 2) h q : E2 →L[ℝ] E2) := by
  exact hev.mfderiv_eq.trans ((mfderiv_comp q h1 h2).trans (by rw [mfderiv_eq_fderiv]; rfl))

private lemma mfd_comp_symm {f h : E2 → S2} {g : E2 → E2} {z : E2} (hev : f =ᶠ[𝓝 z] (h ∘ g))
    (h1 : MDifferentiableAt (𝓡 2) (𝓡 2) h (g z)) (h2 : MDifferentiableAt (𝓡 2) (𝓡 2) g z) :
    (mfderiv (𝓡 2) (𝓡 2) f z : E2 →L[ℝ] E2) =
      (mfderiv (𝓡 2) (𝓡 2) h (g z) : E2 →L[ℝ] E2).comp (fderiv ℝ g z) := by
  exact hev.mfderiv_eq.trans ((mfderiv_comp z h1 h2).trans (by rw [mfderiv_eq_fderiv]; rfl))


private noncomputable def mI [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (Φ : E2 → S2) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (@inner ℝ (TangentSpace (𝓡 2) (Φ z)) _
    (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 i)) (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 j)) : ℝ)

private lemma mI_eq [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (p : S2) (y : E2) :
    metricInChart p y = mI (extChartAt (𝓡 2) p).symm y := rfl

private noncomputable def eI
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (E : S2 → E2) (Φ : E2 → S2) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k j =>
    let v : E2 := mfderiv (𝓡 2) (𝓡 2) E (Φ z) (B (Φ z) (mfderiv (𝓡 2) (𝓡 2) Φ z (basisVec2 j)))
    v k

private lemma eI_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) (y : E2) :
    endomInChart B p y = eI B (extChartAt (𝓡 2) p) (extChartAt (𝓡 2) p).symm y := rfl

private lemma mI_change [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {Φ0 Φ : E2 → S2} {φ : E2 → E2} {z : E2} (hq : Φ0 z = Φ (φ z))
    (hd : (mfderiv (𝓡 2) (𝓡 2) Φ0 z : E2 →L[ℝ] E2) =
      (mfderiv (𝓡 2) (𝓡 2) Φ (φ z) : E2 →L[ℝ] E2).comp (fderiv ℝ φ z)) :
    mI Φ0 z = (matO (fderiv ℝ φ z)).transpose * mI Φ (φ z) * matO (fderiv ℝ φ z) := by
  have h : ∀ i, (mfderiv (𝓡 2) (𝓡 2) Φ0 z : E2 →L[ℝ] E2) (basisVec2 i) =
      matO (fderiv ℝ φ z) 0 i • (mfderiv (𝓡 2) (𝓡 2) Φ (φ z) : E2 →L[ℝ] E2) (basisVec2 0) +
      matO (fderiv ℝ φ z) 1 i • (mfderiv (𝓡 2) (𝓡 2) Φ (φ z) : E2 →L[ℝ] E2) (basisVec2 1) := by
    intro i
    rw [hd]
    exact lin_expand _ (fderiv ℝ φ z (basisVec2 i))
  exact metric_change_aux hq
    (fun i => (mfderiv (𝓡 2) (𝓡 2) Φ0 z : E2 →L[ℝ] E2) (basisVec2 i))
    (fun i => (mfderiv (𝓡 2) (𝓡 2) Φ (φ z) : E2 →L[ℝ] E2) (basisVec2 i)) (matO (fderiv ℝ φ z)) h

private lemma eI_matO
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (E : S2 → E2) (Φ : E2 → S2) (z : E2) (A b D : E2 →L[ℝ] E2)
    (hA : A = mfderiv (𝓡 2) (𝓡 2) E (Φ z)) (hb : b = B (Φ z)) (hD : D = mfderiv (𝓡 2) (𝓡 2) Φ z) :
    eI B E Φ z = matO (A.comp (b.comp D)) := by
  subst hA; subst hb; subst hD
  rfl

private lemma eI_change
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {E0 E : S2 → E2} {Φ0 Φ : E2 → S2} {φ ψ : E2 → E2} {z : E2} (hq : Φ0 z = Φ (φ z))
    (hd : (mfderiv (𝓡 2) (𝓡 2) Φ0 z : E2 →L[ℝ] E2) =
      (mfderiv (𝓡 2) (𝓡 2) Φ (φ z) : E2 →L[ℝ] E2).comp (fderiv ℝ φ z))
    (hf : (mfderiv (𝓡 2) (𝓡 2) E0 (Φ0 z) : E2 →L[ℝ] E2) =
      (fderiv ℝ ψ (φ z)).comp (mfderiv (𝓡 2) (𝓡 2) E (Φ0 z) : E2 →L[ℝ] E2)) :
    eI B E0 Φ0 z = matO (fderiv ℝ ψ (φ z)) * eI B E Φ (φ z) * matO (fderiv ℝ φ z) := by
  have key : ∀ q', Φ0 z = q' → (mfderiv (𝓡 2) (𝓡 2) E0 (Φ0 z) : E2 →L[ℝ] E2) =
      (fderiv ℝ ψ (φ z)).comp (mfderiv (𝓡 2) (𝓡 2) E q' : E2 →L[ℝ] E2) := by
    rintro _ rfl
    exact hf
  rw [eI_matO B E0 Φ0 z _ _ _ rfl rfl rfl, eI_matO B E Φ (φ z) _ _ _ rfl rfl rfl]
  exact endom_change_aux B hq _ _ _ _ (fderiv ℝ φ z) (fderiv ℝ ψ (φ z)) (key _ hq) hd _ _ rfl rfl

private lemma inv_pair {φ ψ : E2 → E2} {z : E2} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ (φ z)) (h1 : (ψ ∘ φ) =ᶠ[𝓝 z] id) (h2 : (φ ∘ ψ) =ᶠ[𝓝 (φ z)] id) :
    matO (fderiv ℝ ψ (φ z)) * matO (fderiv ℝ φ z) = 1 ∧
      matO (fderiv ℝ φ z) * matO (fderiv ℝ ψ (φ z)) = 1 := by
  have h0 : ψ (φ z) = z := h1.self_of_nhds
  have hφ' : DifferentiableAt ℝ φ (ψ (φ z)) := by rwa [h0]
  have e1 := (hψ.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv
  rw [h1.fderiv_eq, fderiv_id] at e1
  have e2 := (hφ'.hasFDerivAt.comp (φ z) hψ.hasFDerivAt).fderiv
  rw [h0, h2.fderiv_eq, fderiv_id] at e2
  exact ⟨matO_inv e1.symm, matO_inv e2.symm⟩

/-- The transition map between two charts, for opaque maps. -/
private lemma trans_gen
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (E0 E : S2 → E2) (Φ0 Φ : E2 → S2) (U0 U : Set S2) (hU0 : IsOpen U0) (hU : IsOpen U)
    (sΦ0 : ContMDiff (𝓡 2) (𝓡 2) ∞ Φ0) (sΦ : ContMDiff (𝓡 2) (𝓡 2) ∞ Φ)
    (sE0 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ E0 U0) (sE : ContMDiffOn (𝓡 2) (𝓡 2) ∞ E U)
    (l0 : ∀ q ∈ U0, Φ0 (E0 q) = q) (l : ∀ q ∈ U, Φ (E q) = q)
    (r0 : ∀ z, E0 (Φ0 z) = z) (r : ∀ z, E (Φ z) = z) (m0 : ∀ z, Φ0 z ∈ U0)
    (y : E2) (hy : Φ0 y ∈ U) :
    ∃ (φ ψ : E2 → E2) (V : Set E2), IsOpen V ∧ y ∈ V ∧ φ y = E (Φ0 y) ∧
      ContDiffOn ℝ ∞ φ V ∧ (∀ z ∈ V, ContDiffAt ℝ ∞ ψ (φ z)) ∧
      (∀ z ∈ V, matO (fderiv ℝ ψ (φ z)) * matO (fderiv ℝ φ z) = 1 ∧
        matO (fderiv ℝ φ z) * matO (fderiv ℝ ψ (φ z)) = 1) ∧
      (∀ z ∈ V, mI Φ0 z =
        (matO (fderiv ℝ φ z)).transpose * mI Φ (φ z) * matO (fderiv ℝ φ z)) ∧
      (∀ z ∈ V, eI B E0 Φ0 z =
        matO (fderiv ℝ ψ (φ z)) * eI B E Φ (φ z) * matO (fderiv ℝ φ z)) ∧
      (∀ z ∈ V, Φ0 z = Φ (φ z)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : E2 → E2, ∀ z, φ z = E (Φ0 z) := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E2 → E2, ∀ w, ψ w = E0 (Φ w) := ⟨_, fun _ => rfl⟩
  have hφ' : φ = E ∘ Φ0 := funext hφ
  have hψ' : ψ = E0 ∘ Φ := funext hψ
  have hV : IsOpen (Φ0 ⁻¹' U) := hU.preimage sΦ0.continuous
  have hW : IsOpen (Φ ⁻¹' U0) := hU0.preimage sΦ.continuous
  have cφ : ContDiffOn ℝ ∞ φ (Φ0 ⁻¹' U) := by
    rw [hφ']
    exact contMDiffOn_iff_contDiffOn.mp (sE.comp sΦ0.contMDiffOn (fun z hz => hz))
  have cψ : ContDiffOn ℝ ∞ ψ (Φ ⁻¹' U0) := by
    rw [hψ']
    exact contMDiffOn_iff_contDiffOn.mp (sE0.comp sΦ.contMDiffOn (fun z hz => hz))
  have hq : ∀ z ∈ Φ0 ⁻¹' U, Φ0 z = Φ (φ z) := fun z hz => by rw [hφ z, l _ hz]
  have hWz : ∀ z ∈ Φ0 ⁻¹' U, φ z ∈ Φ ⁻¹' U0 := fun z hz => by
    change Φ (φ z) ∈ U0
    rw [← hq z hz]; exact m0 z
  have aφ : ∀ z ∈ Φ0 ⁻¹' U, ContDiffAt ℝ ∞ φ z := fun z hz => cφ.contDiffAt (hV.mem_nhds hz)
  have aψ : ∀ z ∈ Φ0 ⁻¹' U, ContDiffAt ℝ ∞ ψ (φ z) := fun z hz =>
    cψ.contDiffAt (hW.mem_nhds (hWz z hz))
  have hd : ∀ z ∈ Φ0 ⁻¹' U, (mfderiv (𝓡 2) (𝓡 2) Φ0 z : E2 →L[ℝ] E2) =
      (mfderiv (𝓡 2) (𝓡 2) Φ (φ z) : E2 →L[ℝ] E2).comp (fderiv ℝ φ z) := by
    intro z hz
    refine mfd_comp_symm (f := Φ0) (h := Φ) (g := φ) ?_ ((sΦ _).mdifferentiableAt (by simp))
      ((contMDiffAt_iff_contDiffAt.mpr (aφ z hz)).mdifferentiableAt (by simp))
    filter_upwards [hV.mem_nhds hz] with u hu using hq u hu
  have hf : ∀ z ∈ Φ0 ⁻¹' U, (mfderiv (𝓡 2) (𝓡 2) E0 (Φ0 z) : E2 →L[ℝ] E2) =
      (fderiv ℝ ψ (φ z)).comp (mfderiv (𝓡 2) (𝓡 2) E (Φ0 z) : E2 →L[ℝ] E2) := by
    intro z hz
    have hz' : Φ0 z ∈ U := hz
    have aψ' : ContDiffAt ℝ ∞ ψ (E (Φ0 z)) := by rw [← hφ z]; exact aψ z hz
    rw [hφ z]
    refine mfd_comp_fwd (f := E0) (h := E) (g := ψ) ?_
      ((contMDiffAt_iff_contDiffAt.mpr aψ').mdifferentiableAt (by simp))
      ((sE.contMDiffAt (hU.mem_nhds hz')).mdifferentiableAt (by simp))
    filter_upwards [hU.mem_nhds hz'] with q hqU
    change E0 q = ψ (E q)
    rw [hψ, l q hqU]
  refine ⟨φ, ψ, Φ0 ⁻¹' U, hV, hy, hφ y, cφ, aψ, fun z hz => ?_,
    fun z hz => mI_change (hq z hz) (hd z hz),
    fun z hz => eI_change B (hq z hz) (hd z hz) (hf z hz), hq⟩
  refine inv_pair ((aφ z hz).differentiableAt (by simp)) ((aψ z hz).differentiableAt (by simp)) ?_ ?_
  · filter_upwards [hV.mem_nhds hz] with u hu
    change ψ (φ u) = u
    rw [hψ, ← hq u hu, r0]
  · filter_upwards [hW.mem_nhds (hWz z hz)] with w hw
    change φ (ψ w) = w
    rw [hφ, hψ, l0 _ hw, r]

/-- The transition map between two charts, with the laws for the metric and for an endomorphism. -/
private lemma chart_transition
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ : S2) (y : E2) (p : S2) (hp : (extChartAt (𝓡 2) p₀).symm y = p) :
    ∃ (φ ψ : E2 → E2) (V : Set E2), IsOpen V ∧ y ∈ V ∧ φ y = extChartAt (𝓡 2) p p ∧
      ContDiffOn ℝ ∞ φ V ∧ (∀ z ∈ V, ContDiffAt ℝ ∞ ψ (φ z)) ∧
      (∀ z ∈ V, matO (fderiv ℝ ψ (φ z)) * matO (fderiv ℝ φ z) = 1 ∧
        matO (fderiv ℝ φ z) * matO (fderiv ℝ ψ (φ z)) = 1) ∧
      (∀ z ∈ V, metricInChart p₀ z =
        (matO (fderiv ℝ φ z)).transpose * metricInChart p (φ z) * matO (fderiv ℝ φ z)) ∧
      (∀ z ∈ V, endomInChart B p₀ z =
        matO (fderiv ℝ ψ (φ z)) * endomInChart B p (φ z) * matO (fderiv ℝ φ z)) ∧
      (∀ z ∈ V, psi p₀ z = psi p (φ z)) := by
  have ht : ∀ (q : S2) (z : E2), z ∈ (extChartAt (𝓡 2) q).target := fun q z => by
    rw [extChartAt_target_S2 q]; trivial
  have hs : ∀ q : S2, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) q) (extChartAt (𝓡 2) q).source :=
    fun q => by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
  obtain ⟨φ, ψ, V, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    trans_gen B (extChartAt (𝓡 2) p₀) (extChartAt (𝓡 2) p) (extChartAt (𝓡 2) p₀).symm
      (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p₀).source (extChartAt (𝓡 2) p).source
      (isOpen_extChartAt_source p₀) (isOpen_extChartAt_source p)
      (contMDiff_extChartAt_symm p₀) (contMDiff_extChartAt_symm p) (hs p₀) (hs p)
      (fun q hq => (extChartAt (𝓡 2) p₀).left_inv hq) (fun q hq => (extChartAt (𝓡 2) p).left_inv hq)
      (fun z => (extChartAt (𝓡 2) p₀).right_inv (ht p₀ z))
      (fun z => (extChartAt (𝓡 2) p).right_inv (ht p z))
      (fun z => (extChartAt (𝓡 2) p₀).map_target (ht p₀ z)) y
      (by rw [hp]; exact mem_extChartAt_source p)
  refine ⟨φ, ψ, V, h1, h2, h3.trans (by rw [hp]), h4, h5, h6, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [mI_eq, mI_eq]; exact h7 z hz
  · rw [eI_eq, eI_eq]; exact h8 z hz
  · exact congrArg (Subtype.val : S2 → E3) (h9 z hz)

set_option maxHeartbeats 4000000 in
/-- Change of chart for the metric, the round metric, the endomorphism and its derivative. -/
private lemma chart_change
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hB : IsC2Endom B) (p₀ : S2) (y : E2) (p : S2) (hp : (extChartAt (𝓡 2) p₀).symm y = p) :
    ∃ J K : Matrix (Fin 2) (Fin 2) ℝ, K * J = 1 ∧ J * K = 1 ∧
      metricInChart p₀ y = J.transpose * metricInChart p (extChartAt (𝓡 2) p p) * J ∧
      roundMetricInChart p₀ y =
        J.transpose * roundMetricInChart p (extChartAt (𝓡 2) p p) * J ∧
      ∀ i : Fin 2, (Matrix.of fun k j => covDerivEndomInChart B p₀ k i j y) =
        ∑ a : Fin 2, J a i • (K * (Matrix.of fun c b =>
          covDerivEndomInChart B p c a b (extChartAt (𝓡 2) p p)) * J) := by
  obtain ⟨φ, ψ, V, hV_open, hy_V, hφy0, hφ_smooth, hψc, hKJ_on, hg_trans, hB_trans, hpsi⟩ :=
    chart_transition B p₀ y p hp
  rw [← hφy0]
  have heₚ_tgt : (extChartAt (𝓡 2) p).target = Set.univ := extChartAt_target_S2 p
  have hV_nhds : V ∈ 𝓝 y := hV_open.mem_nhds hy_V
  let J : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => matO (fderiv ℝ φ z)
  let K : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => matO (fderiv ℝ ψ (φ z))
  have hJ_c : ∀ z ∈ V, ∀ a i, ContDiffAt ℝ ∞ (fun u => J u a i) z := by
    intro z hz a i
    have hφz : ContDiffAt ℝ ∞ φ z := hφ_smooth.contDiffAt (hV_open.mem_nhds hz)
    have h1 := ((ContinuousLinearMap.apply ℝ E2 (basisVec2 i)).contDiff.contDiffAt).comp z
      (hφz.fderiv_right (m := ∞) (by simp))
    exact ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt).comp z h1
  have hK_c : ∀ z ∈ V, ∀ i a, ContDiffAt ℝ ∞ (fun u => K u i a) z := by
    intro z hz i a
    have hφz : ContDiffAt ℝ ∞ φ z := hφ_smooth.contDiffAt (hV_open.mem_nhds hz)
    have hψw : ContDiffAt ℝ ∞ ψ (φ z) := hψc z hz
    have h1 := ((ContinuousLinearMap.apply ℝ E2 (basisVec2 a)).contDiff.contDiffAt).comp (φ z)
      (hψw.fderiv_right (m := ∞) (by simp))
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).comp (φ z) h1
    exact h2.comp z hφz
  have hJ_sym : ∀ z ∈ V, ∀ a i j : Fin 2, partialMat2 J j z a i = partialMat2 J i z a j := by
    intro z hz a i j
    have hφa : ContDiffAt ℝ 2 (fun u => φ u a) z :=
      (((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt).comp z
        (hφ_smooth.contDiffAt (hV_open.mem_nhds hz))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hJe : ∀ k : Fin 2, (fun u => J u a k) =ᶠ[𝓝 z] partialDeriv2 (fun u => φ u a) k := by
      intro k
      filter_upwards [hV_open.mem_nhds hz] with u hu
      have hφu : DifferentiableAt ℝ φ u := (hφ_smooth.contDiffAt (hV_open.mem_nhds hu)).differentiableAt (by simp)
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp u hφu.hasFDerivAt).fderiv
      change fderiv ℝ φ u (basisVec2 k) a = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) a) ∘ φ) u (basisVec2 k)
      rw [hc]; rfl
    change partialDeriv2 (fun u => J u a i) j z = partialDeriv2 (fun u => J u a j) i z
    rw [partialDeriv2_congr_nhds (hJe i), partialDeriv2_congr_nhds (hJe j)]
    exact partialDeriv2_comm hφa i j
  let Γ₀ : Fin 2 → E2 → Matrix (Fin 2) (Fin 2) ℝ := fun i z =>
    Matrix.of fun k l => christoffelInChart p₀ k i l z
  let Γₚ : Fin 2 → E2 → Matrix (Fin 2) (Fin 2) ℝ := fun a w =>
    Matrix.of fun c d => christoffelInChart p c a d w
  have hΓ_trans : ∀ z ∈ V, ∀ i : Fin 2,
      Γ₀ i z = K z * partialMat2 J i z +
        ∑ a : Fin 2, J z a i • (K z * Γₚ a (φ z) * J z) := by
    intro z hz
    let Γtilde : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i =>
      K z * partialMat2 J i z + ∑ a : Fin 2, J z a i • (K z * Γₚ a (φ z) * J z)
    have hsym_tilde : ∀ k i j : Fin 2, Γtilde i k j = Γtilde j k i := by
      intro k i j
      simp only [Γtilde, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Γₚ, Matrix.of_apply]
      have h1 : ∑ x : Fin 2, K z k x * partialMat2 J i z x j =
          ∑ x : Fin 2, K z k x * partialMat2 J j z x i := by
        refine Finset.sum_congr rfl fun x _ => by rw [hJ_sym z hz x j i]
      rw [h1]
      congr 1
      have e : ∀ c, christoffelInChart p c 1 0 (φ z) = christoffelInChart p c 0 1 (φ z) :=
        fun c => christoffelInChart_symm p c 1 0 _
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, e] <;>
      ring
    have hcompat_tilde : ∀ i : Fin 2,
        partialMat2 (metricInChart p₀) i z =
          (Γtilde i).transpose * metricInChart p₀ z + metricInChart p₀ z * Γtilde i := by
      intro i
      have hV_z : V ∈ 𝓝 z := hV_open.mem_nhds hz
      have hφz : DifferentiableAt ℝ φ z :=
        (hφ_smooth.contDiffAt hV_z).differentiableAt (by simp)
      have hJz_diff : ∀ r c, DifferentiableAt ℝ (fun u => J u r c) z :=
        fun r c => (hJ_c z hz r c).differentiableAt (by simp)
      have hgp_diff : ∀ r c, DifferentiableAt ℝ (fun w => metricInChart p w r c) (φ z) :=
        fun r c => (contDiff_metricInChart p r c).differentiable (by simp) (φ z)
      have hgpφ_diff : ∀ r c, DifferentiableAt ℝ (fun u => metricInChart p (φ u) r c) z :=
        fun r c => (hgp_diff r c).comp z hφz
      have hstep1 : partialMat2 (metricInChart p₀) i z =
          partialMat2 (fun u => (J u).transpose * metricInChart p (φ u) * J u) i z :=
        partialMat2_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_z, hg_trans⟩)
      rw [hstep1,
        partialMat2_mul
          (fun r c => by
            have hmul : (fun u => ((J u).transpose * metricInChart p (φ u)) r c) =
                fun u => ∑ m : Fin 2, J u m r * metricInChart p (φ u) m c := by
              funext u; simp [Matrix.mul_apply]
            rw [hmul]
            exact DifferentiableAt.fun_sum fun m _ => (hJz_diff m r).mul (hgpφ_diff m c))
          hJz_diff,
        partialMat2_mul (A := fun u => (J u).transpose) (B := fun u => metricInChart p (φ u))
          (fun r c => hJz_diff c r) hgpφ_diff,
        partialMat2_transpose,
        partialMat2_comp hgp_diff hφz]
      -- Use metric_compat in chart p
      have hmc_p : ∀ a : Fin 2, partialMat2 (metricInChart p) a (φ z) =
          (Γₚ a (φ z)).transpose * metricInChart p (φ z) +
          metricInChart p (φ z) * Γₚ a (φ z) := by
        intro a
        ext r s
        simp only [partialMat2, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Γₚ]
        rw [metric_compat p a r s (φ z)]
        exact (add_comm _ _).trans (congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun m _ => by rw [metricInChart_symm p (φ z) s m, mul_comm]) rfl)
      have hJK : J z * K z = 1 := (hKJ_on z hz).2
      rw [hg_trans z hz]
      exact compat_algebra (K z) (J z) (partialMat2 J i z) (metricInChart p (φ z))
        (fun a => partialMat2 (metricInChart p) a (φ z)) (fun a => Γₚ a (φ z))
        (fun a => J z a i) hJK hmc_p
    have hres := koszul_unique p₀ z Γtilde hsym_tilde hcompat_tilde
    intro i
    ext k j
    exact (hres k i j).symm
  have hround : roundMetricInChart p₀ y =
      (J y).transpose * roundMetricInChart p (φ y) * J y := by
    have hev : psi p₀ =ᶠ[𝓝 y] (psi p ∘ φ) := by
      filter_upwards [hV_nhds] with u hu using hpsi u hu
    have h1 : DifferentiableAt ℝ (psi p) (φ y) := (contDiff_psi p).differentiable (by simp) _
    have h2 : DifferentiableAt ℝ φ y :=
      (hφ_smooth.contDiffAt hV_nhds).differentiableAt (by simp)
    have hd : fderiv ℝ (psi p₀) y = (fderiv ℝ (psi p) (φ y)).comp (fderiv ℝ φ y) := by
      rw [hev.fderiv_eq]
      exact (h1.hasFDerivAt.comp y h2.hasFDerivAt).fderiv
    exact gram_change (fun i => fderiv ℝ (psi p₀) y (basisVec2 i))
      (fun i => fderiv ℝ (psi p) (φ y) (basisVec2 i)) (J y) (fun i => by
        rw [hd]
        have h := (toE2_eta (fderiv ℝ φ y (basisVec2 i))).symm
        change fderiv ℝ (psi p) (φ y) (fderiv ℝ φ y (basisVec2 i)) = _
        conv_lhs => rw [h]
        unfold toE2
        rw [map_add, map_smul, map_smul]
        rfl)
  refine ⟨J y, K y, (hKJ_on y hy_V).1, (hKJ_on y hy_V).2, hg_trans y hy_V, hround, ?_⟩
  let cov₀ : Fin 2 → E2 → Matrix (Fin 2) (Fin 2) ℝ := fun i z =>
    Matrix.of fun k j => covDerivEndomInChart B p₀ k i j z
  let covₚ : Fin 2 → E2 → Matrix (Fin 2) (Fin 2) ℝ := fun a w =>
    Matrix.of fun c b => covDerivEndomInChart B p c a b w
  have hcov_eq_mat : ∀ (q : S2) (i : Fin 2) (z : E2),
      Matrix.of (fun k j => covDerivEndomInChart B q k i j z) =
        partialMat2 (endomInChart B q) i z +
        Matrix.of (fun k l => christoffelInChart q k i l z) * endomInChart B q z -
        endomInChart B q z * Matrix.of (fun l j => christoffelInChart q l i j z) := by
    intro q i z
    ext k j
    simp [covDerivEndomInChart, partialMat2, Matrix.mul_apply]
    ring
  have hcov_trans : ∀ i : Fin 2,
      cov₀ i y = ∑ a : Fin 2, J y a i • (K y * covₚ a (φ y) * J y) := by
    intro i
    have hcov0 := hcov_eq_mat p₀ i y
    change cov₀ i y = _ at hcov0
    rw [hcov0]
    have hφy : DifferentiableAt ℝ φ y := (hφ_smooth.contDiffAt hV_nhds).differentiableAt (by simp)
    have hJy_diff : ∀ r c, DifferentiableAt ℝ (fun z => J z r c) y :=
      fun r c => (hJ_c y hy_V r c).differentiableAt (by simp)
    have hKy_diff : ∀ r c, DifferentiableAt ℝ (fun z => K z r c) y :=
      fun r c => (hK_c y hy_V r c).differentiableAt (by simp)
    have hBp_diff : ∀ r c, DifferentiableAt ℝ (fun w => endomInChart B p w r c) (φ y) := by
      intro r c
      have hc2 : ContDiffOn ℝ 2 (fun w => endomInChart B p w r c) Set.univ := by
        rw [← heₚ_tgt]; exact hB p r c
      exact ((contDiffOn_univ.mp hc2).differentiable (by norm_num) (φ y))
    have hBpφ_diff : ∀ r c, DifferentiableAt ℝ (fun z => endomInChart B p (φ z) r c) y :=
      fun r c => (hBp_diff r c).comp y hφy
    have hdK : partialMat2 K i y = -(K y * partialMat2 J i y * K y) :=
      partialMat2_inv_eq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_nhds, fun z hz => (hKJ_on z hz).1⟩)
        hJy_diff hKy_diff
    have hpartB : partialMat2 (endomInChart B p₀) i y =
        partialMat2 (fun z => K z * endomInChart B p (φ z) * J z) i y :=
      partialMat2_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_nhds, hB_trans⟩)
    rw [hpartB,
      partialMat2_mul
        (fun r c => by
          have : (fun z => (K z * endomInChart B p (φ z)) r c) =
              fun z => ∑ m : Fin 2, K z r m * endomInChart B p (φ z) m c := by
            funext z; simp [Matrix.mul_apply]
          rw [this]; exact DifferentiableAt.fun_sum fun m _ => (hKy_diff r m).mul (hBpφ_diff m c))
        hJy_diff,
      partialMat2_mul (A := K) (B := fun z => endomInChart B p (φ z)) hKy_diff hBpφ_diff,
      partialMat2_comp hBp_diff hφy,
      hdK]
    have hΓ₀_y := hΓ_trans y hy_V i
    change Γ₀ i y = _ at hΓ₀_y
    have hB₀_y := hB_trans y hy_V
    have hJK : J y * K y = 1 := (hKJ_on y hy_V).2
    change _ + Γ₀ i y * endomInChart B p₀ y - endomInChart B p₀ y * Γ₀ i y = _
    rw [hΓ₀_y, hB₀_y]
    have hcovp : ∀ a : Fin 2, covₚ a (φ y) =
        partialMat2 (endomInChart B p) a (φ y) +
        Γₚ a (φ y) * endomInChart B p (φ y) -
        endomInChart B p (φ y) * Γₚ a (φ y) := fun a => hcov_eq_mat p a (φ y)
    simp_rw [hcovp]
    exact cov_algebra (K y) (J y) (partialMat2 J i y) (endomInChart B p (φ y))
      (fun a => partialMat2 (endomInChart B p) a (φ y)) (fun a => Γₚ a (φ y))
      (fun a => J y a i) hJK
  exact hcov_trans

private lemma quad_pos
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (p : S2) (y : E2) (a b : ℝ) :
    0 ≤ metricInChart p y 0 0 * a ^ 2 + 2 * metricInChart p y 0 1 * (a * b) +
        metricInChart p y 1 1 * b ^ 2 ∧
    (metricInChart p y 0 0 * a ^ 2 + 2 * metricInChart p y 0 1 * (a * b) +
        metricInChart p y 1 1 * b ^ 2 = 0 → a = 0 ∧ b = 0) := by
  have h0 := metricInChart_pos_00 p y
  have hd := metricInChart_det_pos p y
  rw [Matrix.det_fin_two, metricInChart_symm p y 1 0] at hd
  set g00 := metricInChart p y 0 0
  set g01 := metricInChart p y 0 1
  set g11 := metricInChart p y 1 1
  have key : g00 * (g00 * a ^ 2 + 2 * g01 * (a * b) + g11 * b ^ 2) =
      (g00 * a + g01 * b) ^ 2 + (g00 * g11 - g01 * g01) * b ^ 2 := by ring
  constructor
  · have h : 0 ≤ g00 * (g00 * a ^ 2 + 2 * g01 * (a * b) + g11 * b ^ 2) := by
      rw [key]; positivity
    exact nonneg_of_mul_nonneg_right h h0
  · intro h
    rw [h, mul_zero] at key
    have h1 : 0 ≤ (g00 * a + g01 * b) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (g00 * g11 - g01 * g01) * b ^ 2 := by positivity
    have hb2 : (g00 * g11 - g01 * g01) * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by
      rcases mul_eq_zero.mp hb2 with h | h
      · exact absurd h hd.ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    subst hb
    have ha2 : (g00 * a + g01 * 0) ^ 2 = 0 := by linarith
    have ha : g00 * a = 0 := by simpa using ha2
    exact ⟨(mul_eq_zero.mp ha).resolve_left h0.ne', rfl⟩

/-- Codazzi norm in an arbitrary chart, two-dimensional form. -/
private noncomputable def codQ
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) (y : E2) : ℝ :=
  2 * (metricInChart p y 0 0 * codazziInChart B p 0 0 1 y ^ 2 +
    2 * metricInChart p y 0 1 * (codazziInChart B p 0 0 1 y * codazziInChart B p 1 0 1 y) +
    metricInChart p y 1 1 * codazziInChart B p 1 0 1 y ^ 2) / (metricInChart p y).det

private lemma codazzi_diag
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) (y : E2)
    (k i : Fin 2) : codazziInChart B p k i i y = 0 := sub_self _

private lemma codazzi_anti
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) (y : E2)
    (k : Fin 2) : codazziInChart B p k 1 0 y = -codazziInChart B p k 0 1 y := by
  unfold codazziInChart; ring

private lemma codazziNormSq_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) :
    codazziNormSq B p = codQ B p (extChartAt (𝓡 2) p p) := by
  unfold codazziNormSq codQ
  dsimp only
  set y := extChartAt (𝓡 2) p p
  obtain ⟨h00, h01, h10, h11⟩ := invMetricInChart_apply_explicit p y
  have hd := (metricInChart_det_pos p y).ne'
  have hs := metricInChart_symm p y 1 0
  simp only [Fin.sum_univ_two, codazzi_diag, codazzi_anti, h00, h01, h10, h11, hs,
    mul_zero, zero_mul, add_zero, zero_add]
  have hD : (metricInChart p y).det =
      metricInChart p y 0 0 * metricInChart p y 1 1 -
        metricInChart p y 0 1 * metricInChart p y 0 1 := by
    rw [Matrix.det_fin_two, hs]
  set D := (metricInChart p y).det
  field_simp
  rw [hD]
  ring

private lemma codQ_change
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hB : IsC2Endom B) (p₀ : S2) (y : E2) (p : S2) (hp : (extChartAt (𝓡 2) p₀).symm y = p) :
    codQ B p₀ y = codQ B p (extChartAt (𝓡 2) p p) ∧
    (metricInChart p₀ y).det / (roundMetricInChart p₀ y).det =
      (metricInChart p (extChartAt (𝓡 2) p p)).det /
        (roundMetricInChart p (extChartAt (𝓡 2) p p)).det := by
  obtain ⟨J, K, hKJ, hJK, hg, hr, hc⟩ := chart_change B hB p₀ y p hp
  set z := extChartAt (𝓡 2) p p
  have hdet : J.det * K.det = 1 := by rw [← Matrix.det_mul, hJK, Matrix.det_one]
  have hJ : J.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hgd : (metricInChart p₀ y).det = J.det ^ 2 * (metricInChart p z).det := by
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hrd : (roundMetricInChart p₀ y).det = J.det ^ 2 * (roundMetricInChart p z).det := by
    rw [hr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  refine ⟨?_, ?_⟩
  · -- vector form of the Codazzi defect
    have hw : ∀ k : Fin 2, codazziInChart B p₀ k 0 1 y =
        J.det * (K k 0 * codazziInChart B p 0 0 1 z + K k 1 * codazziInChart B p 1 0 1 z) := by
      intro k
      have h0 := congr_fun (congr_fun (hc 0) k) 1
      have h1 := congr_fun (congr_fun (hc 1) k) 0
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
        smul_eq_mul, Fin.sum_univ_two] at h0 h1
      unfold codazziInChart
      rw [h0, h1, Matrix.det_fin_two]
      ring
    have hJw : ∀ a : Fin 2, J a 0 * codazziInChart B p₀ 0 0 1 y + J a 1 * codazziInChart B p₀ 1 0 1 y =
        J.det * codazziInChart B p a 0 1 z := by
      intro a
      have e0 := congr_fun (congr_fun hJK a) 0
      have e1 := congr_fun (congr_fun hJK a) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at e0 e1
      rw [hw 0, hw 1]
      have : J a 0 * (J.det * (K 0 0 * codazziInChart B p 0 0 1 z + K 0 1 * codazziInChart B p 1 0 1 z)) +
          J a 1 * (J.det * (K 1 0 * codazziInChart B p 0 0 1 z + K 1 1 * codazziInChart B p 1 0 1 z)) =
          J.det * ((J a 0 * K 0 0 + J a 1 * K 1 0) * codazziInChart B p 0 0 1 z +
            (J a 0 * K 0 1 + J a 1 * K 1 1) * codazziInChart B p 1 0 1 z) := by ring
      rw [this, e0, e1]
      clear hw e0 e1 this
      match a with
      | 0 => simp
      | 1 => simp
    have hq : metricInChart p₀ y 0 0 * codazziInChart B p₀ 0 0 1 y ^ 2 +
        2 * metricInChart p₀ y 0 1 * (codazziInChart B p₀ 0 0 1 y * codazziInChart B p₀ 1 0 1 y) +
        metricInChart p₀ y 1 1 * codazziInChart B p₀ 1 0 1 y ^ 2 =
        J.det ^ 2 * (metricInChart p z 0 0 * codazziInChart B p 0 0 1 z ^ 2 +
        2 * metricInChart p z 0 1 * (codazziInChart B p 0 0 1 z * codazziInChart B p 1 0 1 z) +
        metricInChart p z 1 1 * codazziInChart B p 1 0 1 z ^ 2) := by
      have hj0 := hJw 0
      have hj1 := hJw 1
      have hs := metricInChart_symm p z 1 0
      rw [hg]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hs]
      set w0 := codazziInChart B p₀ 0 0 1 y
      set w1 := codazziInChart B p₀ 1 0 1 y
      set v0 := codazziInChart B p 0 0 1 z
      set v1 := codazziInChart B p 1 0 1 z
      have : J.det ^ 2 * (metricInChart p z 0 0 * v0 ^ 2 +
          2 * metricInChart p z 0 1 * (v0 * v1) + metricInChart p z 1 1 * v1 ^ 2) =
          metricInChart p z 0 0 * (J.det * v0) ^ 2 +
          2 * metricInChart p z 0 1 * ((J.det * v0) * (J.det * v1)) +
          metricInChart p z 1 1 * (J.det * v1) ^ 2 := by ring
      rw [this, ← hj0, ← hj1]
      ring
    unfold codQ
    rw [hq, hgd]
    have hd := (metricInChart_det_pos p z).ne'
    field_simp
  · rw [hgd, hrd, mul_div_mul_left _ _ (pow_ne_zero 2 hJ)]

private lemma round_det_pos (p : S2) (y : E2) : 0 < (roundMetricInChart p y).det := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  let d := fderiv ℝ (psi p) y
  have hinj : ∀ v : E2, d v = 0 → v = 0 := by
    intro v hv
    have h1 := dval_dInv p y v
    have h2 : mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y v = 0 := by
      have hi := mfderiv_coe_sphere_injective (E := E3) (n := 2) ((extChartAt (𝓡 2) p).symm y)
      apply hi
      rw [map_zero]
      exact h1.trans hv
    have hc : mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y v) = v :=
      congr_arg (fun T => T v) (mfderiv_extChartAt_comp_symm p y)
    rw [h2, map_zero] at hc
    exact hc.symm
  let a := d (basisVec2 0)
  let b := d (basisVec2 1)
  have ha : a ≠ 0 := by
    intro h0
    have h := congr_arg (fun w : E2 => w 0) (hinj _ h0)
    simp [basisVec2] at h
  have haa : 0 < inner ℝ a a := real_inner_self_pos.mpr ha
  let v : E2 := (-inner ℝ a b : ℝ) • basisVec2 0 + (inner ℝ a a : ℝ) • basisVec2 1
  have hv : d v ≠ 0 := by
    intro h0
    have h := congr_arg (fun w : E2 => w 1) (hinj _ h0)
    simp [v, basisVec2] at h
    exact ha h
  have hpos : 0 < inner ℝ (d v) (d v) := real_inner_self_pos.mpr hv
  have hdv : d v = (-inner ℝ a b : ℝ) • a + (inner ℝ a a : ℝ) • b := by
    simp only [v, map_add, map_smul]; rfl
  have hexp : inner ℝ (d v) (d v) =
      inner ℝ a a * (inner ℝ a a * inner ℝ b b - inner ℝ a b * inner ℝ b a) := by
    rw [hdv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm a b]
    ring
  rw [hexp] at hpos
  rw [Matrix.det_fin_two]
  exact (pos_iff_pos_of_mul_pos hpos).mp haa

private lemma continuous_of_chart {f : S2 → ℝ} {G : S2 → E2 → ℝ} (hG : ∀ p₀, Continuous (G p₀))
    (h : ∀ (p₀ : S2) (y : E2), G p₀ y = f ((extChartAt (𝓡 2) p₀).symm y)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have h1 : ContinuousAt (fun q => G p₀ (extChartAt (𝓡 2) p₀ q)) p₀ :=
    (hG p₀).continuousAt.comp (continuousAt_extChartAt p₀)
  refine h1.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p₀] with q hq
  rw [h, (extChartAt (𝓡 2) p₀).left_inv hq]

private lemma continuous_codazzi
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB : IsC2Endom B) (p : S2) (k i j : Fin 2) : Continuous (codazziInChart B p k i j) := by
  have hE : ∀ a b, ContDiff ℝ 2 (fun y => endomInChart B p y a b) := fun a b => by
    rw [← contDiffOn_univ, ← extChartAt_target_S2 p]; exact hB p a b
  have hΓ : ∀ a b c, Continuous (christoffelInChart p a b c) := fun a b c =>
    (contDiff_christoffelInChart p a b c).continuous
  have hcov : ∀ a b c, Continuous (covDerivEndomInChart B p a b c) := by
    intro a b c
    unfold covDerivEndomInChart
    refine ((contDiff_partialDeriv2_one (hE a c) b).continuous.add ?_).sub ?_
    · exact continuous_finset_sum _ fun l _ => (hΓ _ _ _).mul (hE _ _).continuous
    · exact continuous_finset_sum _ fun l _ => (hΓ _ _ _).mul (hE _ _).continuous
  exact (hcov k i j).sub (hcov k j i)

private lemma continuous_gdet
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)] (p : S2) :
    Continuous (fun y => (metricInChart p y).det) := by
  have hg := fun a b => (contDiff_metricInChart p a b).continuous
  simp_rw [Matrix.det_fin_two]
  exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))

private lemma continuous_codazziNormSq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB : IsC2Endom B) : Continuous (codazziNormSq B) := by
  refine continuous_of_chart (G := codQ B) (fun p => ?_) (fun p₀ y => ?_)
  · have hg := fun a b => (contDiff_metricInChart p a b).continuous
    have hc := fun k => continuous_codazzi hB p k 0 1
    unfold codQ
    refine Continuous.div ?_ (continuous_gdet p) (fun y => (metricInChart_det_pos p y).ne')
    exact continuous_const.mul ((((hg 0 0).mul ((hc 0).pow 2)).add
      ((continuous_const.mul (hg 0 1)).mul ((hc 0).mul (hc 1)))).add ((hg 1 1).mul ((hc 1).pow 2)))
  · rw [codazziNormSq_eq]
    exact (codQ_change B hB p₀ y _ rfl).1

private lemma continuous_areaDensity
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)] :
    Continuous (fun p : S2 => areaDensity p) := by
  have hB : IsC2Endom (polyShapeOp 0) := isC2_polyShapeOp 0
  refine continuous_of_chart
    (G := fun p y => Real.sqrt ((metricInChart p y).det / (roundMetricInChart p y).det))
    (fun p => ?_) (fun p₀ y => ?_)
  · refine Continuous.sqrt ((continuous_gdet p).div ?_ (fun y => (round_det_pos p y).ne'))
    have hd : ∀ a, Continuous (fun y => fderiv ℝ (psi p) y (basisVec2 a)) := fun a =>
      ((ContinuousLinearMap.apply ℝ E3 (basisVec2 a)).contDiff.comp
        ((contDiff_psi p).fderiv_right (m := ∞) (by simp))).continuous
    have hr : ∀ a b, Continuous (fun y => roundMetricInChart p y a b) := fun a b =>
      (hd a).inner (hd b)
    simp_rw [Matrix.det_fin_two]
    exact ((hr 0 0).mul (hr 1 1)).sub ((hr 0 1).mul (hr 1 0))
  · exact congr_arg Real.sqrt (codQ_change _ hB p₀ y _ rfl).2

private lemma areaDensity_pos
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (p : S2) : 0 < areaDensity p :=
  Real.sqrt_pos.mpr (div_pos (metricInChart_det_pos p _) (round_det_pos p _))

private noncomputable def negF (t d : ℝ) : ℝ :=
  (max (-((t - Real.sqrt (t ^ 2 - 4 * d)) / 2)) 0) ^ 2 +
    (max (-((t + Real.sqrt (t ^ 2 - 4 * d)) / 2)) 0) ^ 2

private lemma continuous_negF : Continuous (fun q : ℝ × ℝ => negF q.1 q.2) := by
  unfold negF; fun_prop

private lemma tendsto_negF {a b : ℕ → ℝ} {t d : ℝ} (ha : Tendsto a atTop (𝓝 t))
    (hb : Tendsto b atTop (𝓝 d)) :
    Tendsto (fun n => negF (a n) (b n)) atTop (𝓝 (negF t d)) := by
  have hs : Tendsto (fun n => Real.sqrt (a n ^ 2 - 4 * b n)) atTop
      (𝓝 (Real.sqrt (t ^ 2 - 4 * d))) :=
    (Real.continuous_sqrt.tendsto _).comp ((ha.pow 2).sub (hb.const_mul 4))
  unfold negF
  exact ((((ha.sub hs).div_const 2).neg.max tendsto_const_nhds).pow 2).add
    ((((ha.add hs).div_const 2).neg.max tendsto_const_nhds).pow 2)

private lemma fatou_zero {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hf0 : ∀ n x, 0 ≤ f n x) (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) (x : X) : g x = 0 := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (hlim x) fun n => hf0 n x
  have hI : ∀ n, Integrable (f n) μ := fun n =>
    (hf n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop := by
    have h := lintegral_liminf_le (μ := μ) (u := atTop) (f := fun n x => ENNReal.ofReal (f n x))
      (fun n => (hf n).measurable.ennreal_ofReal)
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun x => ?_
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hlim x)).liminf_eq.symm
  have h2 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hint
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun n => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall (hf0 n))
  rw [h2.liminf_eq] at h1
  have h3 := (lintegral_eq_zero_iff hg.measurable.ennreal_ofReal).mp (le_antisymm h1 bot_le)
  have h4 : (fun x => ENNReal.ofReal (g x)) = fun _ => 0 :=
    (ENNReal.continuous_ofReal.comp hg).ae_eq_iff_eq μ continuous_const |>.mp h3
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (congr_fun h4 x)) (hg0 x)

private lemma negF_zero {t d : ℝ} (hdisc : 0 ≤ t ^ 2 - 4 * d) (h0 : negF t d = 0) :
    0 ≤ t ∧ 0 ≤ d := by
  unfold negF at h0
  have hs := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ Real.sqrt (t ^ 2 - 4 * d) := Real.sqrt_nonneg _
  generalize Real.sqrt (t ^ 2 - 4 * d) = s at h0 hs hs0
  have h1 : (max (-((t - s) / 2)) 0) ^ 2 = 0 := by
    linarith [sq_nonneg (max (-((t - s) / 2)) 0), sq_nonneg (max (-((t + s) / 2)) 0)]
  have h3 : max (-((t - s) / 2)) 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
  have h4 := le_max_left (-((t - s) / 2)) 0
  have h2 : s ≤ t := by linarith
  refine ⟨by linarith, ?_⟩
  have h5 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 h2 2
  linarith

private lemma quad_nonneg {m n o : ℝ} (ht : 0 ≤ m + o) (hd : 0 ≤ m * o - n * n) (a b : ℝ) :
    0 ≤ m * a ^ 2 + 2 * n * (a * b) + o * b ^ 2 := by
  have key : (m + o) * (m * a ^ 2 + 2 * n * (a * b) + o * b ^ 2) =
      (m * a + n * b) ^ 2 + (n * a + o * b) ^ 2 + (m * o - n * n) * (a ^ 2 + b ^ 2) := by ring
  rcases ht.eq_or_lt with h | h
  · have hx : m = -o := by linarith
    subst hx
    have ho : o = 0 := by nlinarith [sq_nonneg o, sq_nonneg n]
    have hn : n = 0 := by nlinarith [sq_nonneg o, sq_nonneg n]
    subst ho; subst hn; simp
  · refine nonneg_of_mul_nonneg_right ?_ h
    rw [key]; positivity

private lemma psd_of_neg_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hSA : IsSelfAdjointEndom B) (p : S2) (h0 : negPartNormSq B p = 0)
    (v : TangentSpace (𝓡 2) p) : 0 ≤ inner ℝ (B p v) v := by
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := RH.orthoBasisAt p
  set M := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have htr : (endomInChart B p (extChartAt (𝓡 2) p p)).trace = M.trace := by
    rw [RH.endomInChart_trace_eq B p hy, RH.trace_endom_congr B hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdet : (endomInChart B p (extChartAt (𝓡 2) p p)).det = M.det := by
    rw [RH.endomInChart_det_eq B p hy, RH.det_endom_congr B hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hMe : ∀ i j, M i j = inner ℝ (ob i) (B p (ob j)) := RH.orthoMatrix_entry_eq (B p)
  have hMs : M 1 0 = M 0 1 := by
    rw [hMe, hMe]
    exact ((hSA p (ob 0) (ob 1)).symm.trans (real_inner_comm _ _)).symm
  unfold negPartNormSq at h0
  simp only [htr, hdet] at h0
  set t := M.trace with ht
  set d := M.det with hd
  have ht' : t = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hd' : d = M 0 0 * M 1 1 - M 0 1 * M 0 1 := by rw [hd, Matrix.det_fin_two, hMs]
  have hdisc : 0 ≤ t ^ 2 - 4 * d := by
    rw [ht', hd']; nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1)]
  have htd : 0 ≤ t ∧ 0 ≤ d := negF_zero hdisc h0
  have hexp : inner ℝ (B p v) v = M 0 0 * (ob.repr v 0) ^ 2 +
      2 * M 0 1 * (ob.repr v 0 * ob.repr v 1) + M 1 1 * (ob.repr v 1) ^ 2 := by
    have hv := ob.sum_repr v
    rw [Fin.sum_univ_two] at hv
    set a := ob.repr v 0
    set b := ob.repr v 1
    rw [← hv, map_add, map_smul, map_smul]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have e : ∀ i j, inner ℝ (B p (ob j)) (ob i) = M i j := fun i j => by
      rw [hMe]; exact real_inner_comm _ _
    rw [e 0 0, e 1 0, e 0 1, e 1 1, hMs]
    ring
  rw [hexp]
  set a := ob.repr v 0
  set b := ob.repr v 1
  exact quad_nonneg (ht' ▸ htd.1) (hd' ▸ htd.2) a b

private theorem h4_main : OMA.R_mo_283568_R1_H4_R1.H4 := by
  intro _ _ K F B B' A _ _ hBi hA hC2 hSA hU hD hres
  have hKg : ∀ p : S2, gaussCurvature p = (endomInChart B p (extChartAt (𝓡 2) p p)).det :=
    fun p => (hBi.2.2.2.1 p).symm
  let G : ((p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) → S2 → ℝ := fun T p =>
    (((endomInChart T p (extChartAt (𝓡 2) p p)).det - gaussCurvature p) ^ 2 +
      codazziNormSq T p + negPartNormSq T p) * areaDensity p
  have hneg : ∀ (T : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2),
      negPartNormSq T p = negF (endomInChart T p (extChartAt (𝓡 2) p p)).trace
        (endomInChart T p (extChartAt (𝓡 2) p p)).det := fun _ _ => rfl
  have hGc : ∀ {T : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p},
      IsC2Endom T → Continuous (G T) := by
    intro T hT
    obtain ⟨htr, hdet⟩ := RH.continuous_trace_and_det_of_isC2 hT
    have hdB := (RH.continuous_trace_and_det_of_isC2 hBi.1).2
    simp only [G, hKg, hneg]
    exact ((((hdet.sub hdB).pow 2).add (continuous_codazziNormSq hT)).add
      (continuous_negF.comp (htr.prodMk hdet))).mul continuous_areaDensity
  have hcod0 : ∀ (T : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2),
      0 ≤ codazziNormSq T p := by
    intro T p
    rw [codazziNormSq_eq]
    unfold codQ
    have h := (quad_pos p (extChartAt (𝓡 2) p p) (codazziInChart T p 0 0 1 (extChartAt (𝓡 2) p p))
      (codazziInChart T p 1 0 1 (extChartAt (𝓡 2) p p))).1
    exact div_nonneg (by linarith) (metricInChart_det_pos p _).le
  have hneg0 : ∀ (T : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2),
      0 ≤ negPartNormSq T p := by
    intro T p; rw [hneg]; unfold negF; positivity
  have hG0 : ∀ T p, 0 ≤ G T p := fun T p =>
    mul_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (hcod0 T p)) (hneg0 T p)) (areaDensity_pos p).le
  -- convergence of the entries at each chart centre
  have hent : ∀ (p : S2) (y : E2) (k j : Fin 2),
      Tendsto (fun n => endomInChart (polyShapeOp (A n)) p y k j) atTop
        (𝓝 (endomInChart B' p y k j)) := by
    intro p y k j
    let q : S2 := (extChartAt (𝓡 2) p).symm y
    let u : TangentSpace (𝓡 2) q := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y (basisVec2 j)
    have h2 : Tendsto (fun n => polyShapeOp (A n) q u) atTop (𝓝 (B' q u)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hb : Tendsto (fun n => ‖polyShapeOp (A n) q - B' q‖ * ‖u‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ‖polyShapeOp (A n) q - B' q‖) atTop (𝓝 0) := by
          refine Metric.tendsto_atTop.mpr fun ε hε => ?_
          obtain ⟨N, hN⟩ := hU ε hε
          refine ⟨N, fun n hn => ?_⟩
          have h0 := hN n hn q
          rw [Real.dist_eq, sub_zero]
          exact (abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)).trans_lt h0
        simpa using h1.mul_const ‖u‖
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
      exact (polyShapeOp (A n) q - B' q).le_opNorm u
    have h3 := ((mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) q).continuous.tendsto (B' q u)).comp h2
    have h4 : Continuous (fun w : E2 => w k) := by fun_prop
    exact (h4.tendsto _).comp h3
  have hcodT : ∀ (p : S2) (k i j : Fin 2),
      Tendsto (fun n => codazziInChart (polyShapeOp (A n)) p k i j (extChartAt (𝓡 2) p p)) atTop
        (𝓝 (codazziInChart B' p k i j (extChartAt (𝓡 2) p p))) := by
    intro p k i j
    have hcov : ∀ a b c : Fin 2,
        Tendsto (fun n => covDerivEndomInChart (polyShapeOp (A n)) p a b c (extChartAt (𝓡 2) p p))
          atTop (𝓝 (covDerivEndomInChart B' p a b c (extChartAt (𝓡 2) p p))) := by
      intro a b c
      unfold covDerivEndomInChart
      refine ((hD p a c b).add ?_).sub ?_
      · exact tendsto_finsetSum _ fun l _ => (hent p _ _ _).const_mul _
      · exact tendsto_finsetSum _ fun l _ => (hent p _ _ _).const_mul _
    exact (hcov k i j).sub (hcov k j i)
  have hlim : ∀ p, Tendsto (fun n => G (polyShapeOp (A n)) p) atTop (𝓝 (G B' p)) := by
    intro p
    have hdet : Tendsto (fun n => (endomInChart (polyShapeOp (A n)) p (extChartAt (𝓡 2) p p)).det)
        atTop (𝓝 (endomInChart B' p (extChartAt (𝓡 2) p p)).det) := by
      simp_rw [Matrix.det_fin_two]
      exact ((hent p _ 0 0).mul (hent p _ 1 1)).sub ((hent p _ 0 1).mul (hent p _ 1 0))
    have htr : Tendsto (fun n => (endomInChart (polyShapeOp (A n)) p (extChartAt (𝓡 2) p p)).trace)
        atTop (𝓝 (endomInChart B' p (extChartAt (𝓡 2) p p)).trace) := by
      simp_rw [Matrix.trace_fin_two]
      exact (hent p _ 0 0).add (hent p _ 1 1)
    have hc : Tendsto (fun n => codazziNormSq (polyShapeOp (A n)) p) atTop
        (𝓝 (codazziNormSq B' p)) := by
      simp_rw [codazziNormSq_eq]
      unfold codQ
      refine Tendsto.div_const (Tendsto.const_mul _ ?_) _
      exact ((((hcodT p 0 0 1).pow 2).const_mul _).add
        (((hcodT p 0 0 1).mul (hcodT p 1 0 1)).const_mul _)).add (((hcodT p 1 0 1).pow 2).const_mul _)
    have hn : Tendsto (fun n => negPartNormSq (polyShapeOp (A n)) p) atTop
        (𝓝 (negPartNormSq B' p)) :=
      tendsto_negF htr hdet
    exact ((((hdet.sub_const _).pow 2).add hc).add hn).mul_const _
  have hzero := fatou_zero ((volume : Measure E3).toSphere)
    (fun n => hGc (isC2_polyShapeOp (A n))) (hGc hC2) (fun n p => hG0 _ p) hlim hres
  have hparts : ∀ p : S2, ((endomInChart B' p (extChartAt (𝓡 2) p p)).det - gaussCurvature p) ^ 2 = 0 ∧
      codazziNormSq B' p = 0 ∧ negPartNormSq B' p = 0 := by
    intro p
    have h := (mul_eq_zero.mp (hzero p)).resolve_right (areaDensity_pos p).ne'
    have h1 := sq_nonneg ((endomInChart B' p (extChartAt (𝓡 2) p p)).det - gaussCurvature p)
    have h2 := hcod0 B' p
    have h3 := hneg0 B' p
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨hC2, hSA, fun p v => psd_of_neg_zero hSA p (hparts p).2.2 v, fun p => ?_, ?_⟩
  · exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp (hparts p).1)
  · intro p k i j
    have h := (hparts p).2.1
    rw [codazziNormSq_eq] at h
    unfold codQ at h
    have h1 := (div_eq_zero_iff.mp h).resolve_right (metricInChart_det_pos p _).ne'
    have h2 := (quad_pos p (extChartAt (𝓡 2) p p) _ _).2 ((mul_eq_zero.mp h1).resolve_left two_ne_zero)
    have h3 : ∀ k, codazziInChart B' p k 0 1 (extChartAt (𝓡 2) p p) = 0 := by
      intro k; fin_cases k
      · exact h2.1
      · exact h2.2
    fin_cases i <;> fin_cases j
    · exact codazzi_diag _ _ _ _ _
    · exact h3 k
    · exact (codazzi_anti _ _ _ _).trans (by rw [h3 k, neg_zero])
    · exact codazzi_diag _ _ _ _ _

end OMA.P_mo_283568_R1_H4_R1_H4

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1.H4 := OMA.P_mo_283568_R1_H4_R1_H4.h4_main
