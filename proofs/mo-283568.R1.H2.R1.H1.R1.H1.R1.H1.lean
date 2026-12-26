import OMAReductions.R_mo_283568_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.S_mo_283568 Bundle
open scoped Bundle ContDiff Manifold Matrix

private lemma chart_target (p : S2) : (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p)

private lemma chart_right_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy

private lemma chart_left_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy

private lemma basis_expansion (v : E2) : (∑ i : Fin 2, v i • basisVec2 i) = v := by
  simpa [basisVec2] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v

section Metric

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma metric_symm (p : S2) (i j : Fin 2) (y : E2) :
    metricInChart p y i j = metricInChart p y j i := by
  simp only [metricInChart, Matrix.of_apply]
  exact real_inner_comm _ _

private lemma metric_det_ne_zero (p : S2) (y : E2) : (metricInChart p y).det ≠ 0 := by
  let e := extChartAt (𝓡 2) p
  let d : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  have hd : Function.Injective d := by
    apply Function.LeftInverse.injective (g := mfderiv (𝓡 2) (𝓡 2) e (e.symm y))
    intro v
    exact DFunLike.congr_fun (chart_right_deriv p y) v
  change (Matrix.gram ℝ (fun i => d (basisVec2 i))).det ≠ 0
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
  have h : LinearIndependent ℝ basisVec2 := by
    have heq : (⇑(EuclideanSpace.basisFun (Fin 2) ℝ) : Fin 2 → E2) = basisVec2 :=
      funext (EuclideanSpace.basisFun_apply (Fin 2) ℝ)
    rw [← heq]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  exact h.map' d.toLinearMap (LinearMap.ker_eq_bot.mpr hd)

set_option maxHeartbeats 1000000 in
private lemma metric_smooth
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (i j : Fin 2) : ContDiff ℝ ∞ (fun y => metricInChart p y i j) := by
  let e := extChartAt (𝓡 2) p
  have he : ContMDiff (𝓡 2) (𝓡 2) ∞ e.symm := by
    rw [← contMDiffOn_univ, ← chart_target p]
    exact contMDiffOn_extChartAt_symm p
  have hd : ContMDiff (𝓡 2).tangent (𝓡 2).tangent ∞
      (tangentMap (𝓡 2) (𝓡 2) (e.symm : E2 → S2)) :=
    he.contMDiff_tangentMap (by simp)
  have hv (k : Fin 2) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y => (⟨e.symm y, mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 k)⟩ :
        TangentBundle (𝓡 2) S2)) := by
    have hsection : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y : E2 => (⟨y, basisVec2 k⟩ : TangentBundle (𝓡 2) E2)) := by
      intro x
      apply (Bundle.contMDiffAt_section (IB := 𝓡 2) (F := E2)
        (E := TangentSpace (𝓡 2) (M := E2)) (n := ∞)
        (s := fun y : E2 => (basisVec2 k : TangentSpace (𝓡 2) y)) x).2
      simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const
    exact (hd.comp hsection).congr fun _ => rfl
  have hinner := ContMDiff.inner_bundle (IB := 𝓡 2) (F := E2)
    (E := TangentSpace (𝓡 2) (M := S2)) (hv i) (hv j)
  exact hinner.contDiff

private lemma christoffel_c2 (p : S2)
    (hg : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun y => metricInChart p y i j))
    (k i j : Fin 2) : ContDiff ℝ 2 (christoffelInChart p k i j) := by
  have hdet : ContDiff ℝ ∞ (fun y => (metricInChart p y).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hadj (r c : Fin 2) :
      ContDiff ℝ ∞ (fun y => (metricInChart p y).adjugate r c) := by
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.adjugate_fin_two, hg, ContDiff.neg]
  have hinv (r c : Fin 2) : ContDiff ℝ 2 (fun y => invMetricInChart p y r c) := by
    simp only [invMetricInChart, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
      smul_eq_mul]
    exact ((hdet.inv (metric_det_ne_zero p)).mul (hadj r c)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hpartial (r c l : Fin 2) :
      ContDiff ℝ 2 (fun y => partialDeriv2 (fun z => metricInChart p z r c) l y) := by
    have h3 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (fun z => metricInChart p z r c) :=
      (hg r c).of_le (by
        change (↑(2 : ℕ∞) : WithTop ℕ∞) + ↑(1 : ℕ∞) ≤ ↑(⊤ : ℕ∞)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top)
    exact (contDiff_succ_iff_fderiv_apply.mp h3).2.2 (basisVec2 l)
  unfold christoffelInChart
  simp only [Fin.sum_univ_two]
  exact contDiff_const.mul
    (((hinv k 0).mul (((hpartial j 0 i).add (hpartial i 0 j)).sub (hpartial i j 0))).add
      ((hinv k 1).mul (((hpartial j 1 i).add (hpartial i 1 j)).sub (hpartial i j 1))))

private lemma sff_entry
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) (y : E2) (i j : Fin 2) :
    let e := extChartAt (𝓡 2) p
    let d := mfderiv (𝓡 2) (𝓡 2) e.symm y
    (metricInChart p y * endomInChart B p y) i j =
      inner ℝ (d (basisVec2 i)) (B (e.symm y) (d (basisVec2 j))) := by
  let e := extChartAt (𝓡 2) p
  let d : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let v := B (e.symm y) (d (basisVec2 j))
  let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
  change (∑ l : Fin 2, inner ℝ (d (basisVec2 i)) (d (basisVec2 l)) * w l) =
    inner ℝ (d (basisVec2 i)) v
  calc
    _ = inner ℝ (d (basisVec2 i)) (d (∑ l : Fin 2, w l • basisVec2 l)) := by
      rw [map_sum, inner_sum]
      simp only [map_smul, real_inner_smul_right, mul_comm]
    _ = inner ℝ (d (basisVec2 i)) (d w) := by rw [basis_expansion]
    _ = _ := congrArg (inner ℝ (d (basisVec2 i)))
      (DFunLike.congr_fun (chart_left_deriv p y) v)

private lemma sff_symm
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hB : IsSelfAdjointEndom B) (p : S2) (y : E2) (i j : Fin 2) :
    (metricInChart p y * endomInChart B p y) i j =
      (metricInChart p y * endomInChart B p y) j i := by
  rw [sff_entry, sff_entry, ← hB, real_inner_comm]

private noncomputable def metricPartial (p : S2) (y : E2) (j i k : Fin 2) : ℝ :=
  partialDeriv2 (fun z => metricInChart p z i k) j y

private lemma metricPartial_symm (p : S2) (y : E2) (j i k : Fin 2) :
    metricPartial p y j i k = metricPartial p y j k i := by
  unfold metricPartial
  rw [show (fun z => metricInChart p z i k) = (fun z => metricInChart p z k i) from
    funext (metric_symm p i k)]

private noncomputable def loweredChristoffel (p : S2) (y : E2) (j : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k => (1 / 2) *
    (metricPartial p y k j i + metricPartial p y j k i - metricPartial p y i k j)

private lemma christoffel_lower (p : S2) (y : E2) (j : Fin 2) :
    metricInChart p y * (Matrix.of fun i k => christoffelInChart p i k j y) =
      loweredChristoffel p y j := by
  have h : (Matrix.of fun i k => christoffelInChart p i k j y) =
      (metricInChart p y)⁻¹ * loweredChristoffel p y j := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, christoffelInChart, invMetricInChart,
      loweredChristoffel, metricPartial, Finset.mul_sum]
    congr 1
    ext l
    ring
  rw [h, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p y))]

private lemma gram_tangent_entry (p : S2) (y : E2) (j i k : Fin 2) :
    metricPartial p y j i k =
      (∑ l : Fin 2, christoffelInChart p l i j y * metricInChart p y l k) +
        (∑ l : Fin 2, metricInChart p y i l * christoffelInChart p l k j y) := by
  have h (r c : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M r c)
    (christoffel_lower p y j)
  simp only [Matrix.mul_apply, Matrix.of_apply] at h
  have heq : (∑ l : Fin 2, christoffelInChart p l i j y * metricInChart p y l k) =
      ∑ l : Fin 2, metricInChart p y k l * christoffelInChart p l i j y := by
    apply Finset.sum_congr rfl
    intro l _
    rw [metric_symm p l k, mul_comm]
  rw [heq, h k i, h i k]
  simp only [loweredChristoffel, Matrix.of_apply]
  rw [metricPartial_symm p y j k i, metricPartial_symm p y i j k,
    metricPartial_symm p y k j i]
  ring

end Metric

private lemma sum_three (f : Fin 3 → ℝ) :
    ∑ k, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

end OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.S_mo_283568 OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro _ _ B hB p
  dsimp only
  have hg := metric_smooth p
  have hgc (i j : Fin 2) : ContDiff ℝ 2 (fun y => metricInChart p y i j) :=
    (hg i j).of_le (WithTop.coe_le_coe.mpr le_top)
  have hb (i j : Fin 2) : ContDiff ℝ 2 (fun y => endomInChart B p y i j) := by
    rw [← contDiffOn_univ, ← chart_target p]
    exact hB.1 p i j
  have hs (i j : Fin 2) : ContDiff ℝ 2
      (fun y => (metricInChart p y * endomInChart B p y) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hgc i 0).mul (hb 0 j)).add ((hgc i 1).mul (hb 1 j))
  refine ⟨?_, ?_, fun y => sff_symm B hB.2.1 p y 0 1, ?_⟩
  · intro j r c
    fin_cases r <;> fin_cases c <;> first
      | exact christoffel_c2 p hg _ _ _
      | exact hb _ _
      | exact (hs _ _).neg
      | exact contDiff_const
  · intro r c
    fin_cases r <;> fin_cases c <;> first
      | exact hgc _ _
      | exact contDiff_const
  · intro j y
    have h (i k : Fin 2) := gram_tangent_entry p y j i k
    simp only [Fin.sum_univ_two] at h
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        sum_three, mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero] <;>
      try exact h _ _
    all_goals
      simp only [partialDeriv2, fderiv_const_apply, zero_apply,
        Fin.sum_univ_two, metric_symm p 1 0 y] <;> ring
