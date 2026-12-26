import OMAStatements.S_mo_443083
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

open MeasureTheory Matrix OMA.S_mo_443083
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_443083.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A ι _ _ _ _ y μ σ
    have hc : ContDiff ℝ 2 (NormedSpace.exp : A → A) :=
      contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
    have inv : NormedSpace.exp (-y) * NormedSpace.exp y = 1 := by
      have hn (v : A) : v ∈ Metric.eball (0:A) (NormedSpace.expSeries ℝ A).radius := by
        rw [NormedSpace.expSeries_radius_eq_top]
        exact edist_lt_top _ _
      rw [← NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl y).neg_left
        (hn (-y)) (hn y), neg_add_cancel, NormedSpace.exp_zero]
    have first (v : A) : rightD y v * NormedSpace.exp y = D y v := by
      rw [rightD, mul_assoc, inv, mul_one]
    have second (v : A) : rightH y v * NormedSpace.exp y = H y v := by
      rw [rightH, mul_assoc, inv, mul_one]
    refine ⟨hc, ?_, first, ?_⟩
    · intro v
      have hd : ContDiff ℝ 1 (D : A → A →L[ℝ] A) := hc.fderiv_right (by norm_num)
      have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
        apply (hasDerivAt_const_add_iff (f := fun t : ℝ => t • v) y).mpr
        simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
      have he := ((hd.differentiable one_ne_zero) (y + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
      simpa only [Function.comp_apply, zero_smul, add_zero, map_zero, zero_add, H] using
        he.clm_apply (hasDerivAt_const (0:ℝ) v)
    · rw [add_mul, first, smul_mul_assoc, Finset.sum_mul]
      simp_rw [second]
  · intro ι _ X T S h ht
    subst T
    simp only [transpose_zero, zero_mul, mul_zero, add_zero, zero_add] at h
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    simpa using congrArg Matrix.trace h
  · intro Ω E ι _ _ _ _ μ m b I Y ν hi hy ht h s hs
    have eq (ω : Ω) : (∫ t, ‖Y ω t‖^2 ∂ν) =
        ∑ i, ∫ t, ⟪b i, Y ω t⟫^2 ∂ν := by
      simp_rw [← b.sum_sq_inner_right]
      exact integral_finsetSum _ fun i _ => hy ω i
    simp_rw [eq]
    rw [integral_finsetSum _ (fun i _ => (ht i).integrableOn)]
    simp_rw [← h s hs]
    rw [← integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
    simp_rw [b.sum_sq_inner_right]
