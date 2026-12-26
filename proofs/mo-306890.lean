import OMAStatements.S_mo_306890
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

open InnerProductSpace
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_306890.main := by
  intro E H Y _ _ _ _ _ _ _ J Λ N P one dense killΛ killN left right g
  let F := g.comp N
  let f := (toDual ℝ H).symm F
  have rep : toDual ℝ H f = F := (toDual ℝ H).apply_symm_apply _
  have eval (x : H) : ⟪f, x⟫ = g (N x) := by
    rw [← toDual_apply_apply, rep]
    rfl
  have mean : ⟪f, J one⟫ = 0 := by rw [eval, killN, map_zero]
  have sol (hg : g one = 0) (v : E) : ⟪f, Λ v⟫ = g v := by
    obtain ⟨c, hc⟩ := left v
    rw [eval, hc, map_sub, map_smul, hg, smul_zero, sub_zero]
  have unique (y : H) (hy : ⟪y, J one⟫ = 0) (hs : ∀ v, ⟪y, Λ v⟫ = g v) :
      y = f := by
    apply (toDual ℝ H).injective
    ext x
    rw [toDual_apply_apply, toDual_apply_apply, eval]
    obtain ⟨c, hc⟩ := right x
    rw [← hs, hc, inner_sub_right, real_inner_smul_right, hy, mul_zero, sub_zero]
  refine ⟨⟨fun hg => ⟨f, sol hg⟩, ?_⟩, ?_⟩
  · rintro ⟨y, hy⟩
    rw [← hy, killΛ, inner_zero_right]
  · intro hg
    refine ⟨⟨f, ⟨mean, sol hg⟩, fun y hy => unique y hy.1 hy.2⟩, ?_⟩
    intro y hy hs
    have ey := unique y hy hs
    have eq : ‖y‖ = ‖g.comp N‖ := by
      rw [ey]
      exact (toDual ℝ H).symm.norm_map F
    have est : ‖y‖ ≤ ‖g‖ * ‖N‖ := eq.le.trans (g.opNorm_comp_le N)
    refine ⟨eq, est, (P.le_opNorm y).trans (mul_le_mul_of_nonneg_left est (norm_nonneg _)), ?_⟩
    intro lap tr normal ibp
    rw [← hs tr]
    refine dense.induction_on (p := fun x => ⟪P x, lap⟫ = ⟪x, normal⟫ - ⟪x, Λ tr⟫)
      y ?_ ibp
    exact isClosed_eq (P.continuous.inner continuous_const)
      ((continuous_id.inner continuous_const).sub (continuous_id.inner continuous_const))
