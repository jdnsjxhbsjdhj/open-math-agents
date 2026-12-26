import OMAStatements.S_mo_275821
import Mathlib

section
open OMA.S_mo_275821 intervalIntegral

lemma sol_deriv (μ₁ μ₂ c x : ℝ) : deriv (sol1 μ₁ μ₂ c) x = μ₁⁻¹ * (transA μ₁ μ₂ c - x) ∧
    deriv (sol2 μ₁ μ₂ c) x = μ₂⁻¹ * (transA μ₁ μ₂ c - x) :=
  ⟨((((hasDerivAt_pow 2 x).fun_neg.div_const 2).fun_add ((hasDerivAt_id' x).const_mul _)).div_const
      μ₁).deriv.trans (by ring),
    (((((hasDerivAt_pow 2 (x - 1)).fun_neg.div_const 2).fun_add
      ((hasDerivAt_id' _).const_mul _)).div_const μ₂).comp_sub_const x 1).deriv.trans (by ring)⟩

theorem OMA.solution : type_of% @OMA.S_mo_275821.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Coercivity and continuity bounds
    intro μ₁ μ₂ E₁ E₂ _ _ _ _
    constructor <;>
      nlinarith [min_le_left μ₁ μ₂, min_le_right μ₁ μ₂, le_max_left μ₁ μ₂, le_max_right μ₁ μ₂]
  · -- (2) Uniqueness of weak solution
    intro V _ a l hsub hdef u₁ u₂ hu1 hu2
    exact sub_eq_zero.1 (hdef _ (by simp [hsub, hu1, hu2]))
  · -- (3) Exact 1D Poisson transmission solution
    intro μ₁ μ₂ c h1 h2 hc0 hc1
    have hA : transA μ₁ μ₂ c * _ = _ := div_mul_cancel₀ _ (by nlinarith)
    refine ⟨by simp [sol1], by simp [sol2], ?_, by simp +contextual [sol_deriv, h1.ne', h2.ne']⟩
    rw [sol1, sol2, div_eq_div_iff h1.ne' h2.ne']
    linear_combination hA
  · -- (4) Weak formulation identity via integration by parts on [0, 1]
    intro μ₁ μ₂ c v v' h1 h2 hc0 hc1 hv0 hv1 hdv _ hcv'
    simp [sol_deriv, mul_assoc, h1.ne', h2.ne']
    rw [integral_add_adjacent_intervals, integral_mul_deriv_eq_deriv_mul
      (fun x _ => (hasDerivAt_id' x).const_sub _) (fun x hx => hdv x (by simpa using hx))
      intervalIntegrable_const (hcv'.intervalIntegrable_of_Icc zero_le_one)]
    · simp [hv0, hv1]
    all_goals
      exact ((continuous_sub_left _).continuousOn.mul hcv').mono
        (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) |>.intervalIntegrable

end
