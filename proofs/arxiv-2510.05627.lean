import OMAStatements.S_arxiv_2510_05627
import Mathlib

open OMA.S_arxiv_2510_05627 Matrix Real Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05627.main := by
  refine ⟨fun _ _ _ _ _ _ _ hm hl hV => .congr_deriv (hV.sub (.const_mul _
      (.fun_sum fun i _ => (hm i).mul (hl i)))) (by rw [sum_add_distrib]; ring),
    fun _ _ _ _ _ _ _ hm hl hV => .congr_deriv (hV.add (.const_mul _
      (.fun_sum fun i _ => (hm i).mul (hl i)))) (by rw [sum_add_distrib]; ring),
    fun II _ => ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩, fun g hg => by
      have : (0 : ℝ) < g - 1 := sub_pos.2 (by exact_mod_cast hg)
      simp only [wpGradConst]
      rw [show π * |_| / 2 = π * (g - 1) by
        rw [abs_of_nonpos] <;> push_cast <;> linarith]
      exact ⟨rfl, by positivity⟩,
    fun _ _ _ b _ hab _ hV hbd => norm_image_sub_le_of_norm_deriv_le_segment'
      (hV · · |>.hasDerivWithinAt) (fun t ht => hbd t ⟨ht.1, ht.2.le⟩) b ⟨hab, le_rfl⟩⟩
  all_goals
    simp [traceless, frob, trace, mul_apply, div_le_iff₀]
    nlinarith [sq_nonneg (II 0 0 - II 1 1)]
