import OMAStatements.S_mo_310500

open OMA.S_mo_310500

theorem OMA.solution : type_of% @OMA.S_mo_310500.main := by
  intro n E _ _ W U hW
  constructor
  · intro k f hf
    induction k with
    | zero => exact hf
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (ih j)
  · intro k v i
    induction k generalizing i with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      unfold twist scal
      calc
        _ ≤ ∑ j, ‖(W i j : ℂ) • U i j ((twist W U)^[k] v j)‖ :=
          norm_sum_le _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_smul, (U i j).norm_map, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (hW i j)]
          exact mul_le_mul_of_nonneg_left (ih j) (hW i j)
