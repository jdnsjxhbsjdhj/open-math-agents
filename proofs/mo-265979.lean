import OMAStatements.S_mo_265979

-- Credit: @pankajarm

open OMA.S_mo_265979

theorem OMA.solution : type_of% @OMA.S_mo_265979.main := by
  intro V R _ _ _ A n i j
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    exact (Fintype.sum_unique (ι := PUnit) (fun _ => if i = j then (1 : R) else 0)).symm
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    change _ = ∑ q : Prefixes V n × V, walkWeight A n i q.2 q.1 * A q.2 j
    rw [Fintype.sum_prod_type]
