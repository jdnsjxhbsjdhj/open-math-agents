import OMAStatements.S_mo_235414

open OMA.S_mo_235414

theorem OMA.solution : type_of% @OMA.S_mo_235414.main := by
  intro R U V W _ _ _ _ _ _ _ A B
  refine ⟨{
    toFun := fun x => x.val.2
    invFun := fun v => ⟨(A.symm (-B v), v), by
      change A (A.symm (-B v)) + B v = 0
      simp⟩
    left_inv := ?_
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }⟩
  intro x
  have hx : A x.val.1 + B x.val.2 = 0 := x.property
  apply Subtype.ext
  apply Prod.ext
  · exact A.injective ((A.apply_symm_apply _).trans (eq_neg_of_add_eq_zero_left hx).symm)
  · rfl
