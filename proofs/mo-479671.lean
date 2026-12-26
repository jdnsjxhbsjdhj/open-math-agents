import OMAStatements.S_mo_479671

theorem OMA.solution : type_of% @OMA.S_mo_479671.main := by
  intro k A B _ _ _ _ _ ρ D E b
  constructor
  · exact forall₂_congr fun x y => by simp [OMA.S_mo_479671.product]
  · refine forall_congr' fun x => ?_
    simp only [OMA.S_mo_479671.product, Prod.mk.injEq, one_mul, mul_one, true_and]
    rw [sub_eq_sub_iff_add_eq_add, add_comm (E x), add_comm (b * ρ x), eq_comm]
