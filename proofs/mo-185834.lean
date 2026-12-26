import OMAStatements.S_mo_185834

-- MathOverflow 185834, the comment. Graded commutativity with x = y = β of odd degree n gives
-- β² = (-1)^{n²} β² = -β², so 2β² = 0; β² is a unit, hence 2 = 0 in A.
theorem OMA.solution : type_of% @OMA.S_mo_185834.main := fun A _ _ _ h n b o m u a => by
  have := h n n b b m m
  simp_all [Odd.neg_one_pow, eq_neg_iff_add_eq_zero, ← two_mul, IsUnit.mul_left_eq_zero]
