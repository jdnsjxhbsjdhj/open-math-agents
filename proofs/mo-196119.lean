import OMAStatements.S_mo_196119

open OMA.S_mo_196119

theorem OMA.solution : type_of% @OMA.S_mo_196119.main := by
  intro R inst d H B I K dd hh dh bi ib db hb
  have sq : (d+H)*(d+H) = 0 := by
    rw [add_mul, mul_add, mul_add, dd, hh, zero_add, add_zero, dh]
  have tr : I*(d+H)*B = d+H+K := by
    have e : d*B = B*K + B*d := sub_eq_iff_eq_add.mp db
    rw [mul_assoc, add_mul, e, hb, mul_add, mul_add, ← mul_assoc, ib,
      ← mul_assoc I B d, ib, ← mul_assoc I B H, ib]
    simp only [one_mul]
    abel
  refine ⟨sq,tr,?_,?_⟩
  · rw [← tr]
    calc
      _ = I*(d+H)*(B*I)*(d+H)*B := by simp only [mul_assoc]
      _ = 0 := by rw [bi, mul_one, mul_assoc I, sq, mul_zero, zero_mul]
  · intro X
    rw [← tr, mul_add I ((d+H)*X), add_mul (I * ((d+H)*X))]
    simp only [mul_assoc, show ∀ y : R, B*(I*y) = y from fun y => by rw [← mul_assoc, bi, one_mul]]
