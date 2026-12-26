import OMAStatements.S_mo_489418

-- Source: https://mathoverflow.net/questions/489418
-- Credit: @Kay0k1

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_489418.main := by
  intro K _ _ _ χ add ⟨a, ha⟩ w
  have e := Equiv.sum_comp (Equiv.addRight a) χ
  simp only [Equiv.coe_addRight, add, ← sum_mul] at e
  exact sum_comm.trans (sum_eq_zero fun x _ => sum_comm.trans (sum_eq_zero fun y _ => by
    rw [← mul_sum, show ∑ m : K, χ (m * (y⁻¹:Kˣ)) = ∑ m, χ m from Equiv.sum_comp (Equiv.mulRight₀ _ y⁻¹.ne_zero) χ, (mul_right_eq_self₀.1 e).resolve_left ha, mul_zero]))
