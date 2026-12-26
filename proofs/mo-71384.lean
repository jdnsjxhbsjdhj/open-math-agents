import OMAStatements.S_mo_71384

/-!
Source: https://mathoverflow.net/questions/71384
Credit: @Kay0k1

For C₂ with trivial Weyl action and both orbit groups ℤ, restriction by m permits a Mackey transfer exactly when m divides 2. The transfer is then unique. This is the coefficient-level obstruction, with no realization of non-ordinary theories.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_71384.main := by
  intro m
  constructor
  · rintro ⟨t,h,_⟩
    exact ⟨t 1, by simpa using (h 1).symm⟩
  · rintro ⟨k,hk⟩
    have hm : m ≠ 0 := by rintro rfl; norm_num at hk
    let t : ℤ →+ ℤ := { toFun := fun x => k*x, map_zero' := mul_zero _, map_add' := mul_add k }
    have ht (b : ℤ) : m*t b = b+b := by
      change m*(k*b) = b+b
      rw [← mul_assoc, ← hk, two_mul]
    exact ⟨t, ht, fun u hu => AddMonoidHom.ext fun b => mul_left_cancel₀ hm ((hu b).trans (ht b).symm)⟩
