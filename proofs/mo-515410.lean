import OMAStatements.S_mo_515410

theorem OMA.solution : type_of% @OMA.S_mo_515410.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp v hv h m
    have hp' : (p : ℚ) ≠ 0 := by positivity
    induction m with
    | zero => simpa using hv
    | succ m ih =>
      apply mul_left_cancel₀ hp'
      rw [h,ih,pow_succ]
      field_simp
  · intro M _ p π x hx h m
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ' p, pow_mul,h,ih]
  · intro p _ R _ _ a b m
    exact add_pow_expChar_pow a b p m
  · intro p hp a b
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [add_pow_expChar _ _ p]
    ring
