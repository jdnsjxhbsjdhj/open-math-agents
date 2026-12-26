import OMAStatements.S_mo_342345

open OMA.S_mo_342345

-- Kernel on M of the c-exponent map to ZMod (n*m); one simp computes the image of s ^ j.
theorem OMA.solution : type_of% @OMA.S_mo_342345.main := by
  classical
  intro V L c n m hn hm g M s hs
  have : NeZero (n * m) := ⟨by positivity⟩
  let F : GraphGroup L →* Multiplicative (ZMod (n * m)) :=
    PresentedGroup.toGroup (f := fun v => .ofAdd (if v = c then 1 else 0)) (by rintro _ ⟨v, w, _, rfl⟩; simp)
  refine ⟨(F.comp M.subtype).ker, inferInstance, inferInstance, fun j => ?_⟩
  simp [hs, F, mul_inv_cancel_comm, ← ofAdd_zsmul, ← ofAdd_nsmul]
  rw [← Int.cast_natCast n, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul, mul_comm j, mul_dvd_mul_iff_left (by omega)]
