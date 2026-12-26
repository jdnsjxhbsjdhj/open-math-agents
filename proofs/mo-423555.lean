import OMAStatements.S_mo_423555

theorem OMA.solution : type_of% @OMA.S_mo_423555.main := by
  refine ⟨?_,?_,?_⟩
  · intro f g df dg z hf hg hz he
    refine ⟨by field_simp <;> ring,fun n => ⟨hf.pow n,?_⟩⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ]
      field_simp
      <;> ring
  · rintro (_|a) ha T
    · omega
    have hd : HasDerivAt (fun w : ℂ => 1+w) 1 T := (hasDerivAt_id' _).const_add _
    refine ⟨?_,?_,?_⟩
    · simpa using (hd.pow (a+1)).sub_const 1
    · rw [Nat.succ_sub_one, pow_succ]
      ring
    · intro z hz
      rw [Nat.succ_sub_one, show 1 + (z-1) = z by ring, pow_succ]
      ring
  · intro R _ f g
    constructor
    · rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    · rw [PowerSeries.derivative_one, mul_zero]
