import OMAStatements.S_mo_194314

open OMA.S_mo_194314

theorem OMA.solution : type_of% @OMA.S_mo_194314.main := by
  intro R inst x y hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    apply sub_eq_zero.mp
    apply hx
    rw [mul_sub]
    exact sub_eq_zero.mpr (congrArg Prod.snd h)
  · intro a b
    constructor
    · intro h
      obtain ⟨t,rfl⟩ := hy b ⟨-a, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)⟩
      refine ⟨t,sub_eq_zero.mp (hx _ ?_),rfl⟩
      linear_combination h
    · rintro ⟨t,rfl,rfl⟩
      ring
  · intro z
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    constructor <;> rintro ⟨a,b,h⟩ <;> exact ⟨a,b,by simpa [mul_comm, eq_comm] using h⟩
