import OMAStatements.S_mo_277368

open OMA.S_mo_277368

theorem OMA.solution : type_of% @OMA.S_mo_277368.main := by
  intro C _ T t s x y hx hy det
  refine ⟨fun n => x + n • y, ?_, ?_⟩
  · intro m n h
    have ht := congrArg t h
    have hs := congrArg s h
    simp only [map_add, map_zsmul, smul_eq_mul] at ht hs
    apply mul_right_cancel₀ (sub_ne_zero.mpr det)
    linear_combination t x * hs - s x * ht
  · intro n
    refine ⟨T.add_mem hx (T.zsmul_mem hy n), ?_⟩
    by_contra! h
    simp only [map_add, map_zsmul, smul_eq_mul] at h
    apply det
    linear_combination s y * h.1 - t y * h.2
