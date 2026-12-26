import OMAStatements.S_mo_352895

theorem OMA.solution : type_of% @OMA.S_mo_352895.main := by
  intro M _ t01 t12 t02
  constructor
  · intro h
    ext x
    have hx := h 0 0 0 0 0 x
    simpa [sub_eq_zero] using hx
  · intro h a b c d e f
    have hf : t01 (t12 f) = t02 f := DFunLike.congr_fun h f
    rw [map_add, map_sub, hf]
    abel
