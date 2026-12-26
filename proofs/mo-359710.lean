import OMAStatements.S_mo_359710

theorem OMA.solution : type_of% @OMA.S_mo_359710.main := by
  intro K U V _ _ _ _ _ B d s i skew sec complex adj
  constructor
  · intro x y hx hy f g
    rw [map_add B, LinearMap.add_apply, adj, map_add d, hy, complex, zero_add, map_zero,
      add_zero, map_add, skew x (i g), adj, hx, map_zero, neg_zero, add_zero]
  · intro x
    constructor
    · intro h
      refine ⟨(B x).comp s, B.injective ?_⟩
      ext y
      rw [adj, LinearMap.comp_apply]
      have e := h (y - s (d y)) (by rw [map_sub, sec, sub_self])
      exact (sub_eq_zero.mp (by rw [← map_sub]; exact e)).symm
    · rintro ⟨f, rfl⟩ y hy
      rw [adj, hy, map_zero]
