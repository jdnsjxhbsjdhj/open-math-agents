import OMAReductions.R_Erdos203_erdos_203_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R1_H1_R1.H2 := by
  intro p g N _ hN h
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at h
  have hg : IsOfFinOrder (g : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, h⟩
  refine ⟨orderOf (g : ZMod p), hg.orderOf_pos, orderOf_dvd_of_pow_eq_one h, ?_⟩
  intro u v
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  exact hg.pow_eq_pow_iff_modEq
