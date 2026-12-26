import OMAStatements.S_mo_199299

open OMA.S_mo_199299

theorem OMA.solution : type_of% @OMA.S_mo_199299.main := by
  intro q hq
  have hi : Function.Injective (diagonal q) := by
    intro a b hab
    obtain ⟨i, hi⟩ := hq (a - b).natAbs
    have he : ((a - b : ℤ) : ZMod (q i)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      exact congrFun hab i
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    have hn : q i ∣ (a - b).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    by_contra h
    exact (not_le_of_gt hi) (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr h)) hn)
  refine ⟨hi, ?_⟩
  intro m a b
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hi hk]; abel⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, congrArg (diagonal q) (by rw [← hk]; abel)⟩
