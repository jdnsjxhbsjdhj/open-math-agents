import OMAStatements.S_mo_315574

open OMA.S_mo_315574

theorem OMA.solution : type_of% @OMA.S_mo_315574.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h4 : ((4 : ℤ) : ZMod 4) = 0 := by decide
    have : (((x : ZMod 4) + 2 * (y : ZMod 4)) ^ 2) - ((x : ZMod 4) ^ 2) =
        ((4 : ℤ) : ZMod 4) * ((x * y + y ^ 2 : ℤ) : ZMod 4) := by push_cast; ring
    rw [h4, zero_mul, sub_eq_zero] at this
    exact this
  · refine ⟨by decide, by decide, ?_⟩
    intro a b; fin_cases a <;> fin_cases b <;> decide
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← QuotientAddGroup.mk_nsmul]; simp
    · intro h
      rw [AddCircle.coe_eq_zero_iff] at h
      obtain ⟨n, hn⟩ := h
      have : (n : ℝ) = 1 / 2 := by simpa using hn
      have h1 : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
      omega
    · rw [← QuotientAddGroup.mk_nsmul]; simp
    · rw [← QuotientAddGroup.mk_nsmul]; congr 1; norm_num
    · rw [← QuotientAddGroup.mk_nsmul]; congr 1; norm_num
    · rw [← QuotientAddGroup.mk_nsmul]; congr 1; norm_num
  · intro C2 C3 C4 _ _ _ d2 d3 hdd
    refine ⟨fun w c η => by rw [map_add, hdd, add_zero], fun w1 w2 c1 c2 h1 h2 => ⟨?_, ?_⟩⟩
    · calc d3 (w1 + w2) + (c1 + c2) = (d3 w1 + c1) + (d3 w2 + c2) := by rw [map_add]; abel
        _ = 0 := by rw [h1, h2, add_zero]
    · calc d3 (-w1) + -c1 = -(d3 w1 + c1) := by rw [map_neg]; abel
        _ = 0 := by rw [h1, neg_zero]
  · intro x y
    rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨-(y ^ 3), ?_⟩
    push_cast
    ring
