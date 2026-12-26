import OMAStatements.S_mo_431017

theorem OMA.solution : type_of% @OMA.S_mo_431017.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x r a b h
    have hb : b = -a := by linarith
    rw [hb]
    dsimp
    refine ⟨by ring, by positivity, by ring⟩
  · intro m a s t g hm ha hs ht h
    have hp := (mul_pos hm ha).trans_le hs
    have hg : g = 0 := by
      by_contra hne
      have hi : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      have hnp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8 * Real.pi by positivity) (sub_nonpos.mpr hi)
      linarith
    exact ⟨hg, by omega⟩
  · intro r a hr ha
    exact (mul_pos hr ha).not_ge
  · norm_num
    <;> positivity
