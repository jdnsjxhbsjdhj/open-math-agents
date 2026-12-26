import OMAStatements.S_mo_471209

theorem OMA.solution : type_of% @OMA.S_mo_471209.main := by
  unfold OMA.S_mo_471209.hom
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    push_cast
    ring
  · intro d
    constructor
    · intro h
      have a := h 0
      norm_num at a
      omega
    · intro h n
      have hd : (d : ℚ) ≤ 6 := by exact_mod_cast h
      push_cast
      linarith
  · rintro _ rfl n
    norm_num
  · intro d h γ
    obtain ⟨N,hN⟩ := exists_nat_gt (2*γ+4)
    refine ⟨N, ?_⟩
    intro n hn
    have a : (d : ℚ) ≤ 6 := by exact_mod_cast h
    have b : (N : ℚ) < n := by exact_mod_cast hn
    nlinarith [mul_nonneg (show 0 ≤ (n : ℚ) by positivity) (sub_nonneg.mpr a)]
  · intro d h h'
    interval_cases d <;> norm_num
