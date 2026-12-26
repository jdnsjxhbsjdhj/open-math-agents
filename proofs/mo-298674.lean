import OMAStatements.S_mo_298674

open OMA.S_mo_298674

theorem OMA.solution : type_of% @OMA.S_mo_298674.main := by
  intro D V W _ _ _ _ F σ δ t hex hker hinj hobs ht P
  have hn : 2 * t - 1 ≠ 0 := by
    intro h
    apply ht
    linear_combination h / 2
  obtain ⟨n, hP⟩ := hex P
  induction n with
  | zero => exact hP
  | succ n ih =>
    apply ih
    apply hker n P hP
    apply hinj n
    rw [map_zero]
    exact (smul_eq_zero.mp (hobs n P hP)).resolve_left hn
