import OMAReductions.R_mo_331060_R1

/-!
The set `{1, 2, 5}` is good: `1 * 2 - 1 = 1`, `1 * 5 - 1 = 4` and `2 * 5 - 1 = 9` are squares.
-/

theorem OMA.solution : OMA.R_mo_331060_R1.H1 := by
  refine ⟨{1, 2, 5}, by decide, by decide, ?_⟩
  decide +kernel
