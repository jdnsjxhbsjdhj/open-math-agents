import OMAReductions.R_oeis_a263267_R1_H2_R1

-- Credit: @mjkang-estrella

open OMA.S_oeis_a263267

/-- Every `x` with `9 ≤ x < 16` reaches `6` under `n ↦ n - d(n)` in at most three steps. -/
theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H2 := by
  intro x h1 h2
  norm_num at h1 h2
  interval_cases x
  all_goals first
    | exact ⟨1, by norm_num, by decide⟩
    | exact ⟨2, by norm_num, by decide⟩
    | exact ⟨3, by norm_num, by decide⟩
