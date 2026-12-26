import OMAReductions.R_OeisA218585_conjecture_1_R2_H2_R1

-- Step OeisA218585.conjecture_1.R2.H2.R1.H1: hypothesis H1 of reduction OeisA218585.conjecture_1.R2.H2.R1
-- Credit: @wholien
-- H1 := ∀ n : ℕ, 100 < n → n = 101 → 0 < OeisA218585.a n

theorem OMA.solution : OMA.R_OeisA218585_conjecture_1_R2_H2_R1.H1 := by
  rintro n _ rfl
  unfold OeisA218585.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨3, Finset.mem_Icc.mpr (by decide), ?_⟩
  -- The pair (3, 98) gives the prime 9907.
  change 0 < (if Nat.Prime 9907 then 1 else 0 : ℕ)
  rw [if_pos (by norm_num : Nat.Prime 9907)]
  exact Nat.one_pos
