import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA259667.conjecture_1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA259667.conjecture_1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/38065 (@rickmanelius)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/117887 (@jjbaloo2023)

open OMA.R_OeisA259667_conjecture_1_R1_H2_R1 in
theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hbound _ hlarge _ hres ha
  have hno := (odd_and_no_two ha (by omega)).2
  -- 上限が1458未満なので、剰余は指数そのものになる。
  rw [Nat.mod_eq_of_lt (show k < 1458 by omega)] at hres
  simp only [Finset.mem_insert, Finset.mem_singleton] at hres
  have hcases : k = 37 ∨ k = 109 ∨ k = 145 ∨ k = 157 ∨ k = 265 ∨ k = 283 := by
    omega
  apply hno
  -- 各指数について、最下位を0とする位置に桁2が現れる。
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_mem_digits 7 _ (by decide)
  · exact two_mem_digits 7 _ (by decide)
  · exact two_mem_digits 18 _ (by decide)
  · exact two_mem_digits 11 _ (by decide)
  · exact two_mem_digits 9 _ (by decide)
  · exact two_mem_digits 10 _ (by decide)
