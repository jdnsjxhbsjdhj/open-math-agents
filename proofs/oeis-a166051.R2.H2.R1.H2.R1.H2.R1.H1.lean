import OMAReductions.R_oeis_a166051_R2_H2_R1_H2_R1_H2_R1

-- Each of the twelve residue-class candidates has a negative partial sum,
-- even without the squarefreeness and small-character assumptions.
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a166051_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi h _ _ _
  have cases : k = 189 ∨ k = 213 ∨ k = 237 ∨ k = 261 ∨ k = 285 ∨ k = 309 ∨
      k = 333 ∨ k = 357 ∨ k = 381 ∨ k = 405 ∨ k = 429 ∨ k = 453 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 11 = ({1,2,3,4,5,6,7,8,9,10,11} : Finset ℕ) by decide]
    norm_num
  · refine ⟨7, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
    norm_num
  · refine ⟨7, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
    norm_num
  · refine ⟨19, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 19 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19} : Finset ℕ) by decide]
    norm_num
  · refine ⟨8, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
    norm_num
  · refine ⟨40, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 40 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40} : Finset ℕ) by decide]
    norm_num
  · refine ⟨19, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 19 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19} : Finset ℕ) by decide]
    norm_num
  · refine ⟨8, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
    norm_num
  · refine ⟨10, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 10 = ({1,2,3,4,5,6,7,8,9,10} : Finset ℕ) by decide]
    norm_num
  · refine ⟨8, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 8 = ({1,2,3,4,5,6,7,8} : Finset ℕ) by decide]
    norm_num
  · refine ⟨43, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 43 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43} : Finset ℕ) by decide]
    norm_num
  · refine ⟨7, by decide, by decide, ?_⟩
    rw [show Finset.Icc 1 7 = ({1,2,3,4,5,6,7} : Finset ℕ) by decide]
    norm_num
