import OMAReductions.R_oeis_a217621_R1_H1_R1_H2_R1

-- Credit: @wholien
theorem OMA.solution : OMA.R_oeis_a217621_R1_H1_R1_H2_R1.H1 := by
  rintro p lo hi hp _ ⟨y, hy⟩
  have lower : 53 ≤ y := by nlinarith
  have upper : y ≤ 58 := by nlinarith
  have cases : p = 435 ∨ p = 543 ∨ p = 655 := by
    interval_cases y <;> norm_num at hy <;> omega
  rcases cases with rfl | rfl | rfl <;> norm_num at hp
