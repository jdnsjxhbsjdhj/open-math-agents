import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro k _ upper lower multiple dvd
  obtain ⟨i, rfl⟩ := multiple
  let test (j : ℕ) := (2 ^ (12 * (j + 4)) - 1) % ((12 * (j + 4)) ^ 4 - 1) != 0
  have check : (List.range 22).all test = true := by decide +kernel
  have h := List.all_eq_true.mp check (i - 4) (List.mem_range.mpr (by omega))
  simp [test, show i - 4 + 4 = i by omega, Nat.mod_eq_zero_of_dvd dvd] at h
