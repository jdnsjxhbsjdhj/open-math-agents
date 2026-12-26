import OMAReductions.R_oeis_a343397_R1_H2_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a343397_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  interval_cases n
  · exact ⟨1, 30, 14, by decide⟩
  · exact ⟨1, 5, 37, by decide⟩
  · exact ⟨1, 9, 36, by decide⟩
  · exact ⟨1, 17, 32, by decide⟩
  · exact ⟨1, 27, 21, by decide⟩
  · exact ⟨1, 6, 37, by decide⟩
  · exact ⟨2, 27, 21, by decide⟩
  · exact ⟨1, 30, 15, by decide⟩
  · exact ⟨1, 10, 36, by decide⟩
  · exact ⟨1, 7, 37, by decide⟩
  · exact ⟨2, 10, 36, by decide⟩
  · exact ⟨1, 19, 31, by decide⟩
  · exact ⟨1, 1, 38, by decide⟩
  · exact ⟨1, 2, 38, by decide⟩
  · exact ⟨1, 8, 37, by decide⟩
  · exact ⟨1, 3, 38, by decide⟩
  · exact ⟨1, 33, 3, by decide⟩
  · exact ⟨1, 4, 38, by decide⟩
  · exact ⟨1, 33, 4, by decide⟩
  · exact ⟨1, 17, 33, by decide⟩
