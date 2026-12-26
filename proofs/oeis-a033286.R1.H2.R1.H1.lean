import OMAReductions.R_oeis_a033286_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a033286_R1_H2_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · exact ⟨43, 53, 53, 59, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 41, 59, 79, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨31, 37, 61, 71, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨13, 41, 67, 71, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨43, 43, 59, 61, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨11, 47, 67, 67, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 59, 59, 67, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 37, 61, 79, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 61, 61, 61, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨31, 53, 53, 67, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨23, 59, 59, 61, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 37, 71, 71, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨43, 47, 59, 59, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨31, 43, 61, 67, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨29, 43, 59, 71, by decide, by decide, by decide, by decide, by decide⟩
