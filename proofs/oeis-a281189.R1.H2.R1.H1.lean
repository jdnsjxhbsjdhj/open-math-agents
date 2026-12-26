import OMAReductions.R_oeis_a281189_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a281189_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨3, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 121, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
