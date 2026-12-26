import OMAReductions.R_oeis_a234344_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a234344_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  interval_cases n
  · exact ⟨6, 1, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 3, 8, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 2, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 2, 9, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 2, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, 14, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, 14, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, 8, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, 8, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, 15, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, 15, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 3, 8, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 1, 15, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 2, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 1, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨39, 12, 8, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 2, 10, by decide, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 4, 8, by decide, by decide, by decide, by decide, by norm_num⟩
