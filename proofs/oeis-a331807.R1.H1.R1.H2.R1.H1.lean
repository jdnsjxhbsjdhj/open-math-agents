import OMAReductions.R_oeis_a331807_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a331807_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 hp
  interval_cases n
  all_goals try (revert hp; norm_num; done)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨27, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨25, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨27, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨25, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
