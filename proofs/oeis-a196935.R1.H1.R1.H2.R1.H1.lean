import OMAReductions.R_oeis_a196935_R1_H1_R1_H2_R1

-- Step oeis-a196935.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a196935.R1.H1.R1.H2.R1
-- Credit: @<handle>

theorem OMA.solution : OMA.R_oeis_a196935_R1_H1_R1_H2_R1.H1 := by
  intro p h1 h2 hp
  interval_cases p
  · exact ⟨3, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨17, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨19, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨7, 547, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 557, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨3, 563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨17, 569, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨7, 607, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨7, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨13, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨7, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨17, 701, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨7, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨7, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 773, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨7, 787, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 797, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨7, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨11, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨3, 863, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨19, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨11, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨7, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨7, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨23, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exact ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨13, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exact ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
  · exfalso; revert hp; norm_num
