import OMAReductions.R_oeis_a231635_R1_H2_R1_H3_R1

-- Step oeis-a231635.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a231635.R1.H2.R1.H3.R1
-- Credit: @survexman

theorem OMA.solution : OMA.R_oeis_a231635_R1_H2_R1_H3_R1.H1 := by
  intro n h1 h2 hodd hp hd
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
  have hj1 : 50 ≤ j := by omega
  have hj2 : j ≤ 199 := by omega
  clear h1 h2 hodd
  interval_cases j
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 17 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 11 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨41, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 11 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 23 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨11, by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hd 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 29 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 9 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 11 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨5, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 13 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨83, by norm_num, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨7, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hd 17 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 97 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨13, by norm_num, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hd 7 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨101, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨17, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hd 13 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨109, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hd 47 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨5, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact ⟨11, by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact (hd 49 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 115 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 53 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 29 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 3 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hd 5 (by norm_num) (by norm_num) (by norm_num)).elim
  · exact (hp (by norm_num)).elim
  · exact (hd 1 (by norm_num) (by norm_num) (by norm_num)).elim
