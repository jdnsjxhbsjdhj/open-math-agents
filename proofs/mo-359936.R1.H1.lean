import OMAReductions.R_mo_359936_R1


theorem OMA.solution : OMA.R_mo_359936_R1.H1 := by
  intro p hp hodd hlt
  have hp2 : 2 ≤ p := hp.two_le
  rcases hodd with ⟨k, rfl⟩
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 := by
    omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨2, 4, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 4, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
