import OMAReductions.R_mo_322271_R1_H1_R1_H1_R1

-- Step mo-322271.R1.H1.R1.H1.R1.H1: for each n in (14617, 15617] with n % 4 = 1 or 2,
-- explicit x₁ ≤ x₂ ≤ x₃ with x₁^2 + x₂^2 + x₃^2 = n and x₁ ≡ n (mod 2), found by a computer search.

theorem OMA.solution : OMA.R_mo_322271_R1_H1_R1_H1_R1.H1 := by
  intro n h1 h2 h3 _
  unfold OMA.S_mo_322271.Rep
  interval_cases n
  · exact ⟨0, 43, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 34, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 43, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 68, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 69, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 54, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 37, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 68, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 43, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 34, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 21, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 60, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 14, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 17, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 68, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 3, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨19, 36, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 16, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 37, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 46, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 69, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 16, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 5, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 46, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 68, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 29, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 14, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 63, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 16, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 46, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 31, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨17, 72, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 74, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨17, 22, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 57, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 74, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 57, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 16, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 28, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 79, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨23, 78, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 57, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 28, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 43, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 26, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 18, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 70, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 55, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 18, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 57, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 16, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 73, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 74, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 73, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 68, 100, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 39, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 18, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 36, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 73, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 28, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 42, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 11, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨13, 14, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 42, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36, 45, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 18, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 73, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 36, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 33, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 46, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 42, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 25, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 72, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 25, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 86, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 45, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 72, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 20, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 25, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 52, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 51, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 20, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 13, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 52, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 86, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 69, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 40, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 25, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 30, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 13, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 52, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 45, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 30, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 65, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 60, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 65, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 86, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 71, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 60, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 71, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 48, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 65, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 52, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 29, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 48, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 71, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 60, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 11, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 80, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 15, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 72, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 80, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 13, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨13, 28, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 71, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 20, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 15, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 22, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 25, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 27, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 22, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 48, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 65, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 4, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 30, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 41, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 4, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 41, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 64, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 35, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 60, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 35, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 51, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 38, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 51, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 6, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 17, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 44, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 17, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 64, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 51, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 44, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 41, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 6, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 35, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨29, 84, 84, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 77, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 8, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 77, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 64, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 69, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 22, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 69, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 78, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 77, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 8, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 33, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 24, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 44, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 10, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 51, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨21, 78, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 77, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 76, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 63, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 8, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 63, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 76, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 19, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 22, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 10, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 63, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 44, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 54, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 38, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 51, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 54, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 69, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 12, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 63, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 10, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 75, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 12, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 54, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 50, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 49, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 30, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 75, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 50, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 77, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 40, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 37, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 60, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 37, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 40, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 19, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 50, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 75, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 76, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 43, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 26, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 43, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 14, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 21, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 26, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 14, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 43, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 50, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 37, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 54, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 67, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 26, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 67, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 14, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 69, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 12, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 43, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 46, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 67, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨13, 32, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 21, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 46, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 31, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 26, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 31, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 14, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨21, 74, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 53, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 46, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 3, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 16, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨13, 24, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 85, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 16, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 85, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨17, 80, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 5, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 84, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 46, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 85, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 84, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 53, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨27, 38, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 23, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 66, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 23, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 40, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 66, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 28, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 23, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 82, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 63, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 28, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 82, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 67, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 14, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 87, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 84, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 23, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 18, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 82, 92, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 18, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 43, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 36, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 31, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨13, 40, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 36, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 53, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 18, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 23, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 56, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 87, 87, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 54, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 56, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 52, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 11, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 66, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 52, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 56, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 33, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 60, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 25, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 36, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 25, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 60, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 9, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 84, 90, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨13, 46, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 25, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 20, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 11, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 60, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 85, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 20, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 67, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 52, 112, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 13, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 30, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 70, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 30, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 39, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 70, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 13, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 56, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 31, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨23, 86, 86, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 51, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 30, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 53, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 70, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 25, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 64, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 13, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 46, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 77, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 64, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 77, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 60, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 55, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 30, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 70, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 15, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 64, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨21, 78, 94, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 20, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 22, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 27, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨21, 44, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 22, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 2, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 55, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 70, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 35, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 76, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 35, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 4, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 33, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 66, 104, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 4, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 35, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 76, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 27, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 28, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 55, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 6, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 59, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 44, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 17, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 6, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 17, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 32, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 75, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 76, 98, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 32, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 47, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 6, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 47, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 8, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 75, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨15, 36, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 55, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 8, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨11, 64, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 17, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨21, 54, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 37, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 24, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 75, 99, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 58, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 39, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 24, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 47, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 58, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 43, 115, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 10, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 63, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨27, 36, 116, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 29, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 10, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 29, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 88, 88, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 19, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨33, 48, 110, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 50, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 29, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 10, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34, 45, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 50, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 85, 91, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 62, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 85, 91, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 88, 88, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 67, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 62, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 67, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 12, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 85, 91, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 40, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 12, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 37, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 40, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 37, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 88, 88, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 43, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 24, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 43, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 12, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 40, 118, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 67, 105, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨17, 60, 108, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 43, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 34, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 26, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 17, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 34, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 37, 119, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 26, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 21, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 14, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 123, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨9, 50, 114, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 53, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 14, 124, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 53, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 26, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 81, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 72, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 81, 95, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 66, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 53, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 72, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 51, 111, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨3, 66, 106, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 31, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 34, 120, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 31, 121, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨7, 26, 122, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 39, 117, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨5, 72, 102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 53, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · exact ⟨1, 80, 96, by norm_num, by norm_num, by norm_num, by norm_num⟩
