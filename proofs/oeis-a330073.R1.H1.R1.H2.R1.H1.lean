import OMAReductions.R_oeis_a330073_R1_H1_R1_H2_R1

-- Step oeis-a330073.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a330073.R1.H1.R1.H2.R1
-- Credit: @bobcy2015

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a330073_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a330073_R1_H1_R1_H2_R1.H1
  intro y hy2 hy302 hres hnot
  have hy : y = 11 ∨ y = 21 ∨ y = 26 ∨ y = 31 ∨ y = 36 ∨ y = 46 ∨ y = 56 ∨ y = 61 ∨ y = 71 ∨ y = 76 ∨ y = 81 ∨ y = 101 ∨ y = 106 ∨ y = 111 ∨ y = 121 ∨ y = 126 ∨ y = 136 ∨ y = 146 ∨ y = 151 ∨ y = 156 ∨ y = 161 ∨ y = 171 ∨ y = 181 ∨ y = 186 ∨ y = 196 ∨ y = 201 ∨ y = 206 ∨ y = 226 ∨ y = 231 ∨ y = 236 ∨ y = 246 ∨ y = 251 ∨ y = 261 ∨ y = 271 ∨ y = 276 ∨ y = 281 ∨ y = 286 ∨ y = 296 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨24, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨127, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨123, by decide⟩
  · exact ⟨121, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨28, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨13, by decide⟩
