import OMAReductions.R_oeis_a330073_R1_H2_R1_H2_R1

-- Step oeis-a330073.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a330073.R1.H2.R1.H2.R1
-- Credit: @bobcy2015

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a330073_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a330073_R1_H2_R1_H2_R1.H1
  intro y hy2 hy302 hres hnot
  have hy : y = 2 ∨ y = 7 ∨ y = 17 ∨ y = 22 ∨ y = 32 ∨ y = 42 ∨ y = 47 ∨ y = 52 ∨ y = 57 ∨ y = 67 ∨ y = 77 ∨ y = 82 ∨ y = 92 ∨ y = 97 ∨ y = 102 ∨ y = 122 ∨ y = 127 ∨ y = 132 ∨ y = 142 ∨ y = 147 ∨ y = 157 ∨ y = 167 ∨ y = 172 ∨ y = 177 ∨ y = 182 ∨ y = 192 ∨ y = 202 ∨ y = 207 ∨ y = 217 ∨ y = 222 ∨ y = 227 ∨ y = 247 ∨ y = 252 ∨ y = 257 ∨ y = 267 ∨ y = 272 ∨ y = 282 ∨ y = 292 ∨ y = 297 ∨ y = 302 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide⟩
  · exact ⟨28, by decide⟩
  · exact ⟨20, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨140, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨26, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨117, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨91, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨30, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨104, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨26, by decide⟩
  · exact ⟨102, by decide⟩
  · exact ⟨43, by decide⟩
  · exact ⟨64, by decide⟩
  · exact ⟨26, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨81, by decide⟩
  · exact ⟨62, by decide⟩
  · exact ⟨22, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨11, by decide⟩
