import OMAReductions.R_oeis_a330073_R1_H3_R1_H2_R1

-- Step oeis-a330073.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a330073.R1.H3.R1.H2.R1
-- Credit: @bobcy2015

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a330073_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a330073_R1_H3_R1_H2_R1.H1
  intro y hy2 hy302 hres hnot
  have hy : y = 18 ∨ y = 23 ∨ y = 28 ∨ y = 38 ∨ y = 43 ∨ y = 53 ∨ y = 63 ∨ y = 68 ∨ y = 73 ∨ y = 78 ∨ y = 88 ∨ y = 98 ∨ y = 103 ∨ y = 113 ∨ y = 118 ∨ y = 123 ∨ y = 143 ∨ y = 148 ∨ y = 153 ∨ y = 163 ∨ y = 168 ∨ y = 178 ∨ y = 188 ∨ y = 193 ∨ y = 198 ∨ y = 203 ∨ y = 213 ∨ y = 223 ∨ y = 228 ∨ y = 238 ∨ y = 243 ∨ y = 248 ∨ y = 268 ∨ y = 273 ∨ y = 278 ∨ y = 288 ∨ y = 293 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨125, by decide⟩
  · exact ⟨142, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨119, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨89, by decide⟩
  · exact ⟨106, by decide⟩
  · exact ⟨87, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨28, by decide⟩
  · exact ⟨85, by decide⟩
  · exact ⟨26, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨24, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨9, by decide⟩
