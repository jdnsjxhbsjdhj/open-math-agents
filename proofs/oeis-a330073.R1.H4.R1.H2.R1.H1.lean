import OMAReductions.R_oeis_a330073_R1_H4_R1_H2_R1

-- Step oeis-a330073.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a330073.R1.H4.R1.H2.R1
-- Credit: @bobcy2015

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a330073_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a330073_R1_H4_R1_H2_R1.H1
  intro y hy2 hy302 hres hnot
  have hy : y = 9 ∨ y = 14 ∨ y = 19 ∨ y = 39 ∨ y = 44 ∨ y = 49 ∨ y = 59 ∨ y = 64 ∨ y = 74 ∨ y = 84 ∨ y = 89 ∨ y = 94 ∨ y = 99 ∨ y = 109 ∨ y = 119 ∨ y = 124 ∨ y = 134 ∨ y = 139 ∨ y = 144 ∨ y = 164 ∨ y = 169 ∨ y = 174 ∨ y = 184 ∨ y = 189 ∨ y = 199 ∨ y = 209 ∨ y = 214 ∨ y = 219 ∨ y = 224 ∨ y = 234 ∨ y = 244 ∨ y = 249 ∨ y = 259 ∨ y = 264 ∨ y = 269 ∨ y = 289 ∨ y = 294 ∨ y = 299 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨26, by decide⟩
  · exact ⟨22, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨110, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨108, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨28, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨83, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨15, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨100, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨47, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨93, by decide⟩
