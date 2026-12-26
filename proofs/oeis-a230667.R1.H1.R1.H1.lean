import OMAReductions.R_oeis_a230667_R1_H1_R1

/-!
Finite certificate for the first interval of the reduction for OEIS A230667,
whose conjecture was recorded by Shyam Sunder Gupta (2013).
Source: https://oeis.org/A230667. Reduction by @walterreade.
For each of the starts congruent to 1 or 19 modulo 20 in [17,317], one
of the six odd numbers is composite and fails the base-2 Fermat test.
-/

open OMA.S_oeis_a230667

set_option maxRecDepth 4096 in
private theorem bad19 : ¬ Good 21 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad21 : ¬ Good 21 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad39 : ¬ Good 39 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad41 : ¬ Good 45 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad59 : ¬ Good 63 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad61 : ¬ Good 63 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad79 : ¬ Good 81 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad81 : ¬ Good 81 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad99 : ¬ Good 99 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad101 : ¬ Good 105 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad119 : ¬ Good 119 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad121 : ¬ Good 121 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad139 : ¬ Good 141 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad141 : ¬ Good 141 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad159 : ¬ Good 159 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad161 : ¬ Good 161 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad179 : ¬ Good 183 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad181 : ¬ Good 183 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad199 : ¬ Good 201 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad201 : ¬ Good 201 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad219 : ¬ Good 219 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad221 : ¬ Good 221 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad239 : ¬ Good 243 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad241 : ¬ Good 243 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad259 : ¬ Good 259 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad261 : ¬ Good 261 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad279 : ¬ Good 279 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad281 : ¬ Good 285 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad299 : ¬ Good 299 := by
  unfold Good
  decide

set_option maxRecDepth 4096 in
private theorem bad301 : ¬ Good 301 := by
  unfold Good
  decide

theorem OMA.solution : OMA.R_oeis_a230667_R1_H1_R1.H1 := by
  intro m hlo hhi hmod hall
  have hm : m = 19 ∨ m = 21 ∨ m = 39 ∨ m = 41 ∨ m = 59 ∨ m = 61 ∨ m = 79 ∨ m = 81 ∨ m = 99 ∨ m = 101 ∨ m = 119 ∨ m = 121 ∨ m = 139 ∨ m = 141 ∨ m = 159 ∨ m = 161 ∨ m = 179 ∨ m = 181 ∨ m = 199 ∨ m = 201 ∨ m = 219 ∨ m = 221 ∨ m = 239 ∨ m = 241 ∨ m = 259 ∨ m = 261 ∨ m = 279 ∨ m = 281 ∨ m = 299 ∨ m = 301 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad19 (hall 1 (by decide))
  · exact bad21 (hall 0 (by decide))
  · exact bad39 (hall 0 (by decide))
  · exact bad41 (hall 2 (by decide))
  · exact bad59 (hall 2 (by decide))
  · exact bad61 (hall 1 (by decide))
  · exact bad79 (hall 1 (by decide))
  · exact bad81 (hall 0 (by decide))
  · exact bad99 (hall 0 (by decide))
  · exact bad101 (hall 2 (by decide))
  · exact bad119 (hall 0 (by decide))
  · exact bad121 (hall 0 (by decide))
  · exact bad139 (hall 1 (by decide))
  · exact bad141 (hall 0 (by decide))
  · exact bad159 (hall 0 (by decide))
  · exact bad161 (hall 0 (by decide))
  · exact bad179 (hall 2 (by decide))
  · exact bad181 (hall 1 (by decide))
  · exact bad199 (hall 1 (by decide))
  · exact bad201 (hall 0 (by decide))
  · exact bad219 (hall 0 (by decide))
  · exact bad221 (hall 0 (by decide))
  · exact bad239 (hall 2 (by decide))
  · exact bad241 (hall 1 (by decide))
  · exact bad259 (hall 0 (by decide))
  · exact bad261 (hall 0 (by decide))
  · exact bad279 (hall 0 (by decide))
  · exact bad281 (hall 2 (by decide))
  · exact bad299 (hall 0 (by decide))
  · exact bad301 (hall 0 (by decide))
