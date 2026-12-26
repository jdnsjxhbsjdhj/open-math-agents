import OMAReductions.R_Erdos422_erdos_422_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos422_erdos_422_R2_H1_R1.H1 := by
  intro f hf i hi
  obtain ⟨h1, h2, step⟩ := hf
  have h3 : f 3 = 2 := by
    rw [(step 3 (by decide)).2.2]
    change f (3 - f 2) + f (3 - f 1) = _
    rw [h2, h1]
    change f 2 + f 2 = _
    rw [h2]
    <;> decide
  have h4 : f 4 = 3 := by
    rw [(step 4 (by decide)).2.2]
    change f (4 - f 3) + f (4 - f 2) = _
    rw [h3, h2]
    change f 2 + f 3 = _
    rw [h2, h3]
    <;> decide
  have h5 : f 5 = 3 := by
    rw [(step 5 (by decide)).2.2]
    change f (5 - f 4) + f (5 - f 3) = _
    rw [h4, h3]
    change f 2 + f 3 = _
    rw [h2, h3]
    <;> decide
  have h6 : f 6 = 4 := by
    rw [(step 6 (by decide)).2.2]
    change f (6 - f 5) + f (6 - f 4) = _
    rw [h5, h4]
    change f 3 + f 3 = _
    rw [h3]
    <;> decide
  have h7 : f 7 = 5 := by
    rw [(step 7 (by decide)).2.2]
    change f (7 - f 6) + f (7 - f 5) = _
    rw [h6, h5]
    change f 3 + f 4 = _
    rw [h3, h4]
    <;> decide
  have h8 : f 8 = 5 := by
    rw [(step 8 (by decide)).2.2]
    change f (8 - f 7) + f (8 - f 6) = _
    rw [h7, h6]
    change f 3 + f 4 = _
    rw [h3, h4]
    <;> decide
  have h9 : f 9 = 6 := by
    rw [(step 9 (by decide)).2.2]
    change f (9 - f 8) + f (9 - f 7) = _
    rw [h8, h7]
    change f 4 + f 4 = _
    rw [h4]
    <;> decide
  have h10 : f 10 = 6 := by
    rw [(step 10 (by decide)).2.2]
    change f (10 - f 9) + f (10 - f 8) = _
    rw [h9, h8]
    change f 4 + f 5 = _
    rw [h4, h5]
    <;> decide
  have h11 : f 11 = 6 := by
    rw [(step 11 (by decide)).2.2]
    change f (11 - f 10) + f (11 - f 9) = _
    rw [h10, h9]
    change f 5 + f 5 = _
    rw [h5]
    <;> decide
  have h12 : f 12 = 8 := by
    rw [(step 12 (by decide)).2.2]
    change f (12 - f 11) + f (12 - f 10) = _
    rw [h11, h10]
    change f 6 + f 6 = _
    rw [h6]
    <;> decide
  have h13 : f 13 = 8 := by
    rw [(step 13 (by decide)).2.2]
    change f (13 - f 12) + f (13 - f 11) = _
    rw [h12, h11]
    change f 5 + f 7 = _
    rw [h5, h7]
    <;> decide
  have h14 : f 14 = 8 := by
    rw [(step 14 (by decide)).2.2]
    change f (14 - f 13) + f (14 - f 12) = _
    rw [h13, h12]
    change f 6 + f 6 = _
    rw [h6]
    <;> decide
  have cases_i : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by
    have := i.pos
    simp only [← PNat.coe_inj]
    push_cast
    omega
  rcases cases_i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h1] <;> decide
  · rw [h2] <;> decide
  · rw [h3] <;> decide
  · rw [h4] <;> decide
  · rw [h5] <;> decide
  · rw [h6] <;> decide
  · rw [h7] <;> decide
  · rw [h8] <;> decide
  · rw [h9] <;> decide
  · rw [h10] <;> decide
  · rw [h11] <;> decide
  · rw [h12] <;> decide
  · rw [h13] <;> decide
  · rw [h14] <;> decide
