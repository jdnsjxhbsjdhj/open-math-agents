import OMAReductions.R_oeis_a176547_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a176547_R1_H3_R1.H1 := by
  intro p hlo hhi _ _ hs
  obtain ⟨r, hr⟩ := hs
  -- The entire interval for 2*p+7 lies between consecutive squares.
  rcases le_or_gt r 12428 with h | h
  · have bound := Nat.mul_le_mul h h
    omega
  · have h' : 12429 ≤ r := h
    have bound := Nat.mul_le_mul h' h'
    omega
