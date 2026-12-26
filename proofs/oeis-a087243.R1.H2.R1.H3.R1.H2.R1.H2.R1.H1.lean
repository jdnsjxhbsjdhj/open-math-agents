import OMAReductions.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P (6*p+1) ∧ P (6*(p+n)+5)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (467+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0001000200030001000200010002000300010001000100020003000100020003000100020003000100010002000300010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0003000700050001000100020003000500050006000700010002000300010002000100020001000200030006000500010001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x000100010002000300050005000100020001000100020001000200030006000100020003000a000500010002000300010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000100020003000100020003000100020001000200010002000300010001000200030005000100020003000c000500060007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00010002000300010001000100020003000500050006000100020003000a0001000100020001000200030006000500060001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0003000100020003000700010001000200010002000300060005000600010001000200030005000100020001000200030006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0002000100020003000100020001000200030001000100020003000100020001000100020003000500050006000700010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0001000100020001000200030006000500060007000100020003000100010001000100020003000500050001000200030001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000100020003000100010001000200030005000500060001000200010001000200030005000100020003000b000500010001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x00060007000a00010001000200010002000100010002000100020001000200010001000200030005000500060007000b000a, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0001000100020003000500050001000200010002000100010002000300010002000300070001000200010002000300060005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x00060007000a000a000100020003000d00050006000100020003000a00010001000200030005000100020001000200030001, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 12) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11

theorem OMA.solution : OMA.R_oeis_a087243_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨r,f⟩ := cover ((n-467)/25) (by omega)
  have h := f ⟨(n-467)%25,by omega⟩
  dsimp only at h
  rw [show 467+25*((n-467)/25)+(n-467)%25 = n by omega] at h
  obtain ⟨a,b⟩ := h
  exact ⟨_,ok _ a,ok _ b⟩
