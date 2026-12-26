import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-p-1
  P (6*p+1) ∧ P (6*q+5) ∧ p+q+1=n

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (152+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0001000300020001000200010001000500050003000200010001000100030002000100010001000200010003000200010005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0002000100010001000300020001000200010007000600050005000300020001000100010001000500060003000200010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0006000500060003000200010002000100010002000100010001000300020001000500050003000200010001000100050003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0001000100010001000500060003000200010002000100010001000300020001000600050005000300020001000100010007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0003000200010003000200010001000100010003000200010002000100020001000100050006000300020001000200010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x000300020001000b000a00070006000500060003000200010002000100020001000200010005000c00030002000100050007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x00010003000200010003000200010001000100020001000200010001000a000300020001000600030002000100020001000d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0001000200010001000200010001000600030002000100020001000500030002000100010003000200010001000700030002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x00020001000100050003000200010001000b000a000700060005000600030002000100020001000200010003000200010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0001000100020001000500030002000100010002000100010006000300020001000200010005000300020001000100050003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0001000100020001000c000b0007000600050007000300020001000300020001000200010001000300020001000100010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0001000100010005000300020001000100060003000200010002000100020001000300020001000200010005000500030002, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨r,f⟩ := cover ((n-152)/25) (by omega)
  have h := f ⟨(n-152)%25,by omega⟩
  dsimp only at h
  rw [show 152+25*((n-152)/25)+(n-152)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h
  exact ⟨_,_,ok _ a,ok _ b,c⟩
