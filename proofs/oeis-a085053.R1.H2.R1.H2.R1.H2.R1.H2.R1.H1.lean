import OMAReductions.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  1≤p ∧ p≤n ∧ P (n*p+1)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (1671+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0002000200060001002a000400080009000a00020002000400040006000a0002000200060004000c00040003000200040002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0001000a000b00040002000800040010000600060004000c0001000400020010000300020003000a0003000c000100080001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0002000300060003001600010008000600040003000a0002000200010002000200040002000e0003000e0002000a00010014, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x00020002000700040002001200020002000900060003001200010008001000020008000400010008000400020005000a0001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00060004000c000600020002000a00010006000100020009000c000100060004000200020004000100060003000200050006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0008000a00020006000300020003000400030002000100040002000400020006000300020003000c0001000c0004000a0002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x00020005000600030006000300080002000400020002000300040005000600010002000900040003000a0004000600010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x000100020005000a0001000c0004000200050028000100020004000e0003000600020006000300140002000c000200060001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0008000300040005000a00040002000100040003000400020002000300060002000400010008000100060003000600010008, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0004000c00040004000200060003000e0001000200020016000a0006000100040005000a0005000200010008000200040002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0010000200140003000c0002000400020008000600040008000c0001000200010004000e0012000200020007000200080006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0005000400040008000700020002000400050002000300020002000400030002000400020003001600010012000100040003, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨r,f⟩ := cover ((n-1671)/25) (by omega)
  have h := f ⟨(n-1671)%25,by omega⟩
  dsimp only at h
  rw [show 1671+25*((n-1671)/25)+(n-1671)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h
  exact ⟨_,a,b,ok _ c⟩
