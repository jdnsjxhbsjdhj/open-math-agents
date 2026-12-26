import OMAReductions.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  p≤n ∧ P (p*(n-p)+1)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (1800+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00060001000a000600020003000c00020006000300080002000600010002000300020003000c00020006000c000400010012, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00050012000100040003000a0003000c00040002000f00020002001e00050004000900060001000c00030004000900100008, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0004000100060001000800090002000100060002000600030004000100660003000400030002000300120005000200060002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000300020003003600070004000c00060002002a000100040003000200020012000300020006000a0001001800010004000f, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0004000600040004001e00030002000300040003001200010002001800080004003c0001000e000c00180002002a00010002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0001000a000900020003003000030002000900020004000600050014001b000e0001000c0001000800030002000200240002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x001e000100040009000c0006000c00020002000f00040002002400020002000300040002000600020006000300040001001e, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0001000600010002002100080001000c0004000a000f00040001000c00020008000600120009001200010006000300060002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x00040005000600040008001500060001000c00020006000600020001000c000a000200060004000200180001000200060008, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0012000200020006000d0004000300080002000c000100020009000a00050036000300060009000200010024000100020003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0006000300040002000c00010002000900020002002400010004001500080004001200020004000c00060001000600020016, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0001000400060004000300120003000400060002000100180001000400030012000100060001000200030002000400060003, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a077028_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _ _ _ _
  obtain ⟨r,f⟩ := cover ((n-1800)/25) (by omega)
  have h := f ⟨(n-1800)%25,by omega⟩
  dsimp only at h
  rw [show 1800+25*((n-1800)/25)+(n-1800)%25 = n by omega] at h
  obtain ⟨a,b⟩ := h
  exact ⟨_,a,ok _ b⟩
