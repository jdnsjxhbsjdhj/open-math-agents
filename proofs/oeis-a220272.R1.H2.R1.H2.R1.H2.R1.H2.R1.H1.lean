import OMAReductions.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-p^2
  0<p ∧ 0<q ∧ n=p^2+q ∧ P (2*p*q-1)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (1451+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x000700020003000600010005000c000300020003000100020006000500020001000300030004000100060003000100020006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x000900040003000b00040004000e00060004000b00070002000500010001000200030001000300030001000300010003000e, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x000400020010000100020001000300050004000200020003000100050001000b000300100001000200060003000300010001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x00070003000600030001000200030001000200010002000500030002000300010004000b0001000400110007000600020001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0009000c00060002000300010005000d00060002000400090003000100010005000400030002000100020002000a00030005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0004000200030001000200010002000500010003000200030003000300010001001100010002000300040002000300040002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0007000300080003000500090004000b000200010004000300030001000200010004000b00030001000900040001000e0003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x000500030003000200060002000500030002000200070004000800010004000f000300030005000100010003000100010006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0001000200010007000900100002000600010001000b00030001000500010004000200010003000200010002000600010001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x000f0002000300010001000200070003000e0003000500030001000100030009000200060001000100020012000500020007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0002000300050002000300020003000100030008000400050003000400020002000900010006000300010003000300020003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0002000500030001000200040002000600040002000b000a0008000600010001000900010001000200010002000300040001, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a220272_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨r,f⟩ := cover ((n-1451)/25) (by omega)
  have h := f ⟨(n-1451)%25,by omega⟩
  dsimp only at h
  rw [show 1451+25*((n-1451)/25)+(n-1451)%25 = n by omega] at h
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨_,_,a,b,c,ok _ d⟩
