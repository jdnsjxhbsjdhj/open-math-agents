import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  0 < p ∧ p ≤ n-p ∧ n=p+(n-p) ∧ P (2*p*(n-p)+1)

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (622+1*(25*j+i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00010001000300040001000200010001000f0006000500030006000e000200030001000600040005000300010003000e0006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00020003000e0009000600020008000100040005000100010009000300020002000400010005000100010002000100040005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x000200030004000d0005000100020002000300010003000300010005000a0001000200030003000600090002000200030006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x00040001000300090001000200010001000300010002000200040003000b0003000100050003000200020001000200120006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x000500010001000300010001000200040005000500010004000600090006000200010002000e00010001000600010009000b, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0006000300030003000200010004000200030001000200060005000f00060001000300030005000200060001001100040001, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 6) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5

theorem OMA.solution : OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  let a := (n-622)/1
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 622+1*(25*(a/25)+(a%25)) = n by omega] at h
  exact ⟨_,_,h.1,h.2.1,h.2.2.1,ok _ h.2.2.2⟩
