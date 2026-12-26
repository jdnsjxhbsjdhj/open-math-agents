import OMAReductions.R_oeis_a219864_R2_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-p
  n%2=1 → p+q=n ∧ P p ∧ P (2*p*q+1)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (8+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0000000700000002000000020000000d00000005000000030000000300000002000000020000000300000002000000020000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0005000000030000001700000002000000030000000200000002000000030000000200000002000000070000000300000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x00000002000000030000000b0000000200000003000000020000000200000025000000030000000d00000003000000020000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0002000000030000000300000002000000020000001f00000002000000030000000d00000002000000050000000700000035, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00000003000000020000001f0000000300000005000000030000000b00000002000000030000000300000005000000070000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x007f00000002000000050000000700000003000000110000000300000005000000020000001300000002000000050000000d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0000000300000002000000020000000300000003000000020000000300000002000000020000002b0000000b000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0002000000030000000300000002000000070000000b000000020000004f000000020000000300000007000000020000000d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0000000700000007000000050000001300000003000000020000000300000043000000020000000500000003000000020000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0002000000020000001300000002000000050000000700000003000000050000000300000005000000020000001300000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0000000200000002000000250000000200000003000000030000000200000002000000070000005300000003000000070000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x000700000002000000030000000300000003000000020000000300000003000000050000000d0000000b000000030000002b, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a219864_R2_H2_R1.H1 := by
  intro n hl hu ho
  obtain ⟨r,f⟩ := cover ((n-8)/25) (by omega)
  have h := f ⟨(n-8)%25,by omega⟩
  dsimp only at h
  rw [show 8+25*((n-8)/25)+(n-8)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h (Nat.odd_iff.mp ho)
  exact ⟨_,_,a,ok _ b,ok _ c⟩
