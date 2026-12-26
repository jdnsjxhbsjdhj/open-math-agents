import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-p
  n%2=0 → P p ∧ P q ∧ p+q=n

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (511+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0000000b0000000b000000070000000500000003000000030000000d0000000b000000130000000700000005000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00030000000b0000002f0000000700000005000000030000000700000005000000030000001300000011000000110000000d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0000000700000005000000030000000700000005000000030000000300000007000000050000000300000007000000050000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0003000000070000000500000003000000030000000700000005000000030000000700000005000000030000000b00000011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x000000030000000d0000000b0000000b00000007000000050000000300000003000000050000000300000007000000050000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x000700000005000000030000000700000005000000030000000500000003000000030000000b000000170000000700000005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x00000007000000050000000300000005000000030000000d0000000b0000000b000000070000000500000003000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x00130000000700000005000000030000000b0000001100000007000000050000000300000013000000070000000500000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000000070000000500000003000000130000000700000005000000030000000b000000110000000700000005000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x00030000000700000005000000030000000d0000000700000005000000030000000500000003000000070000000500000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0000000b0000000d00000007000000050000000300000005000000030000000d000000070000000500000003000000050000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x000d0000000b000000130000000700000005000000030000000b00000017000000070000000500000003000000130000000d, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hm _ _ _ _
  obtain ⟨r,f⟩ := cover ((n-511)/25) (by omega)
  have h := f ⟨(n-511)%25,by omega⟩
  dsimp only at h
  rw [show 511+25*((n-511)/25)+(n-511)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h (by omega)
  exact ⟨_,_,ok _ a,ok _ b,c⟩
