import OMAReductions.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n^2+p
  n%2=1 → n^2<q ∧ q<(n+1)^2 ∧ P q

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (514+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0000000e00000012000000040000000a000000060000000c00000010000000160000000a000000100000000a000000060000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0016000000020000001c00000018000000020000000c0000000c0000000200000004000000180000000a0000000c00000006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x00000012000000080000001200000016000000080000000400000010000000020000001000000006000000140000000c0000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000400000006000000020000000400000004000000020000000a0000000a0000002000000006000000040000000a0000000c, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0000000c000000100000000e0000000a00000010000000080000001600000004000000100000000a00000012000000040000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0004000000240000000c00000008000000120000000c0000000200000006000000160000002e0000000c0000001200000010, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0000001c000000040000001c000000020000000a000000040000000200000018000000100000000800000004000000040000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0004000000020000000600000004000000100000000400000010000000020000000a00000006000000260000001000000010, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x00000012000000080000001200000006000000100000001e0000001000000008000000160000000c000000040000000c0000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x00040000000c000000080000003400000004000000020000000c000000120000000800000004000000040000000800000010, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x000000040000000400000008000000120000000600000002000000060000000a0000000800000010000000040000001a0000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0004000000160000000a00000002000000040000001c000000160000001600000028000000040000000c0000001000000008, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hp
  obtain ⟨r,f⟩ := cover ((n-514)/25) (by omega)
  have h := f ⟨(n-514)%25,by omega⟩
  dsimp only at h
  rw [show 514+25*((n-514)/25)+(n-514)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h (Nat.odd_iff.mp hp)
  exact ⟨_,a,b,ok _ c⟩
