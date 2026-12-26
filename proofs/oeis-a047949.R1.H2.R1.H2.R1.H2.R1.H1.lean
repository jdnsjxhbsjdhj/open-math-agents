import OMAReductions.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  p≤n ∧ P (n-p) ∧ P (n+p)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (1652+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00390012002f002400330032003300000001000000030002002d00000005003000030026002700000025002a002d0010000f, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0008002100000001000000030002001b0000001d0078002100140015003c00170030000f000e000f000c000d002a000f0014, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x001b00100057000000010000001500160069001800070006002d0014004b000c000b0000000f000e00690024000500060027, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x008a0003001c00270000000d004e0003000a002d000000070048000f00040087000c000d00000009000a005d001e00050006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0023008a000f000e0027000c0011006600090014002d000c0017007e000f001c001b00000019005a0003001600210000001f, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0000000b000c004b000e004b00060007005400090020003900000001000000030002003f0000000500a800030020002d0000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x00690024001700000027000a0057002a001d0006000f0020005d0036000b0000001500160063001800050012001b00140045, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0014001b001200190000000f00160021005a0013001e00270008003300240019000c0021002c002d00000029001200270004, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x00030002000300000001000000030002001500000005002a00030010000f0000000d000c004b000a00210018000700780015, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0000002100200009002400110006005d000e000f003c000b00000063000e000f006600050006003300080009000000010000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00190018003f000a0009005a000d000c00870010000f002400230000002700160003002a00290000001b001a0003001e001d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0000000100000045002800210042002b001e000900080009003c003100240039003a002d000000010000003900160015003c, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a047949_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨r,f⟩ := cover ((n-1652)/25) (by omega)
  have h := f ⟨(n-1652)%25,by omega⟩
  dsimp only at h
  rw [show 1652+25*((n-1652)/25)+(n-1652)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h
  exact ⟨_,a,ok _ b,ok _ c⟩
