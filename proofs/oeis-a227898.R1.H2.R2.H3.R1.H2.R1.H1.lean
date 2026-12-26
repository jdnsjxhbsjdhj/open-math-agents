import OMAReductions.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-p
  q+p=n ∧ 0<p ∧ P (3*q+2) ∧ P (3*q+8) ∧ P (3*n+2+9*p^2)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (452+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00010016001300120011001000110040000d000c0029000a0027001e0023000600050004000500020003001c000100800019, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x000800030006000500040001000200010012001100100023004000230022000b000a001f00080007001a0003000400170046, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x00090008001f001c001900040017001a0017001400130012001300120011000e000f00100037000a000b000a000900080005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0038000f000e000d000a000b000800450008000700060005002e0003002a0001001200010028000f000e0021004a00230020, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x002b00260027002600230022002500220049001e0045001c001f001c001d001800190018003f001400130012003b00140011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0040004100ae003f003e003b003a003b003a003900360039005e007100340031005800330032002d002e003f002c002d002a, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x00830002005b005a007f007c005300900053005000510050004f004e005f004c004b004c0049004800470048009500440043, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0010001b0010000d0018000d000a000900140009006a00110004000300020065000c0001000a0061008a0007000600050004, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000b000a00090026000700060005000400030002000900200029001e000500040003007c0017001600150016001f00120087, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0044000700060021000400090008003b001c00230022000300180017001e0015001400130012001100100017000e000d000c, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00210020003b001e0041001c0037001a0035001e0017001c00150014001300120011002c0049003200a9000c000b000a0009, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x000600050004000d000c000b000a000900d2003700060005004a0003004800310030002900c60027004200490060003f003e, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a227898_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨r,f⟩ := cover ((n-452)/25) (by omega)
  have h := f ⟨(n-452)%25,by omega⟩
  dsimp only at h
  rw [show 452+25*((n-452)/25)+(n-452)%25 = n by omega] at h
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨_,_,a,b,ok _ c,ok _ d,ok _ e⟩
