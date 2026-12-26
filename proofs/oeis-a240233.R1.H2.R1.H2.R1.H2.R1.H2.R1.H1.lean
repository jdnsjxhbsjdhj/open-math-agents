import OMAReductions.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P p ∧ P (p+6*n) ∧ P (p+12*n)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (3301+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x001d00c7000b0005000b0007000d000500110151002f0035000d0011002f00070053000d00130007000b0013001700070007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x000d0035000d004300250025006d000d0013003d00070053002b00430005000b0067000d00050007000b0005002b001d0011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x00130005000b001d000700430005000b001d0025002b006700050059000b0017004f00d30005000b00110005000500110029, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0029000d000b000700430013002b009700050007000d00ad0029009d000700110013002b00e5000b0011004f00490007001f, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x000d01070005001100890049001300290007002f001f004f00050005001100130035001f006d0007004f0013000d001d0025, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x002b0017000500590005000b001d0049001d006100350049000d0013000b0089001700bf0013000700130035002b00250025, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x001d00df000b0011009d001d003b00470005000b001100490047006b0007001d0005000b0007000700130013001f00130029, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x000d001d001700130005000d0013002b000700430007001d001f0007001f001d002b0005001d00830011000d007100250011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0007000500050011001f002b001d0029000500050011003b0017008b0137003d005900490011006b001d0053006700130005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0029001700710089002500470005003d00430097000700590071002f00050011002b000d00130007000d0067001700070025, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x002500490035003b0007000d0049005300110005000700c100290007000b0011001d001f00050005001100350005004f0047, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x003d0013000d009d002500130005002b002f000b00170053003d00070005002f003b0017001d00070007000d001f0005000b, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a240233_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _
  obtain ⟨r,f⟩ := cover ((n-3301)/25) (by omega)
  have h := f ⟨(n-3301)%25,by omega⟩
  dsimp only at h
  rw [show 3301+25*((n-3301)/25)+(n-3301)%25 = n by omega] at h
  obtain ⟨a,b,c⟩ := h
  exact ⟨_,ok _ a,ok _ b,ok _ c⟩
