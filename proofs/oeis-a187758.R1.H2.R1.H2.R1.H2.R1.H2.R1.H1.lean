import OMAReductions.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-p
  0<p ∧ 0<q ∧ p+q=n ∧ P (2*p-3) ∧ P (2*p+3) ∧ P (6*q+1) ∧ P (6*q+5)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (1455+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00610016000a000d00080007000a000500040007000d00050004000a001100080007001900050004000d000a001400080007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x004300370019000d00340016000a001400080007001100050004001c000d00160019000a002600080007001400050004000d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0007005000050004004d00e80016003700140020003400110032001c0026000d00190023000a00160008000700b900050004, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0008000700550005000400a700160019000d00610016000a001400080007000d00050004000a000d00080007000a00050004, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00070016000500040016001c0011003200190011000d00160082000a002000080007005500050004000d00050004000a0016, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x000d00320019000a001c000800070014000500040011004300140023000d00110020000a0035000800070032000500040008, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0026000500040023001600340014003200580011001c0055008c000d00260058000a0023000800070020000500040032001c, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x00070016000500040061004d000a014500080007000d00050004000a001100080007007300050004002b000a003700080007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x00200037009b0026001c002b00230019005000200016004d0014001c00580011001900550026000d001c0014000a00190008, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x00080007003700050004003400050004000d007600c1000a00730008000700620005000400370026003500340023002b004d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00070011000500040020000d00550154000a000d00080007000a0005000400070011000500040011000d00190082000a0016, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0020000a000a00080007000700050004000400070016000500040076008900110037016d0019000d00260016000a00140008, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a187758_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨r,f⟩ := cover ((n-1455)/25) (by omega)
  have h := f ⟨(n-1455)%25,by omega⟩
  dsimp only at h
  rw [show 1455+25*((n-1455)/25)+(n-1455)%25 = n by omega] at h
  obtain ⟨a,b,c,d,e,f1,g⟩ := h
  exact ⟨_,_,a,b,c,ok _ d,ok _ e,ok _ f1,ok _ g⟩
