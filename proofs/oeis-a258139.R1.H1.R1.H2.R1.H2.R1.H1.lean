import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n+p%8-(p/8)^2
  p%8 ≤ 5 ∧ P (p/8) ∧ P q ∧ (p/8)^2 + q = n+p%8

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (551+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x001000110010001100120013001400150010001100120013001400150010001100120013001400150019001a001b001c0010, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0013001400150010001100120013001400150010001100120013001400150019001a001b001c001000110012001300140015, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0019001a00100011001000110012001300100011001200130014001500100011001200130014001500100011001000110012, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x001100120013001000110010001100120013001400150019001a001b001c001000110012001300140015002b001800190018, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x001200130014001500290018001900180019001a001000110010001100120013001400150010001100120013001400150010, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x00150019001a001b001c001000110012001300140015001b001c001000110012001300140015001000110012001300100011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x001b001c0010001100120013001400150019001a001b001c001000110012001300140015001b001c00100011001200130014, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0015001b00180010001100120013001000110012001300140015001000110012001300140015001000110012001300140015, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x00120013001000110012001300140015001b0018001000110012001300100011001200130014001500100011001200130014, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x001100120013001400150019001a001b001c0010001100120013001400150029002a002b00180019001a001b001800100011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x001000110012001300140015001900180019001a00100011001000110012001300140015002d00180019001a001b001c0010, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x002a002b00180019001a001b001c001000110012001300140015001900180019001a00100011001000110012001300100011, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨r,f⟩ := cover ((n-551)/25) (by omega)
  have h := f ⟨(n-551)%25,by omega⟩
  dsimp only at h
  rw [show 551+25*((n-551)/25)+(n-551)%25 = n by omega] at h
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨_,_,_,a,ok _ b,ok _ c,d⟩
