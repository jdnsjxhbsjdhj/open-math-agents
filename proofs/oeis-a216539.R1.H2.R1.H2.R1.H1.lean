import OMAReductions.R_oeis_a216539_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P n → P p ∧ 2 < p ∧ p*p ≤ n ∧ P ((n+p)/2)

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (65537+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0003000300030003002500030003000300030003000700030003000300030003000300030017000300030003000300030005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00030003000300030003000d0003001700030003000300030003000300030003000300030003000300030003000300030003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0003000300350003000300030003000300030003000300030003000300030003000300030003000300030003000300030007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000300030003001d000300030003002500030003000300030003000300030003000300030003003d00030003000300030003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0003000300030003000500030003000300030003000b00030003000300130003000300030003000300030003000300030003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x000300030003000300030003000300030003003d000300030003000300030003000300030003000300030003000300030003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0003000300030003001f000300030003000300030025000300a7000300030003000300030003000300030003000300030083, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x00030003000300030003000700030059000300030003000300030003000300030003001300030065000300030003003d0003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000d000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0003000300030003000300030003000300030029000300030003000300030003000300030003000300030003000300030003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00030003000d0003000300030003000300030003000300030003000300030003000300030003000300030003001d00030003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0003000300030003000300030003000300030007000300030003000300030003000300030003000300030003000300030003, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a216539_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hp hn
  let a := n-65537
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 65537+25*(a/25)+(a%25) = n by omega] at h
  obtain ⟨q,gt,sq,av⟩ := h (Nat.prime_def_minFac.mp hp)
  exact (hn ⟨_,ok _ q,gt,Nat.le_sqrt.mpr sq,ok _ av⟩).elim
