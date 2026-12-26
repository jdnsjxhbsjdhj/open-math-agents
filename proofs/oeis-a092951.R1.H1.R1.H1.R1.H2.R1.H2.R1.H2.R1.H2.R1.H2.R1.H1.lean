import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  n%2 = 0 → 1 ≤ p ∧ p ≤ n ∧ p%2=1 ∧ P (2*n+p^2)

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (651+1*(25*j+i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00000005000000170000001b000000050000000700000009000000070000000100000027000000030000000b000000210000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00030000000f000000130000000f00000005000000010000000f000000010000000b00000003000000010000000500000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0000001500000003000000070000001500000001000000010000000300000003000000130000000900000001000000050000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x00070000000f000000010000000100000003000000010000000b000000030000000500000005000000150000000500000001, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0000000100000003000000030000000b0000000900000005000000050000000900000009000000110000000f000000070000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0001000000010000000300000003000000050000001b00000005000000050000001b00000007000000070000000900000001, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 6) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5

theorem OMA.solution : OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr _
  let a := (n-651)/1
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 651+1*(25*(a/25)+(a%25)) = n by omega] at h
  specialize h hr
  exact ⟨_,h.1,h.2.1,h.2.2.1,ok _ h.2.2.2⟩
