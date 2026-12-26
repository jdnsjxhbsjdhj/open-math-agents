import OMAReductions.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P p ∧ P (2*n-p) ∧ p%6=5 ∧ (2*n-p)%6=5 ∧ p+(2*n-p)=2*n

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (455+6*(25*j+i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00050005000b000b0029001d001100050005001d001100050005000b000b00050017000b00050011000500050005000b0017, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 1) : Covered k := by
  interval_cases k
  · exact block0

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr _ _
  let a := (n-455)/6
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 455+6*(25*(a/25)+(a%25)) = n by omega] at h
  exact ⟨_,_,ok _ h.1,ok _ h.2.1,h.2.2⟩
