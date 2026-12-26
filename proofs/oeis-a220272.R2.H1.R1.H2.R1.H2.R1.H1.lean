import OMAReductions.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  0 < p ∧ 0 < n-p^2 ∧ n = p^2+(n-p^2) ∧ P (2*p*(n-p^2)-1)

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (456+3*(25*j+i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x000600020005000900030003000c000200020002000500060002000300030003000500050002000200030006000200030006, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00050002000200050002000b000e0002000900020005000500020002000600060002000300020003000300020002000e0005, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 2) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1

theorem OMA.solution : OMA.R_oeis_a220272_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr
  let a := (n-456)/3
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 456+3*(25*(a/25)+(a%25)) = n by omega] at h
  exact ⟨_,_,h.1,h.2.1,h.2.2.1,ok _ h.2.2.2⟩
