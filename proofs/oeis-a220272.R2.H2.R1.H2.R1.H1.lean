import OMAReductions.R_oeis_a220272_R2_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n-p^2
  n%3 ≠ 0 → ¬P (2*n-3) → 0<p ∧ 0<q ∧ n=p^2+q ∧ P (2*p*q-1)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (153+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0000000000000000000300030000000000020000000000020000000300060000000300000000000000000000000000020000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0000000000000007000000040000000000030000000000000002000000000004000000000002000000040000000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0003000000000003000000000000000200000000000000000009000200000000000000000004000300000000000400000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0000000000020000000300000000000000030000000900000000000400030000000300000000000000000000000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00020000000000040000000000030000000300030000000400050000000000000000000400020000000300000000000a0000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0000000000000007000000000003000000000006000200000000000700000000000000000004000000000006000000000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0000000300000000000000000000000600020000000000040000000400030000000000000000000000030000000000050000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0000000000040003000000000002000000070000000000060000000000000005000000040002000000000000000000040000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0000000200000007000000000000000500000000000200000000000200000004000000000003000500000000000400000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0000000300000000000300020000000000020000000300040000000700000000000000020000000300000000000000020000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00050000000400050000000300000000000300050000000000000000000000000000000a0002000000000000000000070005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0003000200000004000300000003000000000000000000000000000300000007000400000003000000000000000000000000, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a220272_R2_H2_R1_H2_R1.H1 := by
  intro n hl hu hp ht
  obtain ⟨r,f⟩ := cover ((n-153)/25) (by omega)
  have h := f ⟨(n-153)%25,by omega⟩
  dsimp only at h
  rw [show 153+25*((n-153)/25)+(n-153)%25 = n by omega] at h
  obtain ⟨a,b,c,d⟩ := h hp (mt Nat.prime_def_minFac.mpr ht)
  exact ⟨_,_,a,b,c,ok _ d⟩
