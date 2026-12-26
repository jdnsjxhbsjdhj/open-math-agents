import OMAReductions.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P n → p%2=0 ∧ 0<p ∧ p≤n ∧ P (p*n+1)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (5301+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x00000000000a0000000000000000000000000000000000000000000000000000000800000000000000000000000200000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0000000000000006000000000000000000000000000000000000000000000000000000020000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0000000200000000000000000000000600000000000000000000000600000000000000000000000800000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x000000000000000000000000000c000000060000000000000006000000000000000000000006000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0000002200000000000000000000000400000002000000000000000a00000000000000000000000600000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x00000000000000000000000000000000000000000000000000000000000000000000001400000000000000160000000e0000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000000000000000000100000000e000000000000000000000000000000000000000000000018000000000000000400000002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000040000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x00000000000c000000000000000400000000000000000000000a000000000000000000000004000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0000000000000000000000000000000000000006000000000000000000000000000000000000000600000000000000000000, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_oeis_a330775_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hp
  obtain ⟨r,f⟩ := cover ((n-5301)/25) (by omega)
  have h := f ⟨(n-5301)%25,by omega⟩
  dsimp only at h
  rw [show 5301+25*((n-5301)/25)+(n-5301)%25 = n by omega] at h
  obtain ⟨a,b,c,d⟩ := h (Nat.prime_def_minFac.mp hp)
  exact ⟨_,Nat.even_iff.mpr a,b,c,ok _ d⟩
