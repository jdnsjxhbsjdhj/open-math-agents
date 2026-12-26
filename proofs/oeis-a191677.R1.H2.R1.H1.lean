import OMAReductions.R_oeis_a191677_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  1 < n → ¬ P n → ¬ 3 ∣ n → P p ∧ p ∣ n ∧ ¬ ((p-1) ∣ (n-1) ∧ p ∣ (n/p-1))

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (1 + 2*(25*j + i.val)) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0007000200020002000200020002000500020002000200020005000200020002000200020002000200020002000200020002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x0002000200050002000700020002000500020002000200070002000200020002000200050002000200020002000500020002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x000200020005000b0002000200020002000700020002000200050002000b0007000200050002000200020002000200020002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000200020002000200020002000b00050002000200020002000500020002000d000200020002000700020002000500020002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0002000d000500020002000200020005000200020002000200020002000d00020007000500020002000b0002002900070002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x000d0002000500020002001100070002000200020002000200050002000200020002000500020002000700020002000b0002, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 6) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5

theorem OMA.solution : OMA.R_oeis_a191677_R1_H2_R1.H1 := by
  intro n hl hu hn ho ht hall
  have hodd := Nat.odd_iff.mp ho
  let a := (n-1)/2
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 1 + 2*(25*(a/25) + (a%25)) = n by omega] at h
  obtain ⟨prime,dvd,bad⟩ := h hl (fun e => hn (ok n e)) ht
  exact bad (hall _ (ok _ prime) dvd)
