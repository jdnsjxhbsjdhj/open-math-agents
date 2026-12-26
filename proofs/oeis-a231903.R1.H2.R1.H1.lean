import OMAReductions.R_oeis_a231903_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev PairOK (n p : ℕ) : Prop :=
  p < n ∧ 3 < p ∧ p < n-p ∧ P p ∧ P (n-p)

private theorem mem (n p : ℕ) (h : PairOK n p) :
    p ∈ (Finset.range n).filter (fun t => 3 < t ∧ t < n-t ∧ t.Prime ∧ (n-t).Prime) := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a,b,c,ok _ d,ok _ e⟩

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := (u / 65536) % 65536
  PairOK n p ∧ PairOK n q ∧ p ≠ q

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (64 + 2 * (25*j + i.val)) (row >>> (32*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x000b0005000d00070007000500110005001f0007000d00050011000b001f0013000d0007000b00050013000d000b000700110005000d0007000b00050017000b000d00070007000500110005000d0007000b00050011000b001f000700070005000b0005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x000b00050017000b001300070007000500110005002b000d000d000b0011000b0013000700070005000b0005001f000d000b000700170005001f00070013000500170011001f00130011000d0011000b0013000d000b0007000b0005000d000700070005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0013000d000d000b0011000b000d000700070005000b0005001300070007000500110005001f000d000d000b0011000b001f000700070005000b0005001f0013000d0007000b00050013000d000b000700170005000d0007000b0005001d0011000d0007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x000b0005001f00130011000700110005001f000d000d000b0011000b0013000700070005000b00050013000d000b0007000b0005000d000700070005002900050013000700110005002f001d001f000d0017000b001d0017001300070011000500170011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x00130005001d00110025001f0017000d0017000b001f001300110007001100050013000d000d000b0017000b000d00070007000500110005000d0007000b00050011000b0025000700070005000b0005002b001f000d0007000b0005002b0025000d0007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x001f000d000b0007000b00050013000700070005002900050013000d0011000b0035001d000d0007000b0005001d0017001f00070013000500170011003d00130011000d0011000b0013000d000b0007000b0005000d00070007000500170005001f0007, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 6) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5

theorem OMA.solution : OMA.R_oeis_a231903_R1_H2_R1.H1 := by
  intro n hl hu he _ one
  have he' := Nat.even_iff.mp he
  let a := (n-64)/2
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 64 + 2 * (25*(a/25) + (a%25)) = n by omega] at h
  obtain ⟨x,y,ne⟩ := h
  unfold OMA.S_oeis_a231903.numReps at one
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp one
  have hx := mem _ _ x
  have hy := mem _ _ y
  rw [hv, Finset.mem_singleton] at hx hy
  exact ne (hx.trans hy.symm)
