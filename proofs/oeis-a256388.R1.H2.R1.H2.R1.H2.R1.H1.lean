import OMAReductions.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

private abbrev Semi (x : ℕ) : Prop :=
  P x.minFac ∧ P (x/x.minFac) ∧ x.minFac * (x/x.minFac) = x

private theorem two (x : ℕ) (h : Semi x) : ArithmeticFunction.cardFactors x = 2 := by
  obtain ⟨a,b,e⟩ := h
  have ha := ok _ a
  have hb := ok _ b
  calc
    _ = ArithmeticFunction.cardFactors (x.minFac * (x/x.minFac)) := congrArg _ e.symm
    _ = 2 := by rw [ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
                     ArithmeticFunction.cardFactors_apply_prime ha,
                     ArithmeticFunction.cardFactors_apply_prime hb]

private abbrev Good (n p : ℕ) : Prop := P p ∧ n < p ∧ Semi (p-n) ∧ Semi (p+n)

private theorem mem (n p : ℕ) (h : Good n p) : p ∈ OMA.S_oeis_a256388.primesFor n :=
  ⟨ok _ h.1,h.2.1,two _ h.2.2.1,two _ h.2.2.2⟩

private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := (u / 65536) % 65536
  Good n p ∧ Good n q ∧ p ≠ q

-- Entries are read from the least significant end of each row.
private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (6 + 4 * (25*j + i.val)) (row >>> (32*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x009d00970089006b007f006d00e900d3009700650083006700d3007f0071006d00e5008b00b5009700530047006100530059004f005300470083006100a3007f0035002f003b002b00bf00ad003d003b002f002b00490043004f00470043003b007f0047, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00fb00d30139011b00fb00e9011900df00fb00f1010d00e900c700c100ef00e5010100bf00fb00c70133011b00df00c500df00d300f100e3010100b500a3009d00df00a300e300a700c700b30119010d0089008300d300ad00bf008b00b3009500c10083, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x016f0161014b013901f301990199016701510137015b01330139013701670133020b01df014b013d011b010f01330125013701070175011b0119010f010700fb011501070137011b00fb00ef013d01370133010f00e900e300ef00df01a3017b00f100ef, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 3) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2

theorem OMA.solution : OMA.R_oeis_a256388_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hr hn one
  let a := (n-6)/4
  obtain ⟨r,f⟩ := cover (a/25) (by omega)
  have h := f ⟨a%25,by omega⟩
  dsimp only at h
  rw [show 6 + 4 * (25*(a/25) + (a%25)) = n by omega] at h
  obtain ⟨x,y,ne⟩ := h
  obtain ⟨v,hv⟩ := Set.ncard_eq_one.mp one
  have hx := mem _ _ x
  have hy := mem _ _ y
  rw [hv, Set.mem_singleton_iff] at hx hy
  exact ne (hx.trans hy.symm)
