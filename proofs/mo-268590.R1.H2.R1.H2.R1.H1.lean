import OMAReductions.R_mo_268590_R1_H2_R1_H2_R1

-- Step mo-268590.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-268590.R1.H2.R1.H2.R1
-- Credit: @xmx-114514

private lemma next_power {b n k : ℕ} (hb : 1 < b)
    (hd : Odd (Nat.digits b n).length) (hk : Odd k) (h : b ^ k ≤ n) :
    b ^ (k + 1) ≤ n := by
  have hlt := (Nat.lt_digits_length_iff hb n).mpr h
  apply (Nat.lt_digits_length_iff hb n).mp
  obtain ⟨i, hi⟩ := hd
  obtain ⟨j, hj⟩ := hk
  omega

-- The digit-length assumptions alone force N >= 3^8.
private lemma lower_bound {N b : ℕ} (hb : 2 ≤ b) (hlen : 9 ≤ (Nat.digits b N).length)
    (hodd : ∀ i < 3, Odd (Nat.digits (b + i) N).length) : 6561 ≤ N := by
  have h8 : b ^ 8 ≤ N := (Nat.lt_digits_length_iff hb N).mp hlen
  by_cases h : b = 2
  · subst b
    have h2 : Odd (Nat.digits 2 N).length := hodd 0 (by decide)
    have h3 : Odd (Nat.digits 3 N).length := hodd 1 (by decide)
    have h4 : Odd (Nat.digits 4 N).length := hodd 2 (by decide)
    have h729 := next_power (by decide) h3 (k := 5) (by decide) (le_trans (by decide) h8)
    have h1024 := next_power (by decide) h2 (k := 9) (by decide) (le_trans (by decide) h729)
    have h4096 := next_power (by decide) h4 (k := 5) (by decide) (le_trans (by decide) h1024)
    exact next_power (by decide) h3 (k := 7) (by decide) (le_trans (by decide) h4096)
  · exact le_trans (Nat.pow_le_pow_left (show 3 ≤ b by omega) 8) h8

theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H2_R1.H1 := by
  intro N b hN hb hlen hodd
  have := lower_bound hb hlen hodd
  omega
