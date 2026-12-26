import OMAReductions.R_mo_268590_R1_H2_R1_H1_R1

-- Step mo-268590.R1.H2.R1.H1.R1.H1
-- Credit: @qwe75983

theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H1_R1.H1 := by
  intro N b hN hb hlen
  have hsmall : N < b ^ 4 :=
    hN.trans_lt ((by decide : 300 < 6 ^ 4).trans_le (Nat.pow_le_pow_left hb 4))
  have : (Nat.digits b N).length ≤ 4 :=
    (Nat.digits_length_le_iff (by omega : 1 < b) N).mpr hsmall
  omega
