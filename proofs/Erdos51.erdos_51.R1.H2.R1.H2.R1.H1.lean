import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1_H2_R1

open scoped BigOperators Nat

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1_H2_R1_H2_R1.H1 := by
  intro b t hb ht hs
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_mul hb.ne_zero ht.ne',
    Finset.union_eq_left.mpr hs, Nat.prod_primeFactors_of_squarefree hb]
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hb.ne_zero)]
