import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1_H2_R1.H1 := by
  intro a b x y ha hb hx hy h
  refine Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero fun p => ?_
  have e := congrArg (fun n : ℕ => n.factorization p) h
  simp only [Nat.factorization_mul ha.ne_zero (pow_ne_zero 2 hx.ne'),
    Nat.factorization_mul hb.ne_zero (pow_ne_zero 2 hy.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e
  have h₁ := ha.natFactorization_le_one p
  have h₂ := hb.natFactorization_le_one p
  omega
