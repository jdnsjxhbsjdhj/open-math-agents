import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1

-- Step Erdos1052.erdos_1052.R4.H1.R3.H3.R1.H1.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R3.H3.R1.H1.R2.H3.R1
-- Credit: @derek1403
-- Take q-adic valuations of prod (1 + r^e) = 2n (balance_eq of reduction Erdos1052.erdos_1052.R4).
-- If only r = 2q - 1 (exponent 1) had q dividing 1 + r^e, the left side would have valuation
-- v_q(2q) = v_q(2) + 1, while the right side has v_q(2) + e_q with e_q >= 2.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1.H1
  intro n hn q hq he h1
  have hpos : 0 < n := hn.2
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hmem : 2 * q - 1 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h1]; exact one_ne_zero
  by_contra hcon
  push_neg at hcon
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hv : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization q =
      (2 * n).factorization q := by rw [hbal]
  rw [Nat.factorization_prod (fun x _ => by omega), Nat.factorization_mul two_ne_zero hpos.ne',
    Finsupp.add_apply] at hv
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply] at hv
  rw [Finset.sum_eq_single (2 * q - 1)] at hv
  · rw [h1, pow_one, show 1 + (2 * q - 1) = 2 * q by have := hqp.two_le; omega,
      Nat.factorization_mul two_ne_zero hqp.ne_zero, Finsupp.add_apply,
      hqp.factorization_self] at hv
    omega
  · intro r hr hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hcon r hr hne (by rw [add_comm]; exact hd)
  · intro h; exact absurd hmem h
