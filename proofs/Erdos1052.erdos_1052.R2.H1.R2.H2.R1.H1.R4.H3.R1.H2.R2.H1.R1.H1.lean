import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1.H2.R2.H1.R1
-- Credit: @derek1403
-- The unitary divisor sum is the product of 1 + q^e over the prime powers q^e of n, and it
-- equals 2n (lemmas of reduction Erdos1052.erdos_1052.R2). For a selected q, e is odd, so
-- q + 1 divides q^e + 1; q is odd (q = 2 would force p to divide 3), so 2p divides q + 1.

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1_H2_R2_H1_R1.H1
  intro n p hn hp hp8
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← hsum]
  have hsub : n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1) ⊆
      n.primeFactors := Finset.filter_subset _ _
  have hfac : ∀ q ∈ n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1),
      2 * p ∣ 1 + q ^ n.factorization q := by
    intro q hq
    obtain ⟨hqmem, hodd, hpq⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.le_of_dvd (by norm_num) hpq
      omega
    have hqodd : Odd q := hqp.eq_two_or_odd'.resolve_left hq2
    have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    have h2p : 2 * p ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd hqodd.add_one.two_dvd hpq
    have hdiv : q + 1 ∣ q ^ n.factorization q + 1 ^ n.factorization q :=
      Odd.nat_add_dvd_pow_add_pow q 1 (Nat.odd_iff.mpr hodd)
    rw [one_pow, add_comm (q ^ n.factorization q) 1] at hdiv
    exact h2p.trans hdiv
  calc (2 * p) ^ (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1)).card
        = ∏ _q ∈ n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1), (2 * p) :=
          (Finset.prod_const _).symm
    _ ∣ ∏ q ∈ n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ p ∣ q + 1),
          (1 + q ^ n.factorization q) := Finset.prod_dvd_prod_of_dvd _ _ hfac
    _ ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
