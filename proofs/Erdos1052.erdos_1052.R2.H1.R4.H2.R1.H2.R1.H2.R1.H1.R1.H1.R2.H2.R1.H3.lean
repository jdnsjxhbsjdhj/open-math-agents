import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1
-- Credit: @derek1403
-- Take the 2-adic valuation of the identity prod (1 + p^e) = 2n (lemmas of reduction
-- Erdos1052.erdos_1052.R2). The factor at p = 2 is odd; the odd primes split by e = 1 or e >= 2.

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H3
  intro n hn
  dsimp only
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hv : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hsum]
  rw [Nat.factorization_prod (fun x _ => by omega), Nat.factorization_mul two_ne_zero hpos.ne',
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at hv
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply] at hv
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2)] at hv
  have h2zero : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≠ 2),
      (1 + p ^ n.factorization p).factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hpm, hp2⟩ := Finset.mem_filter.mp hp
    push_neg at hp2
    subst hp2
    apply Nat.factorization_eq_zero_of_not_dvd
    have he : 1 ≤ n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)
    intro h
    have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (n.primeFactors.filter (fun p => p ≠ 2))
    (fun p => n.factorization p = 1), Finset.filter_filter, Finset.filter_filter] at hv
  have hS : ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p).factorization 2 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hT : n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ n.factorization p = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) := by
    apply Finset.filter_congr
    intro p hp
    have : 1 ≤ n.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hS, hT, h2zero] at hv
  omega
