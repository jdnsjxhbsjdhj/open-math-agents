import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @derek1403
-- Compare 3-adic valuations of both sides. Every counted prime p adds at least 1 through
-- 1 + p on the left; the right side has valuation v3(c) plus at most 1 from the primes of S.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1
  intro c a U S hc hS h
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by decide)
  have hP : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  have hQ : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hR : 2 * (2 ^ a * c) ≠ 0 := by positivity
  have hU : U ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact (mul_ne_zero hR hP) h.symm
  have hv : (U * ∏ p ∈ S, (1 + p)).factorization 3 =
      (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 3 := by rw [h]
  rw [Nat.factorization_mul hU hQ, Nat.factorization_mul hR hP,
    Nat.factorization_prod (fun p _ => by omega),
    Nat.factorization_prod (fun p hp => (hS p hp).ne_zero),
    Nat.factorization_mul two_ne_zero (by positivity),
    Nat.factorization_mul (by positivity) hc0] at hv
  simp only [Finsupp.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply] at hv
  have h2 : (2 : ℕ).factorization 3 = 0 := by
    rw [Nat.prime_two.factorization]; simp
  have h2a : (2 ^ a).factorization 3 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, h2, smul_zero]
  have hS3 : ∑ p ∈ S, p.factorization 3 ≤ 1 := by
    have : ∑ p ∈ S, p.factorization 3 = ∑ p ∈ S, if p = 3 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hS p hp).factorization, Finsupp.single_apply]
    rw [this, Finset.sum_ite_eq']
    split_ifs <;> omega
  have hcount : (S.filter (fun p => 3 ∣ 1 + p)).card ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p _
    split_ifs with hd
    · exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp hd
    · exact Nat.zero_le _
  rw [h2, h2a] at hv
  omega
