import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1_H2_R1

open Erdos367

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1_H2_R1.H1 := by
  intro m hm
  have hprod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  rw [B, Nat.support_factorization, Finset.prod_filter, Nat.radical_eq_prod_primeFactors,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
      apply Finset.prod_le_prod'
      intro p hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      split_ifs with h
      · rw [← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)
      · rw [one_mul, show m.factorization p = 1 by omega, pow_one]
    _ = m ^ 2 := by rw [Finset.prod_pow, hprod]
