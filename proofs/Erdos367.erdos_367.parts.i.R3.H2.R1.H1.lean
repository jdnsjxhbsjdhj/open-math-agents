import OMAReductions.R_Erdos367_erdos_367_parts_i_R3_H2_R1

-- Step Erdos367.erdos_367.parts.i.R3.H2.R1.H1: hypothesis H1 of reduction Erdos367.erdos_367.parts.i.R3.H2.R1
-- Credit: @derek1403
-- Compare prime by prime: with e the exponent of p in m, the left side has p^(e+2) when e is at
-- least 2 and p^2 when e = 1, and the right side has p^(2e).

theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1.H1
  intro m hm
  have hm0 : m ≠ 0 := by omega
  unfold Erdos367.B
  rw [Nat.support_factorization, Finset.prod_filter]
  have key : m ^ 2 = ∏ p ∈ m.primeFactors, (p ^ m.factorization p) ^ 2 := by
    rw [Finset.prod_pow]
    congr 1
    conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm0]
    rfl
  rw [key, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ m.factorization p :=
    hpp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
  split_ifs with h
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hpp.pos (by omega)
  · have h1 : m.factorization p = 1 := by omega
    rw [h1]
    simp
