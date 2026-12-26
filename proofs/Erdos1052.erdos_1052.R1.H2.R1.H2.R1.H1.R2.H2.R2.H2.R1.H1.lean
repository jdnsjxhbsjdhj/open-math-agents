import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R2.H2.R1
-- Credit: @derek1403
-- For a unitary perfect n, the product over p | n of (1 + p^(v_p n)) equals 2n. Here 19 and q
-- both divide n exactly once, so the factors 1 + 19 = 20 and 1 + q appear in that product:
-- 20 (1 + q) divides 2n, hence 10 (1 + q) divides n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H2_R2_H2_R1.H1
  intro n hn h19 h192 q hq hq19 hfq
  have hpos : 0 < n := hn.2
  have hp19 : Nat.Prime 19 := by norm_num
  have hf19 : n.factorization 19 = 1 := by
    have h1 := (hp19.pow_dvd_iff_le_factorization hpos.ne').mp (by rw [pow_one]; exact h19 : 19 ^ 1 ∣ n)
    have h2 : ¬ 2 ≤ n.factorization 19 :=
      fun h => h192 ((hp19.pow_dvd_iff_le_factorization hpos.ne').mpr h)
    omega
  have hm19 : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp19, h19, hpos.ne'⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ hm19] at hprod
  have hq' : q ∈ n.primeFactors.erase 19 := Finset.mem_erase.mpr ⟨hq19, hq⟩
  rw [← Finset.mul_prod_erase _ _ hq', hf19, hfq] at hprod
  have hd : 2 * (10 * (1 + q)) ∣ 2 * n := by
    rw [← hprod]
    exact ⟨∏ x ∈ (n.primeFactors.erase 19).erase q, (1 + x ^ n.factorization x), by ring⟩
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
