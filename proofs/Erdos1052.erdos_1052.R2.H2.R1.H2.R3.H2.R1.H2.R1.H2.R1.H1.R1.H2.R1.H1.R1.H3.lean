import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @derek1403
-- If a prime p other than 3 divides 2^a + 1, then 1 + p is not a power of two: otherwise
-- p = 2^k - 1 with k >= 3, 2^k = 1 mod p, so p divides 2^(a mod k) + 1, which is positive and
-- smaller than p. Hence every such prime gives an odd factor at least 3, the odd part of the
-- product is at least 3^(number of primes other than 3), and that beats the count.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3
  intro a d c _ hc
  have key : ∀ p ∈ c.primeFactors, p ≠ 3 → 3 ≤ ordCompl[2] (1 + p) := by
    intro p hp hp3
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ 2 ^ a + 1 := (Nat.dvd_of_mem_primeFactors hp).trans hc
    have hno : ¬ 2 ∣ ordCompl[2] (1 + p) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    have hpos : 0 < ordCompl[2] (1 + p) := Nat.ordCompl_pos 2 (by omega)
    by_contra hlt
    have h1 : ordCompl[2] (1 + p) = 1 := by omega
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [h1, mul_one] at hsplit
    set k := (1 + p).factorization 2 with hk
    have hp2 := hpp.two_le
    have hk3 : 3 ≤ k := by
      by_contra hk3
      interval_cases k <;> omega
    have hmod : 2 ^ a + 1 ≡ 2 ^ (a % k) + 1 [MOD p] := by
      have e1 : 2 ^ k ≡ 1 [MOD p] := by
        unfold Nat.ModEq
        rw [hsplit, Nat.add_mod_right]
      have e2 : 2 ^ a = (2 ^ k) ^ (a / k) * 2 ^ (a % k) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [e2]
      have e3 := (e1.pow (a / k)).mul_right (2 ^ (a % k))
      rw [one_pow, one_mul] at e3
      exact e3.add_right 1
    have hdvd : p ∣ 2 ^ (a % k) + 1 :=
      Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpd))
    have hr : a % k < k := Nat.mod_lt _ (by omega)
    have hle : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hkk : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h4 : 4 ≤ 2 ^ (k - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 := Nat.le_of_dvd (by positivity) hdvd
    omega
  have hmulti : ∀ s : Finset ℕ,
      ordCompl[2] (∏ p ∈ s, (1 + p)) = ∏ p ∈ s, ordCompl[2] (1 + p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hge1 : ∀ x, 1 ≤ ordCompl[2] (1 + x) := fun x => Nat.ordCompl_pos 2 (by omega)
  have hA : ∏ _p ∈ c.primeFactors.erase 3, 3 ≤ ∏ p ∈ c.primeFactors.erase 3, ordCompl[2] (1 + p) :=
    Finset.prod_le_prod' (fun p hp =>
      key p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
  have hB : ∏ p ∈ c.primeFactors.erase 3, ordCompl[2] (1 + p) ≤
      ∏ p ∈ c.primeFactors, ordCompl[2] (1 + p) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 3 _) (fun x _ _ => hge1 x)
  have hC : ∏ p ∈ c.primeFactors, ordCompl[2] (1 + p) ≤
      ordCompl[2] ((1 + d) * ∏ p ∈ c.primeFactors, (1 + p)) := by
    rw [Nat.ordCompl_mul, hmulti]
    exact Nat.le_mul_of_pos_left _ (hge1 d)
  rw [Finset.prod_const] at hA
  have hD : (c.primeFactors.erase 3).card < 3 ^ (c.primeFactors.erase 3).card :=
    Nat.lt_pow_self (by norm_num)
  have hE : c.primeFactors.card - 1 ≤ (c.primeFactors.erase 3).card :=
    Finset.pred_card_le_card_erase
  omega
