import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1

-- Credit: @jacobtop-tcg

/-!
For odd `c`, the prime 2 splits off: the product over prime factors of
`2^(6b) * c` is `(1 + 2^(6b))` times the product for `c`. For odd `b`,
`2^(6b) = 64 * 4096^j` with `4096 ≡ 1 (mod 65)` and `64 ≡ -1 (mod 65)`,
so `65 ∣ 1 + 2^(6b)`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R2_H1_R1.H1 := by
  intro c b hc hb
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hc
  have hA0 : 2 ^ (6 * b) ≠ 0 := by positivity
  obtain ⟨j, hj⟩ := hb
  have hb0 : 6 * b ≠ 0 := by omega
  have h2c : ¬ 2 ∣ c := by
    intro h2
    exact (Nat.not_even_iff_odd.2 hc) (even_iff_two_dvd.2 h2)
  have h2c' : 2 ∉ c.primeFactors := fun h2 => h2c (Nat.dvd_of_mem_primeFactors h2)
  have hpf : (2 ^ (6 * b) * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hA0 hc0, Nat.primeFactors_prime_pow hb0 Nat.prime_two,
      Finset.insert_eq]
  have hfac : ∀ q, (2 ^ (6 * b) * c).factorization q =
      (Finsupp.single 2 (6 * b)) q + c.factorization q := by
    intro q
    rw [Nat.factorization_mul hA0 hc0, Nat.Prime.factorization_pow Nat.prime_two]
    rfl
  have h65 : 65 ∣ 1 + 2 ^ (6 * b) := by
    have e : 2 ^ (6 * b) = 64 * 4096 ^ j := by
      rw [hj, show 6 * (2 * j + 1) = 6 + 12 * j by ring, pow_add, pow_mul]
      norm_num
    have h4 : (4096 : ℕ) ^ j % 65 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    rw [e]
    omega
  have hrest : ∏ q ∈ c.primeFactors, (1 + q ^ (2 ^ (6 * b) * c).factorization q) =
      ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    apply Finset.prod_congr rfl
    intro q hq
    have hq2 : (2 : ℕ) ≠ q := fun h => h2c' (h ▸ hq)
    rw [hfac, Finsupp.single_apply, if_neg hq2, zero_add]
  have htwo : (2 ^ (6 * b) * c).factorization 2 = 6 * b := by
    rw [hfac, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  rw [hpf, Finset.prod_insert h2c', hrest, htwo, Nat.mul_div_cancel' h65]
