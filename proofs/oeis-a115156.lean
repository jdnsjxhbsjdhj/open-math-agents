import OMAStatements.S_oeis_a115156

open OMA.S_oeis_a115156 ArithmeticFunction

private theorem mersenne_weight (n : ℕ) : s2 (2^n - 1) = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2 : ℕ)^n := by positivity
    have he : 2^(n+1)-1 = 2*(2^n-1)+1 := by rw [pow_succ]; omega
    unfold s2
    rw [he, Nat.digits_eq_cons_digits_div (by decide) (by omega),
      show (2*(2^n-1)+1)%2 = 1 by omega, show (2*(2^n-1)+1)/2 = 2^n-1 by omega]
    simpa [s2] using congrArg Nat.succ ih

private theorem weight_shift (m : ℕ) (hm : m ≠ 0) (k : ℕ) : s2 (m*2^k) = s2 m := by
  unfold s2
  rw [mul_comm m (2^k), Nat.digits_base_pow_mul (by decide) (by omega), List.filter_append]
  simp

-- The all-ones word already has the right binary weight. Its prime
-- factors are all at least two, so the missing multiplicity is nonnegative.
theorem OMA.solution : type_of% @OMA.S_oeis_a115156.main := by
  intro n hn
  let w := 2^n-1
  have hw : w ≠ 0 := by
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : n ≠ 0)
    unfold w
    omega
  have hle : cardFactors w ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [cardFactors_apply]
    exact (List.pow_card_le_prod w.primeFactorsList 2
      (fun _ h => (Nat.prime_of_mem_primeFactorsList h).two_le)).trans
      ((Nat.prod_primeFactorsList hw).le.trans (Nat.sub_le _ _))
  refine ⟨w * 2^(n - cardFactors w), ?_, ?_⟩
  · rw [weight_shift w hw]
    exact mersenne_weight n
  · rw [cardFactors_mul hw (by positivity), cardFactors_pow,
      show cardFactors 2 = 1 by decide +kernel, mul_one, Nat.add_sub_of_le hle]
