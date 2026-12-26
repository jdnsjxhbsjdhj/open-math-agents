import OMAStatements.S_mo_123718

open OMA.S_mo_123718

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_123718.main := by
  have hcoprime (k e : ℕ) (he : e ≠ 0) :
      Nat.Coprime (2 ^ k) (mersenne e) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_comm, Nat.coprime_two_right]
    exact mersenne_odd.mpr he
  have hperfect (n : ℕ) (hn : 1 ≤ n)
      (hp : Nat.Prime (2 ^ (2 * n - 1) - 1)) :
      Nat.Perfect (kmPrefactor n) := by
    let k := 2 * n - 2
    have he : k + 1 = 2 * n - 1 := by dsimp [k]; omega
    let m := mersenne (k + 1)
    have hm : Nat.Prime m := by simpa only [m, mersenne, he] using hp
    have hsum : (∑ d ∈ m.divisors, d) = 1 + m := by
      rw [hm.divisors, Finset.sum_pair hm.ne_one.symm]
    have hgeom : (∑ i ∈ Finset.range (k + 1), (2 : ℕ) ^ i) = m := by
      have h := geom_sum_mul_add (1 : ℕ) (k + 1)
      simp only [Nat.reduceAdd, mul_one] at h
      dsimp [m, mersenne]
      omega
    have hpos : 0 < (2 : ℕ) ^ k * m := Nat.mul_pos (by positivity) hm.pos
    unfold kmPrefactor
    rw [← he]
    change Nat.Perfect (2 ^ k * m)
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos,
      (hcoprime k (k + 1) (by omega)).sum_divisors_mul,
      ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, hgeom, hsum,
      add_comm 1 m, show m + 1 = 2 ^ (k + 1) from succ_mersenne _,
      pow_succ]
    ac_rfl
  have b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have b6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, b5, Nat.choose]
  have b7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have b8 : bernoulli' 8 = -1 / 30 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, b5, b6, b7, Nat.choose]
  have b9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have b10 : bernoulli' 10 = 5 / 66 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, b5, b6, b7, b8, b9, Nat.choose]
  have b11 : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have b12 : bernoulli' 12 = -691 / 2730 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, b5, b6, b7, b8, b9, b10, b11,
      Nat.choose]
  refine ⟨?_, ?_, ?_, ?_, hperfect, ?_⟩
  · norm_num [bPOrder, kmPrefactor, bernoulli, b6, b8, b10, b12] <;> decide
  · norm_num [jOrder, bernoulli, b6, b8, b10, b12] <;> decide
  · norm_num [bPOrder, kmPrefactor, bernoulli, b6, b8, b10, b12] <;> decide
  · intro n hn
    have h₂ : 2 ≤ 2 * n - 2 := by omega
    have h₃ : 3 ≤ 2 * n - 1 := by omega
    have h₄ : 4 ∣ (2 : ℕ) ^ (2 * n - 2) := by
      exact pow_dvd_pow 2 h₂
    have ha : 4 ≤ (2 : ℕ) ^ (2 * n - 2) := by
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) h₂
    have hb : 8 ≤ (2 : ℕ) ^ (2 * n - 1) := by
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) h₃
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold bPOrder kmPrefactor
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h₄ _) _
    · unfold bPOrder kmPrefactor
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact hcoprime _ _ (by omega)
    · unfold kmPrefactor
      exact Nat.mul_le_mul ha (show 7 ≤ 2 ^ (2 * n - 1) - 1 by omega)
  · exact ⟨hperfect 2 (by decide) (by decide), hperfect 3 (by decide) (by decide),
      hperfect 4 (by decide) (by decide)⟩
