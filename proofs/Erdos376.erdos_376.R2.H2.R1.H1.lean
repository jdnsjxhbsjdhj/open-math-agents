import OMAReductions.R_Erdos376_erdos_376_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2_H2_R1.H1 := by
  intro k n hn digits hdvd
  have digit (i : ℕ) : n / 7 ^ i % 7 ≤ 3 := by
    by_cases hi : i < k
    · exact digits i hi
    · have h : n < 7 ^ i := hn.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
      simp [Nat.div_eq_of_lt h]
  -- Doubling any initial block of low digits produces no carry.
  have block (i : ℕ) : n % 7 ^ i + n % 7 ^ i < 7 ^ i := by
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      rw [pow_succ, Nat.mod_mul]
      have bound := Nat.mul_le_mul_left (7 ^ i) (digit i)
      omega
  have hp : Nat.Prime 7 := by decide
  have pos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hdvd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _)] at pos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp pos
  exact (Nat.not_le_of_lt (block i)) (Finset.mem_filter.mp hi).2
