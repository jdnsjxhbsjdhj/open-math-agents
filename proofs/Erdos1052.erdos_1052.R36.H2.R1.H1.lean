import OMAReductions.R_Erdos1052_erdos_1052_R36_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R36_H2_R1.H1 := by
  intro p e hp he
  by_cases h : p = 2
  · subst p
    have hd : 2 ∣ 2 ^ e := dvd_pow_self _ he.ne'
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 1 + 2 ^ e by omega)]
  have ho := hp.eq_two_or_odd.resolve_left h
  have hs (k : ℕ) : ∃ t : ℕ, p ^ (2 * k) = 1 + 2 * (1 + p) * t := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨a, ha⟩ := Nat.odd_iff.mpr ho
      refine ⟨a + p ^ 2 * t, ?_⟩
      rw [Nat.mul_succ, pow_add, ht, ha]
      ring
  by_cases hx : p % 4 = 3 ∧ Odd e
  · simp only [hx, and_self, not_true_eq_false, and_false, if_false, if_true, zero_add]
    obtain ⟨k, hk⟩ := hx.2
    obtain ⟨t, ht⟩ := hs k
    have heq : 1 + p ^ e = (1 + p) * (2 * (t * p) + 1) := by
      rw [hk, pow_succ, ht]
      ring
    rw [heq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * (t * p) + 1 by omega), add_zero]
  simp only [hx, h, ne_eq, not_false_eq_true, and_self, if_true, if_false, add_zero]
  have hm : p ^ e % 4 = 1 := by
    rcases Nat.even_or_odd e with heven | hodd
    · obtain ⟨k, hk⟩ := heven
      obtain ⟨t, ht⟩ := hs k
      obtain ⟨a, ha⟩ := Nat.odd_iff.mpr ho
      rw [hk, ← two_mul, ht, ha, show 2 * (1 + (2 * a + 1)) * t = 4 * ((a + 1) * t) by ring]
      omega
    · have hn : p % 4 ≠ 3 := fun hh => hx ⟨hh, hodd⟩
      rw [Nat.pow_mod, show p % 4 = 1 by omega, one_pow]
      decide
  have hd := Nat.prime_two.pow_dvd_iff_le_factorization (n := 1 + p ^ e) (k := 2) (by omega)
  have hl := Nat.prime_two.factorization_pos_of_dvd (n := 1 + p ^ e) (by omega) (by omega)
  norm_num at hd
  omega
