import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1

-- No p ^ k with p prime and k ≥ 2 lies in (1000 ^ 2, 1000 ^ 2 + 1000]: 2 ^ k ≤ p ^ k bounds k < 20, and for each
-- such k some a in the list has a ^ k ≤ 10 ^ 6 and 1001000 < (a + 1) ^ k, so p would lie strictly between a and a + 1.
-- The case k = 1 is excluded because n is not prime.

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro _ _ _ ⟨p, k, hp, _, rfl⟩ _ -
  have hp := hp.nat_prime
  have := Nat.pow_le_pow_left hp.two_le k
  have : k < 20 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (by omega)
  obtain ⟨a, -, h⟩ : ∃ a ∈ [1000, 100, 31, 15, 10, 7, 5, 4, 3, 2], a ^ k ≤ 10 ^ 6 ∧ 1001000 < a.succ ^ k := by
    interval_cases k <;> simp_all
  rcases le_or_gt p a with g | g <;> have := Nat.pow_le_pow_left g k <;> omega
