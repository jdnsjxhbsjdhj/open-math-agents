import OMAStatements.S_oeis_a356493

open Matrix OMA.S_oeis_a356493 Nat Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a356493.main := by
  intro n
  by_cases h : n < 4
  · interval_cases n <;> [skip; skip; rw [a, eta_fin_two (toep 2)]; rw [a, eta_fin_three (toep 3)]] <;>
      simp [a, toep, nth_prime_zero_eq_two, nth_prime_one_eq_three, nth_prime_two_eq_five] <;>
      decide +kernel
  rw [iff_false_right (by omega)]
  intro p
  have o k (_ : 0 < k) :=
    ((prime_nth_prime k).odd_of_ne_two (by grind [add_two_le_nth_prime])).natCast_zmod_two
  have e : a n = 2 := by
    rw [← p.even_iff, ← ZMod.natCast_eq_zero_iff_even,
      ← det_zero_of_row_eq (M := (toep n).map ((↑) : ℕ → ZMod 2)) (i := ⟨1, by omega⟩)
        (j := ⟨2, by omega⟩) (by simp) ?_, a, permanent, det_apply]
    · push_cast
      exact sum_congr rfl fun σ _ => by
        cases Int.units_eq_one_or σ.sign <;> simp [*, CharTwo.neg_eq]
    ext k
    simp [toep]
    rw [o, o] <;> omega
  have t : _ ≤ a n := single_le_sum (by simp) (mem_univ 1)
  simp [toep] at t
  have := Nat.lt_pow_self (n := n) (prime_nth_prime (n - 1)).one_lt
  omega
