import OMAReductions.R_oeis_a164958_R1

section
open Finset Nat Filter OMA.S_oeis_a164958

theorem OMA.solution : OMA.R_oeis_a164958_R1.H1 := by
  intro k hk M
  by_contra! h
  obtain ⟨D, hd, e⟩ : ∃ D : ℝ, 0 ≤ D ∧ D*(k-1) = k*M :=
    ⟨_, by positivity, div_mul_cancel₀ _ (by linarith)⟩
  have key : ∀ y : ℕ, ∑ p ∈ primesLE y, (1:ℝ)/p + D/y ≤ D*k := by
    refine fun y => Nat.strong_induction_on y fun y ih => ?_
    rcases y.eq_zero_or_pos with rfl | hy
    · simp; positivity
    set z := ⌊(y:ℝ)/k⌋₊
    have lz : (z:ℝ) ≤ y/k := Nat.floor_le (by positivity)
    have zy : z < y := by exact_mod_cast lz.trans_lt (div_lt_self (by positivity) hk)
    have sub := primesLE_mono zy.le
    have : ∑ p ∈ primesLE y \ primesLE z, (1:ℝ)/p ≤ M*(k/y) := by
      refine (sum_le_card_nsmul _ _ (k/y) fun p hp => ?_).trans ?_
      · obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
        have hp := prime_of_mem_primesLE h1
        have hlt : (y:ℝ)/k < p := not_le.1 fun h' => h2 (mem_primesLE.2 ⟨Nat.le_floor h', hp⟩)
        have := hp.pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [(div_lt_iff₀ (by positivity)).1 hlt]
      · rw [nsmul_eq_mul, card_sdiff_of_subset sub]
        gcongr
        simp only [primesLE_card_eq_primeCounting]
        exact h y
    have de : M*(k/y) + D/y = D*k/y := by linear_combination -e/(y:ℝ)
    rcases z.eq_zero_or_pos with hz | hz
    · rw [hz, primesLE_zero, sdiff_empty] at this
      linarith [div_le_self (by positivity : 0 ≤ D*k) (by exact_mod_cast hy : (1:ℝ) ≤ y)]
    · rw [← sum_sdiff sub]
      rw [← div_div_eq_mul_div] at de
      linarith [ih z zy, div_le_div_of_nonneg_left hd (by positivity) lz]
  refine not_summable_one_div_on_primes (summable_of_sum_range_le (c := D*k)
    (Set.indicator_nonneg fun _ _ => by positivity) fun n => ?_)
  calc _ = ∑ p ∈ primesBelow n, (1:ℝ)/p := by
          rw [primesBelow_eq_filter_range, sum_filter]; simp [Set.indicator_apply]
    _ ≤ _ := by
          rw [primesBelow_eq_primesLE_sub_one]
          linarith [key (n-1), show 0 ≤ D/↑(n-1) by positivity]

end
