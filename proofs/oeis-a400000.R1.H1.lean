import OMAReductions.R_oeis_a400000_R1

theorem OMA.solution : OMA.R_oeis_a400000_R1.H1 := by
  intro h a ha ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h a ha m] with n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
    linarith
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    rw [div_le_iff₀ hnR]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcast : ((m : ℝ) + 1) * ((∑ k ∈ Finset.range n, a k : ℕ) : ℝ) ≤
        (3 * ((m : ℝ) + 1) + 1) * (n : ℝ) := by
      exact_mod_cast hn
    rw [div_lt_iff₀ hm1] at hm
    nlinarith [mul_lt_mul_of_pos_right hm hnR]
