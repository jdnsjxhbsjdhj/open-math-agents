import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1

-- Credit: @ivillar
-- Shorter proof by @meat-daemon-404. The lower bound and the recurring zeros coincide.

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1.H1 := by
  rintro _ β ⟨q, rfl⟩
  let u := fun n : ℕ => n * distToNearestInt (n * (q : ℝ)) * distToNearestInt (n * β)
  have pos (n) : 0 ≤ u n :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _)
  have hz : ∃ᶠ n in atTop, u n ≤ 0 := by
    refine frequently_atTop.mpr fun N => ⟨N * q.den, Nat.le_mul_of_pos_right N q.den_pos, ?_⟩
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have e : ((N * q.den : ℕ) : ℝ) * (q : ℝ) = ((N * q.num : ℤ) : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      field_simp
    unfold u
    rw [e, distToNearestInt, round_intCast, sub_self, abs_zero, mul_zero, zero_mul]
  exact le_antisymm (liminf_le_of_frequently_le hz (isBoundedUnder_of ⟨0, pos⟩))
    (le_liminf_of_le (IsCoboundedUnder.of_frequently_le hz) (Eventually.of_forall pos))
