import OMAReductions.R_Erdos1210_erdos_1210_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R3_H1_R1.H1 := by
  let f : ℕ → ℝ := fun p => 1 / ((p * (Nat.log 2 p + 1)^2 : ℕ) : ℝ)
  have hpos : ∀ p, 0 ≤ f p := by
    intro p
    unfold f
    positivity
  have hmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    unfold f
    apply one_div_le_one_div_of_le (by positivity)
    exact Nat.cast_le.mpr (Nat.mul_le_mul hmn
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right hmn) 1) 2))
  have hs : Summable f := by
    apply (summable_condensed_iff_of_nonneg hpos hmono).mp
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
      (Nat.succ_injective)
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, f, Nat.log_pow (by decide : 1 < (2 : ℕ)),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    field_simp
  exact ⟨∑' p, f p, fun N => hs.sum_le_tsum (Finset.range N) (fun p _ => hpos p)⟩
