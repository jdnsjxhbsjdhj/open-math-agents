import OMAStatements.S_mo_80784

theorem OMA.solution : type_of% @OMA.S_mo_80784.main := by
  open OMA.S_mo_80784 in
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ m n hm hn
    have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmn0 : ((m + n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set c : K := ((m + n : ℕ) : K) ^ (m + n) / ((m : K) ^ m * (n : K) ^ n)
    have hc0 : c ≠ 0 := div_ne_zero (pow_ne_zero _ hmn0)
      (mul_ne_zero (pow_ne_zero _ hm0) (pow_ne_zero _ hn0))
    have heval : ∀ x : K, (belyi K m n).eval x = c * x ^ m * (1 - x) ^ n := by
      intro x; simp [belyi, c]
    have hderiv : ∀ x : K, (Polynomial.derivative (belyi K m n)).eval x =
        c * x ^ (m - 1) * (1 - x) ^ (n - 1) * ((m : K) - ((m + n : ℕ) : K) * x) := by
      intro x
      have h1 : Polynomial.derivative (1 - Polynomial.X : Polynomial K) = -1 := by
        simp [Polynomial.derivative_sub]
      rw [belyi]
      change (Polynomial.derivative (Polynomial.C c * Polynomial.X ^ m * (1 - Polynomial.X) ^ n)).eval x = _
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, Polynomial.derivative_X, h1,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_neg, mul_one]
      have hxm : x ^ m = x ^ (m - 1) * x := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have h1xn : (1 - x) ^ n = (1 - x) ^ (n - 1) * (1 - x) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hxm, h1xn]
      push_cast
      ring
    have he0 : (belyi K m n).eval 0 = 0 := by
      rw [heval, zero_pow hm.ne', mul_zero, zero_mul]
    have he1 : (belyi K m n).eval 1 = 0 := by
      rw [heval, sub_self, zero_pow hn.ne', mul_zero]
    have hem : (belyi K m n).eval ((m : K) / ((m + n : ℕ) : K)) = 1 := by
      rw [heval]
      have hsub : (1 : K) - (m : K) / ((m + n : ℕ) : K) = (n : K) / ((m + n : ℕ) : K) := by
        field_simp [hmn0]; push_cast; ring
      rw [hsub, div_pow, div_pow]
      dsimp only [c]
      rw [pow_add]
      field_simp [hm0, hn0, hmn0]
    have hcrit : ∀ x : K, (Polynomial.derivative (belyi K m n)).eval x = 0 →
        x = 0 ∨ x = 1 ∨ x = (m : K) / ((m + n : ℕ) : K) := by
      intro x hx
      rw [hderiv] at hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      by_cases hx1 : x = 1
      · exact Or.inr (Or.inl hx1)
      have h1x : (1 : K) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have hlin : (m : K) - ((m + n : ℕ) : K) * x = 0 := by
        have hnz : c * x ^ (m - 1) * (1 - x) ^ (n - 1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero _ hx0)) (pow_ne_zero _ h1x)
        exact (mul_eq_zero.mp hx).resolve_left hnz
      refine Or.inr (Or.inr ?_)
      rw [eq_div_iff hmn0]
      linear_combination -hlin
    refine ⟨he0, he1, hem, hcrit, fun x hx => ?_⟩
    rcases hcrit x hx with rfl | rfl | rfl
    · exact Or.inl he0
    · exact Or.inl he1
    · exact Or.inr hem
  · intro q hq0 hq1
    rcases lt_or_gt_of_ne hq0 with hneg | hpos
    · refine Or.inr (Or.inr ⟨div_pos_of_neg_of_neg hneg (by linarith), ?_⟩)
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · rcases lt_or_gt_of_ne hq1 with hlt1 | hgt1
      · exact Or.inl ⟨hpos, hlt1⟩
      · exact Or.inr (Or.inl ⟨div_pos one_pos hpos, (div_lt_one hpos).mpr hgt1⟩)
  · intro q hq0 hq1
    have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq0
    have hden_pos : (0 : ℕ) < q.den := q.pos
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hlt : q.num < (q.den : ℤ) := by
      have h : (q.num : ℚ) < (q.den : ℚ) := by
        have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hden_pos
        rwa [hq_eq, div_lt_one hd] at hq1
      exact_mod_cast h
    refine ⟨q.num.natAbs, q.den - q.num.natAbs, by omega, by omega, ?_⟩
    conv_lhs => rw [hq_eq]
    have hm : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      have : ((q.num.natAbs : ℤ) : ℚ) = (q.num : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hnum_pos.le)
      simpa using this
    have hsum : q.num.natAbs + (q.den - q.num.natAbs) = q.den := by omega
    rw [hm, hsum]
