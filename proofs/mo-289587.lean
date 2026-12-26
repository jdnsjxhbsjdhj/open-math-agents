import OMAStatements.S_mo_289587

open Set Real TopologicalSpace

private theorem increasing {s : Set ℝ} {f g : ℝ → ℝ} (hs : Convex ℝ s)
    (hd : ∀ x, HasDerivAt f (g x) x) (hp : ∀ x ∈ interior s, 0 < g x) :
    StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x hx => by rw [(hd x).deriv]; exact hp x hx)

private theorem positive_from_zero {f g : ℝ → ℝ} (r : ℝ) (hr : 0 < r)
    (hd : ∀ x, HasDerivAt f (g x) x) (h0 : f 0 = 0)
    (hp : ∀ x ∈ Ioo 0 r, 0 < g x) : 0 < f r := by
  have hm := increasing (convex_Icc (0 : ℝ) r) hd (by rwa [interior_Icc])
  simpa only [h0] using hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr

theorem OMA.solution : type_of% @OMA.S_mo_289587.main := by
  have hsinh (r : ℝ) (hr : 0 < r) : r < sinh r := self_lt_sinh_iff.mpr hr
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n r hn hr hp
    have hs := sin_pos_of_pos_of_lt_pi hr hp
    have hn' : n - 1 ≠ 0 := by omega
    exact ⟨pow_pos hs _, pow_lt_pow_left₀ (sin_lt hr) hs.le hn',
      pow_lt_pow_left₀ (hsinh r hr) hr.le hn'⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) π)
    · intro x hx
      exact ((hasDerivAt_sin x).div (hasDerivAt_id x) (ne_of_gt hx.1)).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro x hx
      change deriv (sin / id) x < 0
      rw [((hasDerivAt_sin x).div (hasDerivAt_id x) (ne_of_gt hx.1)).deriv]
      apply div_neg_of_neg_of_pos _ (pow_pos hx.1 _)
      simp only [id_eq, mul_one]
      apply sub_neg.mpr
      apply sub_pos.mp
      exact positive_from_zero x hx.1
        (f := fun t => sin t - cos t * t) (g := fun t => sin t * t)
        (fun t => by
          convert (hasDerivAt_sin t).sub ((hasDerivAt_cos t).mul (hasDerivAt_id t)) using 1 <;> first | rfl | (simp <;> ring))
        (by simp) (fun t ht => mul_pos (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hx.2)) ht.1)
  · apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    · intro x hx
      exact ((hasDerivAt_sinh x).div (hasDerivAt_id x) (ne_of_gt hx)).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro x hx
      change 0 < deriv (sinh / id) x
      rw [((hasDerivAt_sinh x).div (hasDerivAt_id x) (ne_of_gt hx)).deriv]
      apply div_pos _ (pow_pos hx _)
      simp only [id_eq, mul_one]
      exact positive_from_zero x hx
        (f := fun t => cosh t * t - sinh t) (g := fun t => sinh t * t)
        (fun t => by
          convert ((hasDerivAt_cosh t).mul (hasDerivAt_id t)).sub (hasDerivAt_sinh t) using 1 <;> first | rfl | (simp <;> ring))
        (by simp) (fun t ht => mul_pos (ht.1.trans (hsinh t ht.1)) ht.1)
  · simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_sin 0).tendsto_slope_zero_right
  · simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_sinh 0).tendsto_slope_zero_right
  · intro r hr hp
    refine ⟨by simp [integral_sin], ?_, ?_, ?_, ?_⟩
    · simpa using (integral_id (a := (0 : ℝ)) (b := r))
    · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_cosh x) (continuous_sinh.intervalIntegrable 0 r)
    · apply sub_pos.mp
      exact positive_from_zero r hr
        (f := fun x => x ^ 2 / 2 - (1 - cos x)) (g := fun x => x - sin x)
        (fun x => by
          convert (((hasDerivAt_id x).pow 2).div_const 2).sub ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)) using 1 <;> first | rfl | (simp <;> ring))
        (by simp) (fun x hx => sub_pos.mpr (sin_lt hx.1))
    · apply sub_pos.mp
      exact positive_from_zero r hr
        (f := fun x => cosh x - 1 - x ^ 2 / 2) (g := fun x => sinh x - x)
        (fun x => by
          convert ((hasDerivAt_cosh x).sub_const 1).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;> first | rfl | (simp <;> ring))
        (by simp) (fun x hx => sub_pos.mpr (hsinh x hx.1))
  · intro n ω c r hω hc hr
    exact div_self (ne_of_gt (mul_pos hω (pow_pos (mul_pos hc hr) _)))
