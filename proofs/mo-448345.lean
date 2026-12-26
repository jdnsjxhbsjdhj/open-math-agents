import OMAStatements.S_mo_448345

open OMA.S_mo_448345

namespace OMA.P448345

lemma expmul (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma boost_T (n : ℤ) (p : ℝ × ℝ) : (boost n p).1 * (boost n p).2 = p.1 * p.2 := by
  simp only [boost]
  have := expmul (n * Real.pi)
  linear_combination (p.1 * p.2) * this

end OMA.P448345

open OMA.P448345

theorem OMA.solution : type_of% @OMA.S_mo_448345.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T ψ dT dψ
    have h := expmul (ψ / 2)
    refine ⟨?_, ?_⟩
    · unfold lnorm
      linear_combination (T * dψ ^ 2 / 1 - 2 * dT * dψ) * h - (T * dψ ^ 2 - 2 * dT * dψ) * h + (T * dψ ^ 2 - 2 * dT * dψ) * h
    · linear_combination T * h
  · intro n p a b
    have h := expmul (n * Real.pi)
    have e1 := Real.exp_pos (n * Real.pi)
    have e2 := Real.exp_pos (-(n * Real.pi))
    refine ⟨?_, ?_, boost_T n p, ?_, ?_⟩
    · unfold lnorm; linear_combination (-4 * a * b) * h
    · rintro ⟨ha, hb, hab⟩
      refine ⟨mul_nonneg e1.le ha, mul_nonneg e2.le hb, ?_⟩
      rcases hab with h1 | h1
      · exact Or.inl (mul_ne_zero e1.ne' h1)
      · exact Or.inr (mul_ne_zero e2.ne' h1)
    · intro hp; exact mul_pos e1 hp
    · intro hp; exact mul_pos e2 hp
  · intro u v u' v' H
    have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => u s * v s) (u' s * v s + u s * v' s) s := by
      intro s hs
      obtain ⟨hu, hv, -⟩ := H s hs
      exact hu.mul hv
    have hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < u' s * v s + u s * v' s := by
      intro s hs
      obtain ⟨-, -, ⟨ha, hb, hab⟩, hu, hv⟩ := H s hs
      rcases hab with h1 | h1
      · have := lt_of_le_of_ne ha (Ne.symm h1)
        nlinarith [mul_pos this hv, mul_nonneg hu.le hb]
      · have := lt_of_le_of_ne hb (Ne.symm h1)
        nlinarith [mul_pos hu this, mul_nonneg ha hv.le]
    have mono : StrictMonoOn (fun s => u s * v s) (Set.Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      · intro s hs
        exact (hd s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
        rw [(hd s hs').deriv]
        exact hpos s hs'
    refine ⟨mono, fun n hn => ?_⟩
    have h01 := mono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_lt_one
    have := boost_T n (u 0, v 0)
    rw [← hn] at this
    simp only at this h01
    linarith
  · intro u0 v0 a b hu hv ⟨ha, hb, hab⟩
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · subst ha0
      have hb0 : 0 < b := lt_of_le_of_ne hb (Ne.symm (hab.resolve_left (by simp)))
      refine ⟨v0 / b, div_pos hv hb0, fun s hs1 hs2 => ⟨by simpa using hu, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hb0] at hs2; linarith
      · field_simp; ring
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0
      refine ⟨u0 / a, div_pos hu ha0, fun s hs1 hs2 => ⟨?_, by simpa using hv⟩, ?_⟩
      · rw [lt_div_iff₀ ha0] at hs2; linarith
      · field_simp; ring
    rcases le_total (u0 / a) (v0 / b) with hm | hm
    · refine ⟨u0 / a, div_pos hu ha0, fun s hs1 hs2 => ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ ha0] at hs2; linarith
      · have : s < v0 / b := lt_of_lt_of_le hs2 hm
        rw [lt_div_iff₀ hb0] at this; linarith
      · field_simp; ring
    · refine ⟨v0 / b, div_pos hv hb0, fun s hs1 hs2 => ⟨?_, ?_⟩, ?_⟩
      · have : s < u0 / a := lt_of_lt_of_le hs2 hm
        rw [lt_div_iff₀ ha0] at this; linarith
      · rw [lt_div_iff₀ hb0] at hs2; linarith
      · field_simp; ring
  · intro u0 v0 a b hu hv ha hab
    have hb0 : 0 < b := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg ha hv.le]
    have key : a * (v0 / b) < u0 := by
      rw [mul_div_assoc', div_lt_iff₀ hb0]; linarith
    refine ⟨div_pos hv hb0, by linarith, by field_simp; ring, fun s hs1 hs2 => ⟨?_, ?_⟩⟩
    · have : a * s ≤ a * (v0 / b) := mul_le_mul_of_nonneg_left hs2.le ha
      linarith
    · rw [lt_div_iff₀ hb0] at hs2; linarith
  · intro T hT ψ
    have h := expmul (ψ / 2)
    refine ⟨?_, ?_, ?_, Real.exp_pos _, ?_⟩
    · have := ((hasDerivAt_id ψ).div_const 2).exp
      simpa [div_eq_mul_inv, mul_comm] using this
    · have := (((hasDerivAt_id' ψ).div_const 2).neg.exp).const_mul T
      exact this.congr_deriv (by simp only [Pi.neg_apply]; ring)
    · unfold lnorm; linear_combination T * h
    · simp only [boost, Int.cast_one, one_mul]
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [← Real.exp_add]; congr 1; ring
      · rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
