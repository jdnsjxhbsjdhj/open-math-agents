import OMAStatements.S_mo_471418

/-!
Source: https://mathoverflow.net/questions/471418
Credit: @Kay0k1

Exact algebraic reformulation, sharp term bounds, summability, absolute
convergence, and rigorous positive enclosure for the infinite product
  ∏' k : ℕ, (1 - ((k + 2)^(1/3) - (k + 1)^(1/3))^3)
(reindexed with k : ℕ corresponding to index k + 1 ≥ 1).
Does not assert an elementary closed form in terms of known constants.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471418.main := by
  rintro a t f ha ht rfl
  have h1 : ∀ k : ℕ, 0 < a k ∧ a k ^ 3 = k + 1 ∧ (k + 1 : ℝ) ^ (2 / 3 : ℝ) = a k ^ 2 := fun k => by
    simp only [ha]
    refine ⟨by positivity, ?_, ?_⟩ <;> rw [← Real.rpow_mul_natCast (by positivity)] <;> norm_num
  have h2 : ∀ k : ℕ, (0 < 1 - t k ^ 3 ∧ 1 - t k ^ 3 < 1) ∧
      (0 < t k ∧ t k ≤ 1 / (3 * (k + 1 : ℝ) ^ (2 / 3 : ℝ))) ∧
      t k ^ 3 ≤ 1 / (k + 1 : ℝ) ^ 2 / 27 ∧ 1 - t k ^ 3 = 3 * a k * a (k + 1) * t k := fun k => by
    obtain ⟨hx, hx3, hx2⟩ := h1 k
    obtain ⟨hy, hy3, -⟩ := h1 (k + 1)
    push_cast at hy3
    subst ht
    rw [le_div_iff₀ (by positivity), hx2, div_div, le_div_iff₀ (by positivity), ← hx3]
    have h0 : 0 < a (k + 1) - a k := by nlinarith [mul_pos hx hy, sq_nonneg (a (k + 1) - a k)]
    have hb : (a (k + 1) - a k) * (3 * a k ^ 2) ≤ 1 := by nlinarith [sq_nonneg (a (k + 1) - a k)]
    refine ⟨⟨?_, ?_⟩, ⟨h0, hb⟩, ?_, ?_⟩ <;> linarith [mul_pos (mul_pos hx hy) h0, pow_pos h0 3,
      pow_le_pow_left₀ (mul_nonneg h0.le (by positivity)) hb 3]
  have hS : HasSum (fun k : ℕ => 1 / (k + 1 : ℝ) ^ 2 / 27) (Real.pi ^ 2 / 6 / 27) := by
    simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).div_const 27
  have hs : Summable fun k => t k ^ 3 :=
    hS.summable.of_nonneg_of_le (fun k => (pow_pos (h2 k).2.1.1 3).le) fun k => (h2 k).2.2.1
  have hm : Multipliable fun k => 1 - t k ^ 3 := Real.multipliable_one_add_of_summable hs.neg
  exact ⟨fun k => (h2 k).2.2.2, fun k => (h2 k).2.1, fun k => (h2 k).1, hs, hm,
    ge_of_tendsto' hm.hasProd fun s => by
      rw [Finset.prod_one_sub_ordered]
      refine sub_le_sub_left (le_trans ?_ ((sum_le_hasSum s (fun i _ => by positivity) hS).trans_eq
        (by ring))) 1
      gcongr with i
      exact (mul_le_of_le_one_right (pow_pos (h2 i).2.1.1 3).le (Finset.prod_le_one
        (fun j _ => (h2 j).1.1.le) fun j _ => (h2 j).1.2.le)).trans (h2 i).2.2.1,
    ((Finset.prod_anti_set_of_le_one (fun k => (h2 k).1.1.le) fun k => (h2 k).1.2.le).le_of_tendsto
      hm.hasProd {0}).trans_lt (by simpa using (h2 0).1.2)⟩
