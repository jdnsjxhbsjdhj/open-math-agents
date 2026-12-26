import OMAStatements.S_mo_146403

open Polynomial Real in
theorem OMA.solution : type_of% @OMA.S_mo_146403.main := by
  refine ⟨?_, fun ι _ S T a b hST hb hagree => by rw [← Finset.prod_div_distrib]; exact (Finset.prod_subset hST fun p hp hpS => by rw [hagree p hpS, div_self (hb p hp)]).symm, fun d L L' ε hε hL hfe => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun m hm => by rw [hfe m (Finset.mem_range_succ_iff.1 hm), mul_zpow], ?_⟩
  · intro q a P₀ P₁ P₂
    have hmul : P₀ * P₂ = 1 - C (q + 1) * X + C q * X ^ 2 := by
      simp only [P₀, P₂, map_add, map_one]; ring
    have hq1 : (q : ℤ[X]).coeff 1 = 0 := by rw [← C_eq_intCast, coeff_C_ne_zero (by decide)]
    rw [hmul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [P₁, coeff_one, coeff_X_pow, hq1]
    ring
  · intro q a σ hq hh hσ
    have hq2 : (2 : ℝ) ≤ q := mod_cast hq
    have hq0 : (0 : ℝ) < q := by linarith
    set t : ℝ := (q : ℝ) ^ (1 / 2 - σ)
    have ht : 0 < t := rpow_pos_of_pos hq0 _
    have hb : t ≤ (2 : ℝ) ^ (-(3 : ℝ) / 2) :=
      (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans (rpow_le_rpow_of_nonpos (by norm_num) hq2 (by norm_num))
    have h2 : ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = 1 / 8 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]
      norm_num
    have h3 : t ^ 2 ≤ 1 / 8 := h2 ▸ pow_le_pow_left₀ ht.le hb 2
    have hs : √q * (q : ℝ) ^ (-σ) = t := by
      rw [sqrt_eq_rpow, ← rpow_add hq0]; simp only [t, sub_eq_add_neg]
    have hp : (q : ℝ) ^ (1 - 2 * σ) = t ^ 2 := by
      dsimp only [t]
      rw [← rpow_natCast, ← rpow_mul hq0.le]; congr 1; push_cast; ring
    have h1 : |a| * (q : ℝ) ^ (-σ) ≤ 2 * t := by
      rw [← hs, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hq0 _).le
    rw [hp]
    have : t < 2 / 5 := by nlinarith
    nlinarith
