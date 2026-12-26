import OMAStatements.S_mo_236399
import Mathlib

open Filter OMA.S_mo_236399 in
theorem OMA.solution : type_of% @OMA.S_mo_236399.main := by
  have hL := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨fun n p lam hn hlam => ?_, fun n x ε hn hx => ⟨?_, fun hn2 => ?_, fun hn3 => ?_, ?_⟩,
    fun E D k t x => ⟨fun hDc hDnn hEd ht => ?_, ?_⟩⟩
  · simp only [← Real.rpow_add hlam]
    refine ⟨?_, fun h h1 => Real.rpow_lt_one_of_one_lt_of_neg h1 (by rify at h; linarith), by simp, rfl⟩
    rw [Real.rpow_def_of_pos hlam, Real.exp_eq_one_iff, mul_eq_zero, Real.log_eq_zero]
    constructor
    · rintro ((h | h | h) | h) <;> [linarith; exact .inl h; linarith; exact .inr (by rify; linarith)]
    · rintro (h | h) <;> simp [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hN : 0 < ∑ k, x k ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, by simp, sq_pos_of_ne_zero hj⟩
    set r := √(∑ k, x k ^ 2) with hr
    have h0 : 0 < r := Real.sqrt_pos.2 hN
    have h2 : r ^ 2 = ∑ k, x k ^ 2 := Real.sq_sqrt hN.le
    have hpd : ∀ i j, pDeriv n j (fun y => hedgehog n y i) x =
        ((if i = j then r ^ 2 else 0) - x i * x j) / r ^ 3 := fun i j => by
      have hu := hasDerivAt_pi.1 (hasDerivAt_update x j (x j))
      refine ((hu i).fun_div ((HasDerivAt.fun_sum fun k _ => (hu k).fun_pow 2).sqrt ?_) ?_).deriv.trans ?_ <;>
        simp [Pi.single_apply, mul_ite, ← hr, hN.ne', h0.ne']
      split_ifs <;> field_simp <;> ring
    simp [hpd, normSq, ← h2, div_pow, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, mul_ite, ite_mul, ← sq]
    field_simp
    ring
  · refine ⟨fun h _ => ?_, hL.congr' (eventually_mem_nhdsWithin.mono fun δ h => ?_)⟩ <;> subst hn2 <;>
      norm_num [Real.rpow_neg_one, integral_inv_of_pos h one_pos]
  · have h2 : (0:ℝ) < n - 2 := by rify at hn3; linarith
    have h : ∀ δ : ℝ, ∫ r in δ..1, ((n:ℝ) - 1) * r ^ ((n:ℝ) - 3) =
        (n - 1) * (1 - δ ^ ((n:ℝ) - 2)) / (n - 2) := fun δ => by
      rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by linarith)), Real.one_rpow]
      ring_nf
    refine ⟨fun _ _ => h ε, ?_⟩
    simp only [h]
    exact ((continuous_const.sub (Real.continuous_rpow_const h2.le)).const_mul _).div_const _ |>.tendsto' 0 _
      (by simp [Real.zero_rpow h2.ne']) |>.mono_left nhdsWithin_le_nhds
  · refine (hL.const_mul_atTop (Real.rpow_pos_of_pos (by rify at hn; linarith : (0:ℝ) < n - 1)
      ((n:ℝ) / 2))).congr' (eventually_mem_nhdsWithin.mono fun δ h => ?_)
    simp [Real.rpow_neg_one, integral_inv_of_pos h one_pos]
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hEd s)
      ((hDc.const_mul (-2)).intervalIntegrable 0 t)
    rw [intervalIntegral.integral_const_mul] at h
    have : 0 ≤ ∫ s in (0:ℝ)..t, D s := intervalIntegral.integral_nonneg ht fun s _ => hDnn s
    constructor <;> linarith
  · constructor <;> simp (disch := fun_prop) [mul_pow, ← Real.exp_nat_mul] <;> ring_nf

