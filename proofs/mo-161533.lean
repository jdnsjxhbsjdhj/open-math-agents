import OMAStatements.S_mo_161533

namespace OMA_H_S

noncomputable def f (a b s : ℝ) : ℝ := 1 / (Real.pi * Real.sqrt (a * s ^ 2 + b))

lemma hq (a b s : ℝ) : HasDerivAt (fun s => a * s ^ 2 + b) (a * (2 * s)) s := by
  simpa using ((hasDerivAt_pow 2 s).const_mul a).add_const b

lemma d1 (a b s : ℝ) (h : 0 < a * s ^ 2 + b) :
    HasDerivAt (f a b) (-(a * s) / (Real.pi * Real.sqrt (a * s ^ 2 + b) ^ 3)) s := by
  refine ((hasDerivAt_const s (1:ℝ)).fun_div ((hq a b s).sqrt h.ne' |>.const_mul Real.pi)
    (by positivity)).congr_deriv ?_
  field_simp
  ring

lemma d2 (a b s : ℝ) (h : 0 < a * s ^ 2 + b) :
    deriv (deriv (f a b)) s = (2 * a ^ 2 * s ^ 2 - a * b) / (Real.pi * Real.sqrt (a * s ^ 2 + b) ^ 5) := by
  have := Real.sqrt_pos.2 h
  refine ((hasDerivAt_const_mul a).fun_neg.fun_div ((hq a b s).sqrt h.ne' |>.fun_pow 3 |>.const_mul Real.pi)
    (by positivity) |>.congr_of_eventuallyEq (by
      filter_upwards [continuousAt_const.eventually_lt (hq a b s).continuousAt h] with u hu
        using (d1 a b u hu).deriv)).deriv.trans ?_
  have := Real.sq_sqrt h.le
  generalize Real.sqrt (a * s ^ 2 + b) = r at *
  obtain rfl : b = r ^ 2 - a * s ^ 2 := by linarith
  field_simp
  ring

lemma sc (t y : ℝ) (ht : 0 < t) (g : ℝ → ℝ) :
    deriv (deriv (fun v => t * g (v / t))) y = t⁻¹ * deriv (deriv g) (y / t) := by
  simp only [div_eq_inv_mul, deriv_const_mul_field', deriv_comp_mul_left, smul_eq_mul,
    mul_inv_cancel_left₀ ht.ne']

end OMA_H_S

open OMA.S_mo_161533 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_161533.main := by
  have et : ∀ x y : ℝ, (fun s => aztecU x y s) = f 1 (-2 * x ^ 2 - 2 * y ^ 2) := by
    intros; ext; unfold aztecU f; ring_nf
  have ex : ∀ y t : ℝ, (fun u => aztecU u y t) = f (-2) (t ^ 2 - 2 * y ^ 2) := by
    intros; ext; unfold aztecU f; ring_nf
  have ey : ∀ x t : ℝ, (fun v => aztecU x v t) = f (-2) (t ^ 2 - 2 * x ^ 2) := by
    intros; ext; unfold aztecU f; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · intro x y t lam h
    dsimp only
    rw [et, ex, ey, (d1 _ _ _ _).deriv, d2, d2, d2, Real.rpow_div_two_eq_sqrt, Real.rpow_div_two_eq_sqrt,
      Real.rpow_ofNat, Real.rpow_ofNat]
    · refine ⟨one_div_pos.2 (mul_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith))), ?_, ?_, ?_, ?_, ?_,
        fun hl => ?_⟩
      iterate 5 ring_nf
      unfold aztecU
      rw [show (lam * t) ^ 2 - 2 * (lam * x) ^ 2 - 2 * (lam * y) ^ 2 = lam ^ 2 * (t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2) by
        ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]
      ring
    all_goals linarith
  · rw [et, ex, ey, (d1 _ _ _ _).deriv, d2] <;> norm_num
    refine ⟨by ring, fun hc => ?_⟩
    simp only [div_eq_mul_inv] at hc
    linarith [inv_pos.2 Real.pi_pos]
  · intro H x y t ht h
    dsimp only
    rw [sc t y ht (H (x / t)), sc t x ht (fun u => H u (y / t)), ← mul_sub]
    refine ⟨rfl, fun hh => ?_⟩
    rw [hh, aztecU, show t ^ 2 - 2 * x ^ 2 - 2 * y ^ 2 = t ^ 2 * (1 - 2 * (x / t) ^ 2 - 2 * (y / t) ^ 2) by
      field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
    ring
