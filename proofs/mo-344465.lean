import OMAStatements.S_mo_344465
-- Upstream: lefttosolve statements/mo-344465.lean (declaration OMA.S_mo_344465.main)
-- Credit: @TataSatyaPratheek
-- Idea: product-to-sum identities reduce everything to ∫₀^{2π} cos(kx), sin(kx), e^{ikx} for integer k,
-- computed via the fundamental theorem of calculus (Mathlib's integral_cos/integral_sin/integral_exp_mul_complex).

section

open Real intervalIntegral

lemma icos (k : ℤ) :
    (∫ x in 0..2 * π, cos (k * x)) = (if k = 0 then 2 * π else 0) ∧ ∫ x in 0..2 * π, sin (k * x) = 0 := by
  split_ifs with hk <;> simp [hk, sin_periodic.int_mul_eq]

theorem OMA.solution : type_of% @OMA.S_mo_344465.main := by
  refine ⟨fun m n => ?_, fun m n hm hn => ?_⟩
  · simp only [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, map_intCast,
      Complex.conj_ofReal, ← add_mul]
    split_ifs with h
    · simp [h, mul_assoc]
    · simp [integral_exp_mul_complex, h, sub_eq_zero, add_neg_eq_zero, Complex.exp_eq_one_iff]
      exact ⟨m - n, by push_cast; ring⟩
  · have h (x : ℝ) : cos (m * x) * cos (n * x) = (cos ((m - n : ℤ) * x) + cos ((m + n : ℤ) * x)) / 2 ∧
        sin (m * x) * sin (n * x) = (cos ((m - n : ℤ) * x) - cos ((m + n : ℤ) * x)) / 2 ∧
        cos (m * x) * sin (n * x) = (sin ((m + n : ℤ) * x) - sin ((m - n : ℤ) * x)) / 2 := by
      push_cast [sub_mul, add_mul, cos_sub, cos_add, sin_sub, sin_add]
      and_intros <;> ring
    simp only [h, integral_div]
    rw [integral_add, integral_sub, integral_sub]
    · simp only [icos]
      split_ifs <;> first | omega | simp
    all_goals apply Continuous.intervalIntegrable; fun_prop

end
