import OMAStatements.S_mo_71047
lemma fe (f : ℝ → ℝ) (s₀ ε : ℝ) (h : ∀ x : ℝ, f (2 * s₀ - x) = ε * f x) (n : ℕ) (x : ℝ) :
    iteratedDeriv n f (2 * s₀ - x) = (-1 : ℝ) ^ n * ε * iteratedDeriv n f x := by
  have h1 := congrFun (iteratedDeriv_comp_const_sub n f (2 * s₀)) x
  rw [(funext h : (fun y => f (2 * s₀ - y)) = _), iteratedDeriv_const_mul_field] at h1
  rw [mul_assoc, h1, smul_eq_mul, ← mul_assoc, ← mul_pow]
  simp
theorem OMA.solution : type_of% @OMA.S_mo_71047.main := by
  refine ⟨fun K _ h2 f s₀ h => ?_, fe, fun f s₀ => ?_, fun n s h => ?_⟩
  · have h1 := h s₀
    rw [two_mul, add_sub_cancel_right] at h1
    exact (mul_eq_zero.1 (by linear_combination h1 : (2 : K) * f s₀ = 0)).resolve_left h2
  · have e : 2 * s₀ - s₀ = s₀ := by ring
    constructor <;> intro h m <;> [have := fe f s₀ (-1) (by simpa using h) (2 * m) s₀; have := fe f s₀ 1 (by simpa using h) (2 * m + 1) s₀] <;> norm_num [e, pow_mul, pow_succ] at this <;> linarith
  · rw [Finset.prod_congr rfl fun i _ => (by rcases h i with h1 | h1 <;> simp [h1] : s i = if s i = -1 then -1 else 1), Finset.prod_ite]
    simp
