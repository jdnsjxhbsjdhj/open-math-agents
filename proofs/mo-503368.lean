import OMAStatements.S_mo_503368
import Mathlib

open OMA.S_mo_503368 in
theorem OMA.solution : type_of% @OMA.S_mo_503368.main := by
  -- (1) metric compatibility of the averaged connection; (3) Codazzi symmetry by direct computation
  refine ⟨fun n g _ _ Y Z _ nZ nsY _ h _ _ _ => by simp; linarith [h nsY Z, h Y nZ], fun x y hx => ?_,
    fun x y _ => by simp [hypPot, mul_div_mul_left]; ring, ?_⟩
  · -- (2) Hessian of hypPot: g_xx from explicit derivative chains near x > 0, the rest by simp
    unfold hypPot
    have h := hasDerivAt_inv hx.ne'
    rw [show deriv _ x = 1 / x ^ 2 + y ^ 2 / x ^ 3 from
      ((h.fun_neg.fun_sub ((h.fun_mul h).const_mul (y ^ 2 / 2))).congr_of_eventuallyEq
        ((lt_mem_nhds hx).mono fun s hs => ((Real.hasDerivAt_log hs.ne').fun_neg.fun_add
          ((hasDerivAt_const s (y ^ 2)).fun_div ((hasDerivAt_id' s).const_mul 2)
            (by positivity))).deriv.trans (by ring))).deriv.trans (by ring)]
    simp [mul_div_mul_left, hx, -sub_pos]
    exact ⟨by positivity, by ring, by ring_nf; positivity⟩
  · -- (4) derivative of the 1D Legendre dual
    rintro f df _ g x₀ y₀ hf - - hg hi rfl
    exact ((hg.mul (hasDerivAt_id' y₀)).sub (hf.comp y₀ hg)).congr_deriv (by rw [hi]; ring)
