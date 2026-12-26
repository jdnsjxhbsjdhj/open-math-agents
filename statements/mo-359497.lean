import Mathlib

namespace OMA.S_mo_359497

open Real

/- Mellin integral representation of the L-series of a cusp form, the identity behind the standard
   high precision algorithms (Dokchitser, PARI lfun, Magma, Sage). Let a n be the q-expansion
   coefficients, with a 0 = 0 and a polynomial bound of exponent k (for weight two newforms the
   Deligne bound gives any k above one half), and let F y be the value of the form at i y, given by
   the convergent q-series. For Re s above k + 1 the Dirichlet series converges absolutely and the
   Mellin transform of F at s equals (2 pi)^(-s) Gamma(s) L(s). The functional equation, the
   smoothed rapidly convergent series and any decimal output are not formalised. -/
theorem main : ∀ (a : ℕ → ℂ) (F : ℝ → ℂ) (C k : ℝ) (s : ℂ),
    a 0 = 0 → (∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ k) → 0 ≤ k → k + 1 < s.re →
    (∀ y : ℝ, 0 < y → HasSum (fun n : ℕ => a n * (Real.exp (-(2 * π * n * y)) : ℂ)) (F y)) →
    Summable (fun n : ℕ => a n / (n : ℂ) ^ s) ∧
      mellin F s = (2 * π : ℂ) ^ (-s) * Complex.Gamma s * ∑' n : ℕ, a n / (n : ℂ) ^ s := by
  sorry

end OMA.S_mo_359497
