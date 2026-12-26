import Mathlib

/-!
# Odd zeta values as derivatives at the trivial zeros

Source: https://mathoverflow.net/questions/391793

The question asks for known relationships between special values of the Riemann zeta function,
such as zeta(2n+1), and the zeros of zeta. main proves unconditionally the classical relation
between the odd values zeta(2n+1) and the trivial zeros -2n with n at least 1: zeta vanishes at
-2n, its complex derivative there equals (-1)^n (2n)! zeta(2n+1) / (2 (2 pi)^(2n)), and this
derivative is nonzero. So every trivial zero is simple and zeta(2n+1) is, up to an explicit
elementary factor, the leading Taylor coefficient of zeta at the zero -2n.
-/

namespace OMA.S_mo_391793

theorem main : ∀ n : ℕ, 0 < n →
    riemannZeta (-2 * (n : ℂ)) = 0 ∧
    HasDerivAt riemannZeta
      ((-1) ^ n * ((2 * n).factorial : ℂ) * riemannZeta (2 * n + 1) /
        (2 * (2 * (Real.pi : ℂ)) ^ (2 * n)))
      (-2 * (n : ℂ)) ∧
    deriv riemannZeta (-2 * (n : ℂ)) ≠ 0 := by
  sorry

end OMA.S_mo_391793
