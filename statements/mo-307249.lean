import Mathlib

/-!
# Bopp shifts: star multiplication by the coordinates is a differential operator

Source: https://mathoverflow.net/questions/307249

The post asks for results and techniques that make calculations with the Moyal star product easier. A basic such
technique is the Bopp shift: left and right star multiplication by x and p act on any function as the first order
differential operators x + (i hbar / 2) d/dp, p - (i hbar / 2) d/dx, and so on, so that a star polynomial in x and p
can be computed as an ordinary differential operator.

`moyal hbar f g` is the Moyal product of polynomials in x = X 0 and p = X 1 over the complex numbers:
the sum over n of (i hbar / 2)^n / n! times the sum over k of (-1)^k (n choose k) times
(d/dx)^(n-k) (d/dp)^k f times (d/dx)^k (d/dp)^(n-k) g. The terms with n larger than the total degree of f vanish,
so the finite sum below is the full Moyal series.

`main` states the four Bopp shift rules and the canonical commutation relation x * p - p * x = i hbar.
-/

namespace OMA.S_mo_307249

open MvPolynomial

/-- The Moyal product of polynomials in `x = X 0` and `p = X 1`. -/
noncomputable def moyal (hbar : ℂ) (f g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ n ∈ Finset.range (f.totalDegree + g.totalDegree + 2),
    C ((Complex.I * hbar / 2) ^ n / (n.factorial : ℂ)) *
      ∑ k ∈ Finset.range (n + 1), C ((-1) ^ k * (n.choose k : ℂ)) *
        ((pderiv 0)^[n - k] ((pderiv 1)^[k] f) * (pderiv 0)^[k] ((pderiv 1)^[n - k] g))

theorem main :
    ∀ (hbar : ℂ) (f : MvPolynomial (Fin 2) ℂ),
      moyal hbar (X 0) f = X 0 * f + C (Complex.I * hbar / 2) * pderiv 1 f ∧
      moyal hbar (X 1) f = X 1 * f - C (Complex.I * hbar / 2) * pderiv 0 f ∧
      moyal hbar f (X 0) = X 0 * f - C (Complex.I * hbar / 2) * pderiv 1 f ∧
      moyal hbar f (X 1) = X 1 * f + C (Complex.I * hbar / 2) * pderiv 0 f ∧
      moyal hbar (X 0) (X 1) - moyal hbar (X 1) (X 0) = C (Complex.I * hbar) := by
  sorry

end OMA.S_mo_307249
