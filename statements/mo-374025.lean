import Mathlib

/-!
# Gauss-Manin monodromy of the Landau-Ginzburg cohomology of (A^1, x^n / z)

Source: https://mathoverflow.net/questions/374025
Credit: @Kay0k1

The post asks when the monodromy around z = 0 of the family of twisted de Rham cohomologies
H(X, f / z) is quasi-unipotent, and reports that for X = A^1 it is in fact finite.
We carry out this one-dimensional computation exactly for the potential f = x^n, n at least 2.

For z a nonzero complex number the twisted differential on 1-forms g dx is
D_z g = g' + (n / z) x^(n-1) g, so H^1(A^1, f / z) is the quotient of C[x] by the range of D_z.
The Gauss-Manin operator z d/dz acts on the class of a z-independent form w by -(x^n / z) w,
and on the z-dependent exact form D_z g by the additional term -(n / z) x^(n-1) g.

main states, for every n at least 2 and every z different from 0:
1. the polynomials of degree less than n - 1 form a complement of the range of D_z, so
   H^1 has the basis of the classes of x^j dx with j + 1 less than n (dimension n - 1);
2. the Gauss-Manin operator maps exact forms D_z g to exact forms (it is well defined on H^1);
3. in H^1 the class of x^j dx is an eigenvector of z d/dz with eigenvalue (j + 1) / n,
   so the flat sections are z^(-(j+1)/n) [x^j dx];
4. the corresponding monodromy eigenvalues exp(2 pi i (j + 1) / n) satisfy lambda^n = 1 and
   lambda is not 1: the monodromy is finite of order dividing n and semisimple, in particular
   quasi-unipotent, but not unipotent.

Scope: only X = A^1 with f = x^n. General X, general f, and the theory of exponential mixed
Hodge structures are not formalized.
-/

namespace OMA.S_mo_374025

open Polynomial

/-- The twisted differential g dx maps to (g' + (n / z) x^(n-1) g) dx for the potential x^n / z. -/
noncomputable def twistD (n : ℕ) (z : ℂ) : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  derivative + LinearMap.mulLeft ℂ (C ((n : ℂ) / z) * X ^ (n - 1))

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ z : ℂ, z ≠ 0 →
      IsCompl (degreeLT ℂ (n - 1)) (LinearMap.range (twistD n z)) ∧
      (∀ g : Polynomial ℂ,
        -(C z⁻¹ * X ^ n) * twistD n z g - C ((n : ℂ) / z) * X ^ (n - 1) * g
          = twistD n z (-(C z⁻¹ * X ^ n) * g)) ∧
      (∀ j : ℕ, j + 1 < n →
        -(C z⁻¹ * X ^ n) * X ^ j - C (((j : ℂ) + 1) / n) * X ^ j
          ∈ LinearMap.range (twistD n z)) ∧
      (∀ j : ℕ, j + 1 < n →
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℂ) + 1) / n)) ^ n = 1 ∧
        Complex.exp (2 * Real.pi * Complex.I * (((j : ℂ) + 1) / n)) ≠ 1) := by
  sorry

end OMA.S_mo_374025
