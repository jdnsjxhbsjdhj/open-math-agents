import Mathlib

/-!
# Viskov and Pete Lagrange formula for the binary offspring law, all integer lambda

Source: https://mathoverflow.net/questions/414253

The post recalls Viskov's algebraic Lagrange inversion and the formula quoted by Pete: if
h = z g(h) is the total progeny generating function of a Galton-Watson tree with offspring
generating function g and G = h / z, then the coefficients of G^lambda are
lambda / (m + lambda) times the coefficient of z^m in g^(m + lambda).
We prove this formula, for every integer lambda = k >= 0 and every m, in the case
g(z) = (1 + z)^2 (binary offspring, unnormalized; the probabilistic normalization
g / 4 only rescales z). Writing n = m + k, the statement is
n [z^n] h^k = k [z^m] (1 + z)^(2n), which is exactly [z^m] G^k = k/(m+k) [z^m] g^(m+k).
We also show that the functional equation h = z (1 + h)^2 has a solution.
-/

namespace OMA.S_mo_414253

open PowerSeries

theorem main :
    (∃ h : PowerSeries ℚ, constantCoeff h = 0 ∧ h = X * (1 + h) ^ 2) ∧
    ∀ h : PowerSeries ℚ, h = X * (1 + h) ^ 2 →
      ∀ k m : ℕ, ((m + k : ℕ) : ℚ) * coeff (m + k) (h ^ k) =
        (k : ℚ) * coeff m ((1 + X : PowerSeries ℚ) ^ (2 * (m + k))) := by
  sorry

end OMA.S_mo_414253
