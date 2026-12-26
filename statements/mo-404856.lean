import Mathlib

/- Quadratic phases on Z/p are perfectly Fourier uniform yet have the maximal four term
progression correlation. For an odd prime p and the standard additive character e of Z/p,
every quadratic exponential sum with nonzero leading coefficient has squared modulus exactly p,
so each normalized Fourier coefficient of a quadratic phase has the smallest possible size
p to the power minus one half. Nevertheless the four quadratic phases with coefficients
1, -3, 3, -1 have four term progression correlation exactly p squared, the trivial maximum,
because the identity x^2 - 3(x+d)^2 + 3(x+2d)^2 - (x+3d)^2 = 0 holds. Linear Fourier
analysis therefore cannot control four term progressions, which is the observation that
forces quadratic objects and the Gowers U3 norm. -/
namespace OMA.S_mo_404856

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    (∀ a r : ZMod p, a ≠ 0 →
      ‖∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2 + r * x)‖ ^ 2 = (p : ℝ)) ∧
    (∑ x : ZMod p, ∑ d : ZMod p,
      ZMod.stdAddChar (x ^ 2) * ZMod.stdAddChar (-3 * (x + d) ^ 2) *
        ZMod.stdAddChar (3 * (x + 2 * d) ^ 2) * ZMod.stdAddChar (-(x + 3 * d) ^ 2)
      = (p : ℂ) ^ 2) := by
  sorry

end OMA.S_mo_404856
