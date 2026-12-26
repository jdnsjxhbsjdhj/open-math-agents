import Mathlib

/-!
# Kohnen's period conjecture on algebraicity of even and odd periods of cusp forms

Source: https://arxiv.org/abs/2612.20752
(Winfried Kohnen; see also Seokho Jin, On Kohnen's period conjecture, December 2026)
Credit: @TurtlesMaster1

Let `f` be a cusp form of even weight `k ≥ 4` for the full modular group `SL₂(ℤ)` (realized in
Mathlib as `CuspForm (↑(CongruenceSubgroup.Gamma 1)) (k : ℤ)`) whose Fourier coefficients
`(UpperHalfPlane.qExpansion 1 ⇑f).coeff n` are algebraic numbers over `ℚ` for all `n : ℕ`.
Define the `m`-th period of `f` (`0 ≤ m ≤ k - 2`) by
`r_m(f) = ∫_0^{i∞} f(z) z^m dz = ∫_0^∞ f(i y) (i y)^m i dy`,
which converges absolutely since a cusp form decays exponentially at both `i∞` and `0`.

Kohnen's period conjecture asserts:
1. If all even-indexed periods `r_m(f)` (`0 ≤ m ≤ k - 2`, `Even m`) are algebraic over `ℚ`,
   then `f = 0`.
2. If all odd-indexed periods `r_m(f)` (`0 ≤ m ≤ k - 2`, `Odd m`) are algebraic over `ℚ`,
   then `f = 0`.
-/

namespace OMA.S_kohnen_period_conjecture_modular_forms

open MeasureTheory
open scoped CongruenceSubgroup

/-- The `m`-th period `r_m(f) = ∫_0^{i∞} f(z) z^m dz = ∫_0^∞ f(i y) (i y)^m i dy` of a
level-1 cusp form `f` of weight `k`. -/
noncomputable def period (k : ℕ)
    (f : CuspForm (↑(CongruenceSubgroup.Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ))
    (m : ℕ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ),
    f (UpperHalfPlane.ofComplex (Complex.I * (y : ℂ))) *
      (Complex.I * (y : ℂ)) ^ m * Complex.I

/-- Kohnen's period conjecture: a cusp form `f` of even weight `k ≥ 4` for `SL₂(ℤ)` with
algebraic Fourier coefficients vanishes if all its even-indexed periods are algebraic, and
likewise vanishes if all its odd-indexed periods are algebraic. -/
theorem main :
    ∀ (k : ℕ), 4 ≤ k → Even k →
      ∀ f : CuspForm (↑(CongruenceSubgroup.Gamma 1) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ),
        (∀ n : ℕ, IsAlgebraic ℚ ((UpperHalfPlane.qExpansion (1 : ℝ) ⇑f).coeff n)) →
        ((∀ m : ℕ, m ≤ k - 2 → Even m → IsAlgebraic ℚ (period k f m)) → f = 0) ∧
        ((∀ m : ℕ, m ≤ k - 2 → Odd m → IsAlgebraic ℚ (period k f m)) → f = 0) := by
  sorry

end OMA.S_kohnen_period_conjecture_modular_forms
