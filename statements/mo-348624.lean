import Mathlib

/- Numerical interpretation of pairing 36 under the Calabi–Yau threefold Riemann–Roch formula for an integral divisor. It is equivalent to a linear contribution of three per tensor power and forces the cubic intersection to be divisible by six. The index formula is assumed. -/
namespace OMA.S_mo_348624


theorem main : ∀ (cube pairing : ℤ) (χ : ℤ → ℤ),
    (∀ m, 12 * χ m = 2 * cube * m ^ 3 + pairing * m) →
    (pairing = 36 ↔ ∃ k : ℤ, cube = 6 * k ∧ ∀ m, χ m = k * m ^ 3 + 3 * m) := by
  sorry

end OMA.S_mo_348624
