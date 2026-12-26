import Mathlib

/-!
# What the Laplace transform does to the two gluing terms of a topological recursion

Source: https://mathoverflow.net/questions/395995
Credit: @Kay0k1

Recursions of Mirzakhani and cut and join type integrate over boundary lengths in two ways.
The cut term integrates a kernel of two lengths along x + y = s. The join term evaluates a
function of one length at x + y. The Laplace transform turns the first into restriction to the
diagonal and the second into a divided difference.
-/

namespace OMA.S_mo_395995

open MeasureTheory Set
open scoped ENNReal

theorem main :
    -- (1) master identity: integration over the quadrant sliced by the sum
    (∀ (e : ℝ → ℝ≥0∞) (g : ℝ → ℝ → ℝ≥0∞), Measurable e → Measurable (Function.uncurry g) →
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), e (x + y) * g x y
        = ∫⁻ s in Ioi (0 : ℝ), e s * ∫⁻ x in Ioo 0 s, g x (s - x)) ∧
    -- (2) cut term: the transform of the slice integral is the diagonal of the double transform
    (∀ (g : ℝ → ℝ → ℝ≥0∞), Measurable (Function.uncurry g) → ∀ z : ℝ,
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(z * s))) * ∫⁻ x in Ioo 0 s, g x (s - x)
        = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(z * x + z * y))) * g x y) ∧
    -- (3) join term: the double transform of f (x + y) is a divided difference
    (∀ (f : ℝ → ℝ), Measurable f → (∀ s, 0 ≤ f s) → ∀ z1 z2 : ℝ, z1 ≠ z2 →
      IntegrableOn (fun s => Real.exp (-(z1 * s)) * f s) (Ioi 0) →
      IntegrableOn (fun s => Real.exp (-(z2 * s)) * f s) (Ioi 0) →
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(z1 * x + z2 * y))) * ENNReal.ofReal (f (x + y))
        = ENNReal.ofReal
            (-((∫ s in Ioi (0 : ℝ), Real.exp (-(z1 * s)) * f s)
              - ∫ s in Ioi (0 : ℝ), Real.exp (-(z2 * s)) * f s) / (z1 - z2))) ∧
    -- (4) polynomial volumes become poles at z = 0 only
    (∀ (n : ℕ) (z : ℝ), 0 < z →
      ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(z * x)) = (n.factorial : ℝ) / z ^ (n + 1)) ∧
    -- (5) the monomial slice integral behind the Mirzakhani kernel identity
    (∀ (a b : ℕ) (s : ℝ), 0 ≤ s →
      ∫ x in (0 : ℝ)..s, x ^ a * (s - x) ^ b
        = (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) * s ^ (a + b + 1)) := by
  sorry

end OMA.S_mo_395995
