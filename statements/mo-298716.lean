import Mathlib

/-!
# Why a cohomological path integral makes sense: exact localization in the finite dimensional model

Source: https://mathoverflow.net/questions/298716
Credit: @Kay0k1

Zero dimensional cohomological field theory: one bosonic field x, action s(x)^2 / (2 t), and the
fermion determinant s'(x). The partition function is the integral of
s'(x) exp(-s(x)^2/(2t)) / sqrt(2 pi t).

1. It depends only on the behaviour of s at the two ends: it is 1, -1 or 0, independently of the
   coupling t and of the shape of s.
2. If the zeros of s are finitely many and nondegenerate, it equals the signed count of zeros
   (localization on the solutions of s = 0).
-/

namespace OMA.S_mo_298716

open MeasureTheory Filter Real

/-- Partition function with section s, derivative s' and coupling t. -/
noncomputable def Z (s s' : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, s' x * exp (-(s x) ^ 2 / (2 * t)) / sqrt (2 * π * t)

theorem main :
    ∀ (s s' : ℝ → ℝ), (∀ x, HasDerivAt s (s' x) x) → Continuous s' →
      ∀ t : ℝ, 0 < t →
      Integrable (fun x => s' x * exp (-(s x) ^ 2 / (2 * t))) →
      -- degree one, minus one, zero
      (Tendsto s atBot atBot → Tendsto s atTop atTop → Z s s' t = 1) ∧
      (Tendsto s atBot atTop → Tendsto s atTop atBot → Z s s' t = -1) ∧
      (Tendsto s atBot atTop → Tendsto s atTop atTop → Z s s' t = 0) ∧
      (Tendsto s atBot atBot → Tendsto s atTop atBot → Z s s' t = 0) ∧
      -- localization on the zeros
      (∀ (F : Finset ℝ), (∀ x, s x = 0 ↔ x ∈ F) → (∀ x ∈ F, s' x ≠ 0) →
        ∀ εm εp : ℝ, (εm = 1 ∨ εm = -1) → (εp = 1 ∨ εp = -1) →
          Tendsto (fun x => εm * s x) atBot atTop → Tendsto (fun x => εp * s x) atTop atTop →
          Z s s' t = ∑ x ∈ F, (SignType.sign (s' x) : ℝ)) := by
  sorry

end OMA.S_mo_298716
