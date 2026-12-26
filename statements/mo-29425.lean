import Mathlib

/-!
# The integral weight filtration is not strictly compatible with proper pull-back

Let E = C / (Z + Z tau), let L be a line bundle of order two on E, let Y be L minus its zero
section, and let E2 = C / (2 Z + Z tau) be the curve v^2 = 1 inside Y.  Here Y is the quotient of
C x C by the group of triples (a, b, t) of integers with a = t mod 2.

Source: https://mathoverflow.net/questions/29425
Credit: @Kay0k1
-/

namespace OMA.S_mo_29425

theorem main :
    ∀ tau : ℂ, tau.im ≠ 0 →
      ∀ G : AddSubgroup (ℤ × ℤ × ℤ), (∀ g, g ∈ G ↔ (2 : ℤ) ∣ g.1 - g.2.2) →
      let act : ℤ × ℤ × ℤ → ℂ × ℂ → ℂ × ℂ := fun g w =>
        (w.1 + g.1 + g.2.1 * tau, w.2 + Real.pi * Complex.I * g.2.2)
      (∀ g ∈ G, ∀ w : ℂ × ℂ, act g w = w → g = 0) ∧
      (∀ g ∈ G, ∀ z u : ℂ,
        Complex.exp (act g (z, u)).2 = (-1) ^ g.1 * Complex.exp u) ∧
      (∀ z z' : ℂ, (∃ g ∈ G, act g (z, 0) = (z', 0)) ↔
        ∃ c d : ℤ, z' = z + 2 * c + d * tau) ∧
      ∃ (pr : G →+ ℤ × ℤ) (incl : ℤ × ℤ →+ G),
        (∀ g : G, pr g = ((g : ℤ × ℤ × ℤ).1, (g : ℤ × ℤ × ℤ).2.1)) ∧
        (∀ m : ℤ × ℤ, (incl m : ℤ × ℤ × ℤ) = (2 * m.1, m.2, 0)) ∧
        Function.Surjective pr ∧ Function.Injective incl ∧
        ∃ y : G →+ ℤ,
          (∀ m : ℤ × ℤ, (y.comp incl) m = m.1) ∧
          (¬ ∃ w : ℤ × ℤ →+ ℤ, (w.comp pr).comp incl = y.comp incl) ∧
          (¬ ∃ w : ℤ × ℤ →+ ℤ, w.comp pr = y) ∧
          (∃ w : ℤ × ℤ →+ ℤ, (w.comp pr).comp incl = 2 • y.comp incl) := by
  sorry

end OMA.S_mo_29425
