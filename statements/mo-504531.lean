import Mathlib

/-!
# The circle acting on the 2-sphere: an invariant Morse function that is not Morse on the orbit space

Source: https://mathoverflow.net/questions/504531
Credit: @Kay0k1

M is the unit sphere in C x R, the compact Lie group is the circle of unit complex numbers acting
by rotation of the first coordinate, and f is the height p.2. Then f is invariant, its critical
points are exactly the two poles, both nondegenerate (Hessian in the graph chart is minus or plus
the Euclidean form), and they are fixed points, so their orbits are isolated critical orbits with
Hessian nondegenerate normal to the orbit, as asked in the post. Nevertheless the orbit space M/G
is homeomorphic to the interval [-1, 1], with the induced function equal to the identity, so M/G is
contractible: the index 2 critical orbit attaches no 2 cell downstairs.
-/

namespace OMA.S_mo_504531

/-- The unit 2-sphere inside C x R. -/
abbrev S2 : Type := {p : ℂ × ℝ // Complex.normSq p.1 + p.2 ^ 2 = 1}

/-- Orbit relation of the rotation action of the unit circle on the first coordinate. -/
def orbRel (p q : S2) : Prop :=
  ∃ c : ℂ, Complex.normSq c = 1 ∧ q.1.1 = c * p.1.1 ∧ q.1.2 = p.1.2

/-- The invariant height function. -/
def height (p : S2) : ℝ := p.1.2

theorem main :
    (∀ p q : S2, orbRel p q → height q = height p) ∧
    (∀ p : S2, (∀ v : ℂ × ℝ, p.1.1.re * v.1.re + p.1.1.im * v.1.im + p.1.2 * v.2 = 0 → v.2 = 0)
      ↔ p.1.1 = 0) ∧
    (∀ p : S2, p.1.1 = 0 → p.1.2 = 1 ∨ p.1.2 = -1) ∧
    (∀ w : ℂ, Complex.normSq w ≤ 1 →
      Complex.normSq w + Real.sqrt (1 - Complex.normSq w) ^ 2 = 1) ∧
    (∀ e : ℂ, deriv (deriv (fun t : ℝ => Real.sqrt (1 - Complex.normSq ((t : ℂ) * e)))) 0
      = -Complex.normSq e) ∧
    (∀ e : ℂ, deriv (deriv (fun t : ℝ => -Real.sqrt (1 - Complex.normSq ((t : ℂ) * e)))) 0
      = Complex.normSq e) ∧
    (∃ E : Quot orbRel ≃ₜ Set.Icc (-1 : ℝ) 1, ∀ p : S2, (E (Quot.mk orbRel p) : ℝ) = height p) ∧
    ContractibleSpace (Quot orbRel) := by
  sorry

end OMA.S_mo_504531
