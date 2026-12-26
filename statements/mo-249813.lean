import Mathlib

/-!
Source: https://mathoverflow.net/questions/249813
Credit: @Kay0k1

Relative semialgebraic approximation for sphere targets. X compact in real n-space, A the part of X where the polynomial q vanishes, f a continuous map to the unit sphere that is polynomial on A. Then f is homotopic rel A, inside the sphere, to a normalized polynomial map (a Nash map). The proof is Stone-Weierstrass with weights in the ideal of q.

Scope: PARTIAL: answers Q2 for Y equal to a sphere, under the assumption that f restricted to A is polynomial (not just semialgebraic). Q1 over general real closed fields and general smooth Y are not treated. The simplex with its boundary is covered by taking q as the product of barycentric coordinates.
-/

namespace OMA.S_mo_249813

theorem main :
  ∀ (n m : ℕ) (X : Set (Fin n → ℝ)), IsCompact X →
      ∀ (q : MvPolynomial (Fin n) ℝ) (p₀ : Fin m → MvPolynomial (Fin n) ℝ)
        (f : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)),
      (∀ x : X, MvPolynomial.eval x.1 q = 0 → ∀ j, (f x).1 j = MvPolynomial.eval x.1 (p₀ j)) →
      ∃ (P : Fin m → MvPolynomial (Fin n) ℝ) (V : X → EuclideanSpace ℝ (Fin m))
        (H : C(X × Set.Icc (0:ℝ) 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)),
        (∀ x j, V x j = MvPolynomial.eval x.1 (P j)) ∧
        (∀ x : X, V x ≠ 0 ∧ ‖V x - (f x).1‖ < 1) ∧
        (∀ x, H (x, 0) = f x) ∧
        (∀ x, (H (x, 1)).1 = ‖V x‖⁻¹ • V x) ∧
        (∀ (x : X) t, MvPolynomial.eval x.1 q = 0 → H (x, t) = f x) := by
  sorry

end OMA.S_mo_249813
