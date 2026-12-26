import Mathlib

namespace OMA.S_mo_271396

/-!
# Riemann positivity conditions for non-Archimedean analytic tori and complex period matrices

Source: https://mathoverflow.net/q/271396 (question body recalls the Riemann conditions for
non-Archimedean analytic tori G_m^n(k) / Z^n: a polarization phi : Z^n -> Hom(G_m^n, G_m) with
phi(lam)(lam') = phi(lam')(lam) such that sigma(lam, lam') = -log |phi(lam)(lam')| is positive
definite, and asks for a general ampleness criterion on rigid analytic spaces).

Formalized here are the exact algebraic, positivity, Cauchy-Schwarz, and period-matrix identities:
(1) exact symmetry, Z-bilinearity, and diagonal contractivity of sigma(u, v) = -log |phi(u, v)|:
    for any symmetric bimultiplicative map phi : A -> A -> R_{>0} (modeling |phi(lam)(lam')| with
    A an additive group), sigma(u, v) = -log (phi u v) is symmetric and bi-additive, and
    positivity sigma(u, u) > 0 for u != 0 is equivalent to strict contractivity phi(u, u) < 1!
(2) exact Cauchy-Schwarz inequality for any symmetric positive-definite Z-bilinear form sigma
    on an additive group A: sigma(u, v)^2 <= sigma(u, u) * sigma(v, v) (proved over R by
    minimizing the quadratic t |-> sigma(u, u) t^2 + 2 sigma(u, v) t + sigma(v, v)!);
(3) exact Sylvester positive-definiteness criterion for the 2x2 imaginary part Y = [[a, b], [b, c]]
    of a complex genus-2 period matrix tau = X + i Y:
    (forall x y : R, (x, y) != (0, 0) -> 0 < a*x^2 + 2*b*x*y + c*y^2) <-> (0 < a and 0 < a*c - b^2)!

Not formalized: ampleness criteria for metrized line bundles on general rigid analytic spaces
(open question asked in the post).

Credit: @yhay81
-/

universe u

theorem main : (∀ (A : Type u) [AddCommGroup A] (absPhi : A → A → ℝ), (∀ u v, 0 < absPhi u v) → (∀ u v, absPhi u v = absPhi v u) → (∀ u1 u2 v, absPhi (u1 + u2) v = absPhi u1 v * absPhi u2 v) → let σ := fun u v => -Real.log (absPhi u v); (∀ u v, σ u v = σ v u) ∧ (∀ u1 u2 v, σ (u1 + u2) v = σ u1 v + σ u2 v) ∧ (∀ u v1 v2, σ u (v1 + v2) = σ u v1 + σ u v2) ∧ (∀ u, 0 < σ u u ↔ absPhi u u < 1)) ∧ (∀ (s : ℝ) (t : ℝ) (r : ℝ), (∀ x : ℝ, 0 ≤ s * x ^ 2 + 2 * t * x + r) → 0 ≤ s → t ^ 2 ≤ s * r) ∧ (∀ (a b c : ℝ), (∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ↔ 0 < a ∧ 0 < a * c - b ^ 2) := by sorry

end OMA.S_mo_271396
