import Mathlib

namespace OMA.S_mo_363586

/-!
# Scalar phi^4 statistical field theory action: Laplacian IBP, coercivity, convexity, and Z/2 symmetry

Source: https://mathoverflow.net/q/363586 (question body studies the Gibbs measure
Z^{-1} int D phi exp(-S(phi)) O(phi) with the phi^4 action
S(phi) = int (1/2 |nabla phi|^2 + 1/2 m^2 phi^2 + lambda phi^4), noting its rewrite via
the massive Laplacian -Delta + m^2 under decay; comment [C0] discusses expansion in phi and
nabla phi).

Formalized here are the exact analytic, convex, and statistical-mechanics properties of S(phi):
(1) exact 1D massive-Laplacian integration by parts: for C^2 phi on [a, b] with phi(a) = phi(b) = 0,
    int_a^b (phi'(x)^2 + m^2 phi(x)^2) dx = int_a^b phi(x) (-phi''(x) + m^2 phi(x)) dx;
(2) exact positivity, coercivity, and Boltzmann-weight bound for the phi^4 integrand when
    m^2 >= 0 and lambda > 0: L >= lambda phi^4 >= 0, L = 0 iff phi' = 0 and phi = 0, and
    0 < exp(-L) <= exp(-lambda phi^4) <= 1;
(3) exact Z/2 symmetry and strict convexity of the potential V(x) = 1/2 m^2 x^2 + lambda x^4
    (m^2 >= 0, lambda > 0): V(-x) = V(x), V''(x) = m^2 + 12 lambda x^2 >= 0, ConvexOn R V,
    and unique global minimum V(0) = 0;
(4) exact finite-lattice Gibbs expectation properties for an even action S(-phi) = S(phi):
    partition function Z = sum exp(-S) > 0, <1> = 1, <O^2> >= 0, and exact vanishing of every
    odd observable <O> = 0 (Z/2-symmetric phase).

Not formalized: existence of the continuum infinite-volume limit of the phi^4_d measure.

Credit: @yhay81
-/

theorem main : (∀ (a b m : ℝ) (φ : ℝ → ℝ), a ≤ b → φ a = 0 → φ b = 0 → (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (deriv φ) x) → ContinuousOn (deriv (deriv φ)) (Set.uIcc a b) → (∫ x in a..b, ((deriv φ x) ^ 2 + m ^ 2 * (φ x) ^ 2)) = ∫ x in a..b, φ x * (-deriv (deriv φ) x + m ^ 2 * φ x)) ∧ (∀ (p φ m lam : ℝ), 0 < lam → (let L : ℝ := (1 / 2) * p ^ 2 + (1 / 2) * m ^ 2 * φ ^ 2 + lam * φ ^ 4; lam * φ ^ 4 ≤ L ∧ 0 ≤ L ∧ (L = 0 ↔ p = 0 ∧ φ = 0) ∧ 0 < Real.exp (-L) ∧ Real.exp (-L) ≤ Real.exp (-(lam * φ ^ 4)) ∧ Real.exp (-(lam * φ ^ 4)) ≤ 1)) ∧ (∀ (m lam : ℝ), 0 ≤ m → 0 < lam → (let V : ℝ → ℝ := fun x => (1 / 2) * m ^ 2 * x ^ 2 + lam * x ^ 4; (∀ x : ℝ, V (-x) = V x) ∧ (∀ x : ℝ, deriv (deriv V) x = m ^ 2 + 12 * lam * x ^ 2) ∧ ConvexOn ℝ Set.univ V ∧ (∀ x : ℝ, V 0 ≤ V x ∧ (V x = V 0 ↔ x = 0)))) ∧ (∀ (Ω : Type) [Fintype Ω] [AddCommGroup Ω] (S O : Ω → ℝ), (∀ ω : Ω, S (-ω) = S ω) → (∀ ω : Ω, O (-ω) = -O ω) → (let Z : ℝ := ∑ ω : Ω, Real.exp (-S ω); (Nonempty Ω → 0 < Z) ∧ (Nonempty Ω → Z⁻¹ * (∑ ω : Ω, Real.exp (-S ω) * 1) = 1) ∧ 0 ≤ Z⁻¹ * (∑ ω : Ω, Real.exp (-S ω) * (O ω) ^ 2) ∧ Z⁻¹ * (∑ ω : Ω, Real.exp (-S ω) * O ω) = 0)) := by sorry

end OMA.S_mo_363586
