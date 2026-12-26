import Mathlib

namespace OMA.S_mo_163963

/-!
# Smearing currents by families of diffeomorphisms: submersion necessity and regularization

Source: https://mathoverflow.net/q/163963 (question body claims that for a proper smooth family
phi : P x M -> M of diffeomorphisms with phi(., x) a submersion, the smeared current
S = int_P phi_{p*} T dp is smooth; comment [C2] notes that omitting the submersion hypothesis
fails, e.g. P = point and phi = id gives S = T).

Formalized here are the exact analytic mechanisms behind this claim and comment [C2]:
(1) exact failure without the submersion hypothesis (confirming comment [C2]): the 0-dimensional
    Dirac current delta_0(f) = f(0) cannot be represented by any bounded measurable density
    rho : R -> R (there is no M >= 0 with |rho(x)| <= M such that int_{-eps}^{eps} rho = 1
    for every eps > 0, since 2 M eps < 1 for small eps);
(2) exact regularization by translation smearing (phi_p(x) = x + p, a submersion in p): for any
    continuous f : R -> R and interval [a, b], the smeared function
    g(x) = int_a^b f(x + p) dp equals int_{x+a}^{x+b} f(u) du and is everywhere differentiable
    with exact derivative g'(x) = f(x + b) - f(x + a);
(3) exact linearity, positivity, and total-mass conservation of smeared functionals
    S(alpha) = int_a^b T_p(alpha) dp over a continuous family T_p;
(4) exact Jacobian scaling for a smooth 1D dilation family phi_p(x) = p x (p > 0):
    int_a^b f(p x) dp = x^{-1} int_{a x}^{b x} f(u) du for x > 0.

Not formalized: general manifold-level smoothness of smeared k-dimensional currents via
partitions of unity and the coarea formula.

Credit: @yhay81
-/

theorem main : (¬ ∃ (M : ℝ) (ρ : ℝ → ℝ), 0 ≤ M ∧ (∀ x : ℝ, |ρ x| ≤ M) ∧ ∀ ε : ℝ, 0 < ε → IntervalIntegrable ρ MeasureTheory.volume (-ε) ε ∧ (∫ x in (-ε)..ε, ρ x) = 1) ∧ (∀ (f : ℝ → ℝ) (a b x : ℝ), Continuous f → (∫ p in a..b, f (x + p)) = (∫ u in (x + a)..(x + b), f u) ∧ HasDerivAt (fun y : ℝ => ∫ p in a..b, f (y + p)) (f (x + b) - f (x + a)) x) ∧ (∀ (X : Type) (T : ℝ → (X → ℝ) → ℝ) (a b : ℝ) (c : ℝ) (α β : X → ℝ), a ≤ b → Continuous (fun p => T p α) → Continuous (fun p => T p β) → (∀ p : ℝ, T p (fun x => α x + β x) = T p α + T p β) → (∀ p : ℝ, T p (fun x => c * α x) = c * T p α) → (∫ p in a..b, T p (fun x => α x + β x)) = (∫ p in a..b, T p α) + (∫ p in a..b, T p β) ∧ (∫ p in a..b, T p (fun x => c * α x)) = c * (∫ p in a..b, T p α) ∧ ((∀ p : ℝ, 0 ≤ T p α) → 0 ≤ ∫ p in a..b, T p α)) ∧ (∀ (f : ℝ → ℝ) (a b x : ℝ), Continuous f → 0 < x → (∫ p in a..b, f (p * x)) = x⁻¹ * (∫ u in (a * x)..(b * x), f u)) := by sorry

end OMA.S_mo_163963
