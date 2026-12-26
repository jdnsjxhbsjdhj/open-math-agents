import Mathlib

namespace OMA.S_mo_483629

/-!
# Bessel potential spaces, Hardy-BMO duality cancellation, and complex interpolation exponents

Source: https://mathoverflow.net/q/483629 (question body notes that Bessel potential spaces H^{s,p}
coincide with Triebel-Lizorkin spaces F^s_{p,2} for 1 < p < infty and asks about p = 1, infty,
and interpolation with W^{s,1}; comment [C0] points to Hardy H^1 and BMO).

Formalized here are the exact Fourier-symbol, integer-order Sobolev, H^1-BMO duality/oscillation,
and complex-interpolation exponent identities:
(1) exact Bessel potential symbol <xi>^s = (1 + |xi|^2)^{s/2}: strict positivity, group law
    <xi>^s * <xi>^t = <xi>^{s+t}, <xi>^0 = 1, <xi>^{-s} = (<xi>^s)^{-1}, and exact two-sided
    equivalence with 1 + |xi|: (1/2) (1 + |xi|) <= <xi>^1 <= 1 + |xi|;
(2) exact integer-order s = 2 Bessel-Sobolev norm symbol identity:
    (1 + |xi|^2)^2 = 1 + 2 |xi|^2 + |xi|^4 (matching ||(1 - Delta) u||_2^2 = ||u||_2^2 +
    2 ||nabla u||_2^2 + ||Delta u||_2^2);
(3) exact Hardy H^1 - BMO cancellation property (matching [C0]): for every integrable function f
    on [a, b] with zero mean (int_a^b f = 0), int_a^b f(x) * (g(x) + c) dx = int_a^b f(x) * g(x) dx
    for every constant c in R (so pairing depends only on g modulo constants!), and exact BMO
    mean-oscillation bound: if |g(x)| <= M on [a, b] (a < b), then
    (b - a)^{-1} int_a^b |g(x) - g_bar| dx <= 2 * M;
(4) exact complex-interpolation exponent relation between H^1 (p_0 = 1) and BMO (p_1 = infty):
    for theta in [0, 1], 1 / p = (1 - theta) / 1 + theta / infty = 1 - theta gives p = 1 / (1 - theta),
    recovering L^2 / H^{s,2} at theta = 1/2 (and strict monotonicity 1 < p < infty for 0 < theta < 1!).

Not formalized: Littlewood-Paley equivalence H^{s,p} = F^s_{p,2} or Fefferman's H^1-BMO duality
theorem on R^n.

Credit: @yhay81
-/

noncomputable def besselSym (ξ s : ℝ) : ℝ := (1 + ξ ^ 2) ^ (s / 2)

theorem main : (∀ (ξ s t : ℝ), 0 < besselSym ξ s ∧ besselSym ξ s * besselSym ξ t = besselSym ξ (s + t) ∧ besselSym ξ 0 = 1 ∧ besselSym ξ (-s) = (besselSym ξ s)⁻¹) ∧ (∀ ξ : ℝ, (1 / 2 : ℝ) * (1 + |ξ|) ≤ besselSym ξ 1 ∧ besselSym ξ 1 ≤ 1 + |ξ|) ∧ (∀ ξ : ℝ, besselSym ξ 2 ^ 2 = 1 + 2 * ξ ^ 2 + ξ ^ 4) ∧ (∀ (a b c : ℝ) (f g : ℝ → ℝ), a ≤ b → ContinuousOn f (Set.Icc a b) → ContinuousOn g (Set.Icc a b) → (∫ x in a..b, f x) = 0 → ∫ x in a..b, f x * (g x + c) = ∫ x in a..b, f x * g x) ∧ (∀ (a b M : ℝ) (g : ℝ → ℝ), a < b → ContinuousOn g (Set.Icc a b) → (∀ x ∈ Set.Icc a b, |g x| ≤ M) → let gbar := (b - a)⁻¹ * ∫ x in a..b, g x; (b - a)⁻¹ * ∫ x in a..b, |g x - gbar| ≤ 2 * M) ∧ (∀ θ : ℝ, 0 < θ → θ < 1 → 1 < (1 - θ)⁻¹ ∧ (θ = 1 / 2 → (1 - θ)⁻¹ = 2)) := by sorry

end OMA.S_mo_483629
