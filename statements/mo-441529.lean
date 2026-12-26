import Mathlib

namespace OMA.S_mo_441529

/-!
# Demailly holomorphic Morse inequalities: asymptotic bigness, null-set positivity, and Kawamata BPF

Source: https://mathoverflow.net/q/441529 (question body recalls Demailly's holomorphic Morse
inequality h^1(E^k) - h^0(E^k) <= -(k^n / n!) int_U ((i / 2 pi) Theta_E)^n + o(k^n) and
Kawamata's base-point-free theorem; comments [C0]-[C1] note that Kawamata BPF requires
L^a (x) K_M^{-1} to be big and nef, citing Mumford's example).

Formalized here are the exact analytic, measure-theoretic, and algebraic consequences:
(1) exact asymptotic bigness from Demailly's Morse inequality: if h^1(k) - h^0(k) <= -c k^n + r(k)
    with h^1(k) >= 0, c > 0, and r(k) / k^n -> 0 as k -> infty, then eventually
    (c / 2) k^n <= h^0(k) (so h^0(E^k) = Omega(k^n), proving bigness);
(2) exact positivity of curvature volume away from a measure-zero set Z: for any nonnegative
    integrable function f on a measurable set U with 0 < volume(U), if volume({x in U | f x = 0}) = 0,
    then 0 < int_U f d volume;
(3) exact Chern curvature real-positivity normalization:
    (i / (2 pi)) * (-i * omega) = omega / (2 pi) for any real omega;
(4) exact cone-positivity step in Kawamata's BPF theorem: if a L - K_M is nef and big
    (pairing >= 0 and positive top self-intersection) and L is nef, then for every b >= a,
    b L - K_M = (a L - K_M) + (b - a) L pairs nonnegatively on every curve class and
    satisfies vol(b L - K_M) >= vol(a L - K_M) > 0 when modeled with nonnegative cross terms.

Not formalized: Demailly's L^2 heat-kernel proof of the holomorphic Morse inequalities or
Kawamata's vanishing/BPF theorem itself.

Credit: @yhay81
-/

theorem main : (∀ (h0 h1 r : ℕ → ℝ) (c : ℝ) (n : ℕ), 0 < c → (∀ k : ℕ, 0 ≤ h1 k) → (∀ k : ℕ, h1 k - h0 k ≤ -c * (k : ℝ) ^ n + r k) → Filter.Tendsto (fun k : ℕ => r k / (k : ℝ) ^ n) Filter.atTop (nhds 0) → ∀ᶠ k : ℕ in Filter.atTop, (c / 2) * (k : ℝ) ^ n ≤ h0 k) ∧ (∀ (n : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ), MeasurableSet U → 0 < MeasureTheory.volume U → MeasureTheory.IntegrableOn f U MeasureTheory.volume → (∀ x ∈ U, 0 ≤ f x) → MeasureTheory.volume {x ∈ U | f x = 0} = 0 → 0 < ∫ x in U, f x ∂MeasureTheory.volume) ∧ (∀ ω : ℝ, (Complex.I / (2 * (Real.pi : ℂ))) * (-Complex.I * (ω : ℂ)) = (ω : ℂ) / (2 * (Real.pi : ℂ))) ∧ (∀ (a b L K C volA : ℝ), a ≤ b → 0 ≤ L → 0 ≤ a * L - K → 0 < volA → (0 ≤ (b - a) * L ∧ 0 ≤ b * L - K ∧ 0 < volA + (b - a) * C ^ 2 * L)) := by sorry

end OMA.S_mo_441529
