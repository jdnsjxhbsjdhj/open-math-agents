import Mathlib

namespace OMA.S_mo_373898

/-!
# Conical Kähler metric of angle 2 pi beta: geometry, L^1 density, and log-integrability

Source: https://mathoverflow.net/q/373898 (question body discusses conical Kähler-Einstein
currents omega_KE with cone angle 2 pi beta along a divisor D; comment [C0] highlights local
integrability of the volume density and of f = -log(omega_KE^n)).

Formalized here is the exact local conical Kähler model omega_beta = beta^2 |z|^(2 beta - 2)
i dz wedge dzbar on C for 0 < beta <= 1:
(1) geodesic cone radius and cone angle: for ds = beta r^(beta - 1) |dz|, the radial distance
    from 0 is rho(r) = int_0^r beta s^(beta - 1) ds = r^beta (verified via FTC on [eps, r] with
    eps -> 0+), and the circle of radius r has length 2 pi r * (beta r^(beta - 1)) = 2 pi beta rho(r),
    confirming exact cone angle 2 pi beta;
(2) potential and positivity on C*: the continuous Kähler potential phi(r) = r^(2 beta) satisfies
    r^(-1) d_r(r d_r phi(r)) = 4 beta^2 r^(2 beta - 2) > 0 for all r > 0;
(3) local L^1 integrability of the cone volume measure around 0: for all eps in (0, 1),
    int_eps^1 beta^2 r^(2 beta - 2) * r dr = (beta / 2) (1 - eps^(2 beta)) -> beta / 2 < infinity
    as eps -> 0+;
(4) local L^1 integrability of -log(omega_beta) around 0 (comment [C0]): for all eps in (0, 1),
    int_eps^1 r * log r dr = -1 / 4 - (eps^2 / 2 * log eps - eps^2 / 4) -> -1 / 4 < infinity
    as eps -> 0+ (so r * log(beta^2 r^(2 beta - 2)) is integrable near r = 0).

Not formalized: distributional Ricci curvature currents Ric(omega_KE) for general singular
Monge-Ampère measures on compact Kähler manifolds.

Credit: @yhay81
-/

theorem main : (∀ (β r : ℝ), 0 < β → 0 < r → (∀ ε : ℝ, 0 < ε → ε < r → (∫ s in ε..r, β * s ^ (β - 1)) = r ^ β - ε ^ β) ∧ Filter.Tendsto (fun ε : ℝ => ∫ s in ε..r, β * s ^ (β - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (r ^ β)) ∧ 2 * Real.pi * r * (β * r ^ (β - 1)) = 2 * Real.pi * β * r ^ β) ∧ (∀ (β r : ℝ), 0 < β → 0 < r → r⁻¹ * deriv (fun s : ℝ => s * deriv (fun t : ℝ => t ^ (2 * β)) s) r = 4 * β ^ 2 * r ^ (2 * β - 2) ∧ 0 < 4 * β ^ 2 * r ^ (2 * β - 2)) ∧ (∀ β : ℝ, 0 < β → (∀ ε : ℝ, 0 < ε → ε < 1 → (∫ r in ε..(1 : ℝ), β ^ 2 * r ^ (2 * β - 2) * r) = β / 2 * (1 - ε ^ (2 * β))) ∧ Filter.Tendsto (fun ε : ℝ => ∫ r in ε..(1 : ℝ), β ^ 2 * r ^ (2 * β - 2) * r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (β / 2))) ∧ ((∀ ε : ℝ, 0 < ε → ε < 1 → (∫ r in ε..(1 : ℝ), r * Real.log r) = -(1 / 4 : ℝ) - (ε ^ 2 / 2 * Real.log ε - ε ^ 2 / 4)) ∧ Filter.Tendsto (fun ε : ℝ => ∫ r in ε..(1 : ℝ), r * Real.log r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ)))) := by sorry

end OMA.S_mo_373898
