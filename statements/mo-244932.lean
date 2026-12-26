import Mathlib

namespace OMA.S_mo_244932

/-!
# Kähler-Einstein Poincaré cusp metric on the punctured disk: curvature, area, and completeness

Source: https://mathoverflow.net/q/244932 (question body considers a Kähler-Einstein metric
omega_E satisfying Ric(omega_E) = -omega_E on X \ D and singular Hermitian metrics induced by
1 / omega_E^n).

Formalized here is the exact local normal-form model of omega_E near a simple normal crossings
divisor D = {0} inside the punctured unit disk D* = {0 < |z| < 1}, namely the Poincaré cusp metric
g_E(r) = 1 / (2 r^2 (log r)^2) = 2 / (r^2 (log(r^2))^2):
(1) exact Kähler-Einstein equation Ric(g_E) = -g_E: for all r in (0, 1),
    -(1 / 4) * r^(-1) * d_r(r * d_r(log(g_E(r)))) = -g_E(r);
(2) exact finite cusp area: for every eps in (0, 1/2), int_eps^(1/2) g_E(r) * r dr =
    1 / (2 log 2) - 1 / (2 (-log eps)), which converges to 1 / (2 log 2) < infinity as eps -> 0+;
(3) exact metric completeness at the puncture D = {0}: for every eps in (0, 1/2), the radial
    geodesic length int_eps^(1/2) sqrt(g_E(r)) dr = (log(-log eps) - log(log 2)) / sqrt 2, which
    diverges to +infinity as eps -> 0+;
(4) positivity of the metric density and divergence of g_E(r) to +infinity as r -> 0+ (so the
    induced singular Hermitian metric h = 1 / g_E vanishes as 2 r^2 (log r)^2 -> 0 at D).

Not formalized: global Tsuji/Demailly minimal singular metrics on log-general-type Kähler pairs
(X, D) (the question asked in the post).

Credit: @yhay81
-/

noncomputable def cuspG (r : ℝ) : ℝ := 1 / (2 * r ^ 2 * (Real.log r) ^ 2)

theorem main : (∀ r : ℝ, 0 < r → r < 1 → 0 < cuspG r ∧ -(1 / 4 : ℝ) * r⁻¹ * deriv (fun s : ℝ => s * deriv (fun t : ℝ => Real.log (cuspG t)) s) r = -cuspG r) ∧ ((∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (∫ r in ε..(1 / 2 : ℝ), cuspG r * r) = 1 / (2 * Real.log 2) - 1 / (2 * (-Real.log ε))) ∧ Filter.Tendsto (fun ε : ℝ => ∫ r in ε..(1 / 2 : ℝ), cuspG r * r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * Real.log 2)))) ∧ ((∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (∫ r in ε..(1 / 2 : ℝ), Real.sqrt (cuspG r)) = (Real.log (-Real.log ε) - Real.log (Real.log 2)) / Real.sqrt 2) ∧ Filter.Tendsto (fun ε : ℝ => ∫ r in ε..(1 / 2 : ℝ), Real.sqrt (cuspG r)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧ Filter.Tendsto (fun r : ℝ => (cuspG r)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry

end OMA.S_mo_244932
