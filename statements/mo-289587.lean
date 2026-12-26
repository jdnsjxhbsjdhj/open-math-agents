import Mathlib

namespace OMA.S_mo_289587

/-!
# Bishop-Gromov model volume comparison and ratio monotonicity

Source: https://mathoverflow.net/q/289587 (question body discusses Anderson's Lemma for complete
Ricci-flat manifolds satisfying Vol(B(p, r)) >= (1 - eps) omega_n r^n).

Formalized here are the exact constant-curvature Bishop-Gromov model comparison and monotonicity
properties underlying Euclidean volume rigidity:
(1) strict space-form density comparison: for every r in (0, pi) and dimension n >= 2,
    0 < sin(r)^(n - 1) < r^(n - 1) < sinh(r)^(n - 1) (S^n < R^n < H^n);
(2) exact Bishop-Gromov ratio monotonicity: r |-> sin(r) / r is strictly decreasing on (0, pi),
    while r |-> sinh(r) / r is strictly increasing on (0, infinity), with common limit 1 as r -> 0+;
(3) exact spherical/Euclidean/hyperbolic ball-area comparison in dimension n = 2:
    for all r in (0, pi), 1 - cos(r) < r^2 / 2 < cosh(r) - 1 (integrals of sin, id, sinh on [0, r]);
(4) exact scaling invariance of the Euclidean volume ratio (c r)^n / (c r)^n = 1 for c, r > 0.

Not formalized: harmonic-coordinate C^(1,alpha) compactness or Cheeger-Colding rigidity proving
Anderson's epsilon-regularity lemma for Ricci-flat manifolds.

Credit: @yhay81
-/

theorem main : (∀ (n : ℕ) (r : ℝ), 2 ≤ n → 0 < r → r < Real.pi → 0 < (Real.sin r) ^ (n - 1) ∧ (Real.sin r) ^ (n - 1) < r ^ (n - 1) ∧ r ^ (n - 1) < (Real.sinh r) ^ (n - 1)) ∧ (StrictAntiOn (fun r : ℝ => Real.sin r / r) (Set.Ioo 0 Real.pi) ∧ StrictMonoOn (fun r : ℝ => Real.sinh r / r) (Set.Ioi 0) ∧ Filter.Tendsto (fun r : ℝ => Real.sin r / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧ Filter.Tendsto (fun r : ℝ => Real.sinh r / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧ (∀ r : ℝ, 0 < r → r < Real.pi → (∫ s in (0 : ℝ)..r, Real.sin s) = 1 - Real.cos r ∧ (∫ s in (0 : ℝ)..r, s) = r ^ 2 / 2 ∧ (∫ s in (0 : ℝ)..r, Real.sinh s) = Real.cosh r - 1 ∧ 1 - Real.cos r < r ^ 2 / 2 ∧ r ^ 2 / 2 < Real.cosh r - 1) ∧ (∀ (n : ℕ) (ω c r : ℝ), 0 < ω → 0 < c → 0 < r → (ω * (c * r) ^ n) / (ω * (c * r) ^ n) = 1) := by sorry

end OMA.S_mo_289587
