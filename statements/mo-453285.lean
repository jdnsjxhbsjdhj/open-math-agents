import Mathlib

/-!
# Teichmuller versus harmonic Beltrami coefficients of a quadratic differential: the pointwise comparison

Source: https://mathoverflow.net/questions/453285
Credit: @Kay0k1

The post compares two maps called Bers embeddings: the one of Imayoshi and Taniguchi (Schwarzian
derivatives, landing in quadratic differentials, with tangent vectors represented by harmonic
Beltrami differentials conj(q)/rho) and the one of Farb and Margalit, which sends a quadratic
differential q of norm k < 1 to the Teichmuller deformation with Beltrami coefficient
k conj(q)/|q|; it asks whether they are inverse to each other and whether the pullback of
the pairing is the Weil-Petersson metric. The answer is no on both counts, and the reason is
visible pointwise. Main proves, for the two pointwise recipes teich k q = k conj(q)/|q| and
harm rho q = conj(q)/rho with rho > 0: (1) for q nonzero and k >= 0 the Teichmuller
coefficient has modulus exactly k and its pairing with q is k |q|, the L1 density defining
the Teichmuller norm; (2) it is invariant under positive rescaling of q, and (3) it is not
additive in q, so the Farb-Margalit parametrization is not linear; (4) the harmonic recipe is
additive and conjugate-linear, and (5) its pairing with q is |q|^2 / rho, the L2 density
defining the Weil-Petersson metric.
Scope: pointwise algebra of the two Beltrami recipes only. Teichmuller space, the Schwarzian
derivative, the Bers embedding itself, integration over the surface and the metrics are not
formalized. Weak fit (pointwise model), flagged.
-/

namespace OMA.S_mo_453285

/-- The Teichmuller Beltrami coefficient k conj(q) / |q| at a point. -/
noncomputable def teich (k : ℝ) (q : ℂ) : ℂ :=
  (k : ℂ) * (starRingEnd ℂ) q / ((‖q‖ : ℝ) : ℂ)

/-- The harmonic Beltrami coefficient conj(q) / rho at a point. -/
noncomputable def harm (ρ : ℝ) (q : ℂ) : ℂ :=
  (starRingEnd ℂ) q / (ρ : ℂ)

theorem main :
    ∀ (ρ : ℝ), 0 < ρ →
      (∀ (k : ℝ) (q : ℂ), 0 ≤ k → q ≠ 0 →
        ‖teich k q‖ = k ∧ teich k q * q = ((k * ‖q‖ : ℝ) : ℂ)) ∧
      (∀ (k c : ℝ) (q : ℂ), 0 < c → teich k ((c : ℂ) * q) = teich k q) ∧
      (teich 1 (1 + 1) ≠ teich 1 1 + teich 1 1) ∧
      (∀ (q q' c : ℂ), harm ρ (q + q') = harm ρ q + harm ρ q' ∧
        harm ρ (c * q) = (starRingEnd ℂ) c * harm ρ q) ∧
      (∀ (q : ℂ), harm ρ q * q = ((‖q‖ ^ 2 / ρ : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_453285
