import Mathlib

namespace OMA.S_mo_284154

/-!
# Connes-Moscovici signature homotopy: algebraic Dirac-signature identities and spectral transform

Source: https://mathoverflow.net/q/284154 (question body examines the Connes-Moscovici spectral
triple signature operator, where D = d + d*, S = d d* - d* d, Delta = d d* + d* d = D^2, and
asks about the homotopy T_t = Delta^{(-1+t)/2} (d d* - d* d) for t in [0, 1]).

Formalized here are the exact algebraic and spectral identities underlying this homotopy:
(1) exact operator-algebra identities for any ring elements d, ds with d^2 = 0 and ds^2 = 0:
    setting D = d + ds, S = d ds - ds d, and Delta = d ds + ds d, we have Delta = D^2,
    Delta commutes with d, ds, D, and S, S^2 = Delta^2 (so |S| = Delta), and S anticommutes
    with D (S D = -D S);
(2) exact spectral homotopy of symbols sigma_t(lam) = lam^{(-1+t)/2} * (eps * lam) for lam > 0,
    eps in {1, -1}, and t in [0, 1]: sigma_t(lam) = eps * lam^{(1+t)/2}, matching order-1
    sigma_0 = eps * sqrt(lam) and order-2 sigma_1 = eps * lam, with constant sign
    sigma_t(lam) / |sigma_t(lam)| = eps and strict ellipticity |sigma_t(lam)| > 0 for all t;
(3) exact bounded transform F(x) = x / sqrt(1 + x^2): strictly increasing, odd, bounded in
    (-1, 1), and satisfying F(x)^2 -> 1 as x -> +infty and x -> -infty.

Not formalized: K-homology class invariance or analytic pseudodifferential operator homotopy
on noncommutative crossed-product algebras.

Credit: @yhay81
-/

noncomputable def boundedTransform (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

theorem main : (∀ (R : Type) [Ring R] (d ds : R), d * d = 0 → ds * ds = 0 → let D := d + ds; let S := d * ds - ds * d; let Δ := d * ds + ds * d; Δ = D * D ∧ Δ * d = d * Δ ∧ Δ * ds = ds * Δ ∧ Δ * D = D * Δ ∧ Δ * S = S * Δ ∧ S * S = Δ * Δ ∧ S * D = -(D * S)) ∧ (∀ (lam ε t : ℝ), 0 < lam → (ε = 1 ∨ ε = -1) → let σ := lam ^ ((-1 + t) / 2) * (ε * lam); σ = ε * lam ^ ((1 + t) / 2) ∧ |σ| = lam ^ ((1 + t) / 2) ∧ 0 < |σ| ∧ σ / |σ| = ε) ∧ (∀ (x : ℝ), boundedTransform (-x) = -boundedTransform x ∧ |boundedTransform x| < 1) ∧ StrictMono boundedTransform ∧ Filter.Tendsto (fun x : ℝ => boundedTransform x ^ 2) Filter.atTop (nhds 1) ∧ Filter.Tendsto (fun x : ℝ => boundedTransform x ^ 2) Filter.atBot (nhds 1) := by sorry

end OMA.S_mo_284154
