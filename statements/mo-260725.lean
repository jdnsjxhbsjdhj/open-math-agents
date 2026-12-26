import Mathlib

namespace OMA.S_mo_260725

/-!
# Atiyah-Bott / Duistermaat-Heckman localization on S^2 and CP^1, CP^2

Source: https://mathoverflow.net/q/260725 (question body recalls the Atiyah-Bott-Berline-Vergne-
Witten localization formula (2 pi)^(-dim(M)/2) int_M omega = sum_{p in Fix} omega^0(p) / det^(1/2)(L_p)
for an S^1 action with isolated fixed points, and asks about higher-dimensional fixed loci).

Formalized here are the exact analytic and algebraic instances of this localization formula:
(1) Duistermaat-Heckman exactness on the round 2-sphere S^2 with height Hamiltonian H = cos(theta):
    for every t != 0, int_0^pi int_0^{2 pi} exp(-t cos theta) sin theta d phi d theta =
    2 pi * (exp(t) / t + exp(-t) / (-t)), matching the fixed-point sum at the north and south poles
    with equivariant Euler weights +t and -t;
(2) taking t -> 0 along punctured neighborhoods recovers the exact spherical area
    Area(S^2) = 4 pi = 2 pi * int_0^pi sin theta d theta;
(3) exact equivariant localization algebraic identities on CP^1 (for distinct weights lam0 != lam1)
    for degrees 0 and 1: 1/(lam1 - lam0) + 1/(lam0 - lam1) = 0 and
    lam1/(lam1 - lam0) + lam0/(lam0 - lam1) = 1;
(4) exact equivariant localization algebraic identities on CP^2 (for pairwise distinct weights
    lam0, lam1, lam2) for degrees 0, 1, and 2:
    sum_i 1/prod_{j!=i}(lam_i - lam_j) = 0, sum_i lam_i/prod_{j!=i}(lam_i - lam_j) = 0, and
    sum_i lam_i^2/prod_{j!=i}(lam_i - lam_j) = 1.

Not formalized: general Atiyah-Bott-Berline-Vergne localization for arbitrary compact manifolds
or positive-dimensional fixed submanifolds (the open/survey question asked in the post).

Credit: @yhay81
-/

theorem main : (∀ t : ℝ, t ≠ 0 → (∫ θ in (0 : ℝ)..Real.pi, (∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-t * Real.cos θ) * Real.sin θ)) = 2 * Real.pi * (Real.exp t / t + Real.exp (-t) / (-t))) ∧ (Filter.Tendsto (fun t : ℝ => 2 * Real.pi * (Real.exp t / t + Real.exp (-t) / (-t))) (nhdsWithin 0 ({0}ᶜ)) (nhds (4 * Real.pi)) ∧ (∫ θ in (0 : ℝ)..Real.pi, (∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ)) = 4 * Real.pi) ∧ (∀ (lam0 lam1 : ℝ), lam0 ≠ lam1 → 1 / (lam1 - lam0) + 1 / (lam0 - lam1) = 0 ∧ lam1 / (lam1 - lam0) + lam0 / (lam0 - lam1) = 1) ∧ (∀ (lam0 lam1 lam2 : ℝ), lam0 ≠ lam1 → lam1 ≠ lam2 → lam0 ≠ lam2 → let d0 := (lam0 - lam1) * (lam0 - lam2); let d1 := (lam1 - lam0) * (lam1 - lam2); let d2 := (lam2 - lam0) * (lam2 - lam1); 1 / d0 + 1 / d1 + 1 / d2 = 0 ∧ lam0 / d0 + lam1 / d1 + lam2 / d2 = 0 ∧ lam0 ^ 2 / d0 + lam1 ^ 2 / d1 + lam2 ^ 2 / d2 = 1) := by sorry

end OMA.S_mo_260725
