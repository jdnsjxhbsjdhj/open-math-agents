import Mathlib

namespace OMA.S_mo_385774

/-!
# Moduli of a disk with marked boundary points: cross-ratio PSL_2(R) invariance and 3-point gauge fixing

Source: https://mathoverflow.net/q/385774 (question body describes the moduli space M(S) of a
disk with n marked boundary points as a simple explicit example comparing hyperbolic coordinates
and complex-analytic coordinates modulo biholomorphisms PSL_2(R)).

Formalized here are the exact algebraic and geometric properties of boundary configurations
and cross-ratios under real Mobius transformations (PSL_2(R)):
(1) exact PSL_2(R) invariance of the cross-ratio cr(z1, z2, z3, z4) = ((z1 - z3)(z2 - z4)) /
    ((z1 - z4)(z2 - z3)) under every real Mobius map phi(z) = (a z + b) / (c z + d) with
    a d - b c != 0 (away from the pole c z_k + d = 0);
(2) exact anharmonic symmetry identities: cr(z1, z2, z4, z3) = cr(z1, z2, z3, z4)^{-1} and
    cr(z1, z3, z2, z4) = 1 - cr(z1, z2, z3, z4);
(3) strict cyclic-order positivity: whenever z1 < z2 < z3 < z4, we have cr(z1, z2, z3, z4) > 1;
(4) explicit orientation-preserving 3-point gauge fixing sending (z1, z2, z3) |-> (0, 1, infty)
    with positive determinant (z3 - z2)(z3 - z1)(z2 - z1) > 0, and exact bijection
    (1, infty) ~= R via t |-> log(t - 1) parametrizing the n = 4 disk moduli space M_{0,4}^+.

Not formalized: higher-genus Fenchel-Nielsen coordinates, Penner lambda-lengths, or period maps
of holomorphic differentials.

Credit: @yhay81
-/

noncomputable def crossRatio (z1 z2 z3 z4 : ℝ) : ℝ :=
  ((z1 - z3) * (z2 - z4)) / ((z1 - z4) * (z2 - z3))

noncomputable def rMob (a b c d z : ℝ) : ℝ := (a * z + b) / (c * z + d)

theorem main : (∀ (a b c d z1 z2 z3 z4 : ℝ), a * d - b * c ≠ 0 → c * z1 + d ≠ 0 → c * z2 + d ≠ 0 → c * z3 + d ≠ 0 → c * z4 + d ≠ 0 → z1 ≠ z4 → z2 ≠ z3 → crossRatio (rMob a b c d z1) (rMob a b c d z2) (rMob a b c d z3) (rMob a b c d z4) = crossRatio z1 z2 z3 z4) ∧ (∀ (z1 z2 z3 z4 : ℝ), z1 ≠ z2 → z1 ≠ z3 → z1 ≠ z4 → z2 ≠ z3 → z2 ≠ z4 → z3 ≠ z4 → crossRatio z1 z2 z4 z3 = (crossRatio z1 z2 z3 z4)⁻¹ ∧ crossRatio z1 z3 z2 z4 = 1 - crossRatio z1 z2 z3 z4) ∧ (∀ (z1 z2 z3 z4 : ℝ), z1 < z2 → z2 < z3 → z3 < z4 → 1 < crossRatio z1 z2 z3 z4) ∧ (∀ (z1 z2 z3 z4 : ℝ), z1 < z2 → z2 < z3 → let a := z3 - z2; let b := -z1 * (z3 - z2); let c := -(z2 - z1); let d := z3 * (z2 - z1); 0 < a * d - b * c ∧ rMob a b c d z1 = 0 ∧ rMob a b c d z2 = 1 ∧ c * z3 + d = 0 ∧ (z3 < z4 → rMob a b c d z4 < 0)) ∧ (∀ (y : ℝ), ∃! t : ℝ, 1 < t ∧ Real.log (t - 1) = y) := by sorry

end OMA.S_mo_385774
