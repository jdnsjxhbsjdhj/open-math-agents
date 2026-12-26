import Mathlib

/-!
# Kronheimer's construction for Gamma = Z/2: the orbifold member of the family is flat C^2 / Z2

Source: https://mathoverflow.net/questions/482379

The post asks whether Kronheimer's hyperkahler quotients X_zeta with zeta on the walls
(union of Ker theta tensor R^3) exhaust the hyperkahler ALE orbifolds, and observes that for
C^2 / Z2 the only candidate seems to be the flat metric.

For Gamma = Z/2 (type A1) Kronheimer's data is M = H^2 = C^4 with coordinates (z1, z2, w1, w2),
G = U(1) acting by l . (z, w) = (l z, l^-1 w), with hyperkahler moment map
muR = |z1|^2 + |z2|^2 - |w1|^2 - |w2|^2 (real part) and muC = z1 w1 + z2 w2 (complex part),
and parameters zeta = (zetaR, zetaC) in R x C = R^3. The Cartan algebra is R with roots plus or
minus alpha, so the wall set is the single point zeta = 0.

main proves: (1) a point of the level set of zeta has a nontrivial stabilizer if and only if
zeta = 0 (so U(1) acts freely, X_zeta is smooth, exactly off the wall); (2) every level set is
nonempty; (3)-(5) the real linear map phi (x, y) = (x, y, y, -x) lands in the zero level set,
meets every U(1)-orbit there, and two points have the same orbit image exactly when they differ
by a sign, so phi induces a bijection C^2 / (plus or minus 1) to muR^-1(0) cap muC^-1(0) / U(1);
(6) phi is horizontal (orthogonal to the U(1)-orbits) and scales the metric by the constant 2,
so the quotient metric on X_0 is the flat metric of C^2 / Z2.
-/

namespace OMA.S_mo_482379

/-- Points of H^2 = C^4, as (z1, z2, w1, w2). -/
abbrev P := ℂ × ℂ × ℂ × ℂ

/-- The U(1) action l . (z, w) = (l z, l^-1 w). -/
noncomputable def act (l : ℂ) (p : P) : P :=
  (l * p.1, l * p.2.1, l⁻¹ * p.2.2.1, l⁻¹ * p.2.2.2)

/-- Real moment map. -/
noncomputable def muR (p : P) : ℝ :=
  Complex.normSq p.1 + Complex.normSq p.2.1 - Complex.normSq p.2.2.1 - Complex.normSq p.2.2.2

/-- Complex moment map. -/
def muC (p : P) : ℂ := p.1 * p.2.2.1 + p.2.1 * p.2.2.2

/-- The real linear section C^2 to the zero level set. -/
def phi (x y : ℂ) : P := (x, y, y, -x)

/-- Flat real inner product on C^4. -/
noncomputable def ip (p q : P) : ℝ :=
  (p.1 * (starRingEnd ℂ) q.1).re + (p.2.1 * (starRingEnd ℂ) q.2.1).re +
    (p.2.2.1 * (starRingEnd ℂ) q.2.2.1).re + (p.2.2.2 * (starRingEnd ℂ) q.2.2.2).re

/-- Infinitesimal generator of the U(1) action at p. -/
def gen (p : P) : P :=
  (Complex.I * p.1, Complex.I * p.2.1, -(Complex.I * p.2.2.1), -(Complex.I * p.2.2.2))

theorem main :
    (∀ (zR : ℝ) (zC : ℂ),
      (∃ p : P, muR p = zR ∧ muC p = zC ∧ ∃ l : ℂ, ‖l‖ = 1 ∧ l ≠ 1 ∧ act l p = p) ↔
        (zR = 0 ∧ zC = 0)) ∧
    (∀ (zR : ℝ) (zC : ℂ), ∃ p : P, muR p = zR ∧ muC p = zC) ∧
    (∀ x y : ℂ, muR (phi x y) = 0 ∧ muC (phi x y) = 0) ∧
    (∀ x y x' y' : ℂ, (∃ l : ℂ, ‖l‖ = 1 ∧ act l (phi x y) = phi x' y') ↔
        ((x' = x ∧ y' = y) ∨ (x' = -x ∧ y' = -y))) ∧
    (∀ p : P, muR p = 0 → muC p = 0 → ∃ l x y : ℂ, ‖l‖ = 1 ∧ act l (phi x y) = p) ∧
    (∀ x y u v u' v' : ℂ, ip (gen (phi x y)) (phi u v) = 0 ∧
        ip (phi u v) (phi u' v') =
          2 * ((u * (starRingEnd ℂ) u').re + (v * (starRingEnd ℂ) v').re)) := by
  sorry

end OMA.S_mo_482379
