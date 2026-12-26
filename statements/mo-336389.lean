import Mathlib

/-!
# Connected sums of curves as smoothings of a degeneration

Source: https://mathoverflow.net/questions/336389

Every field of characteristic not two carries the hyperelliptic curves y ^ 2 = f(x) with f of odd degree. Given
C1 : y ^ 2 = x * p(x) of genus g1 and C2 : y ^ 2 = q(x) of genus g2, the branch point 0 of C1 is glued to the
branch point at infinity of C2 by the one parameter family
  C_t : y ^ 2 = p(x) * t ^ deg(q) * q(x / t).
For all but finitely many t this is a smooth geometrically connected curve of genus g1 + g2 with a rational
point at infinity. At t = 0 it becomes y ^ 2 = x ^ (2 * g2) * (x * p(x)), a curve birational to C1, and after
the rescaling x = s ^ 2 * u, y = s ^ (2 * g2 + 1) * v, t = s ^ 2 the limit s = 0 is the twist
v ^ 2 = p(0) * q(u) of C2.

The genus is defined intrinsically as the number of Weierstrass gaps at the point at infinity: the natural
numbers that are not the pole order of a function regular on the affine curve. The affine coordinate ring is
K[x][y] / (y ^ 2 - f), and the pole order at infinity of a nonzero element is the degree of its norm to K[x].
-/

namespace OMA.S_mo_336389

open Polynomial

/-- The coordinate ring K[x][y] / (y ^ 2 - f) of the affine curve. -/
abbrev Coord {K : Type} [Field K] (f : K[X]) : Type := QuadraticAlgebra K[X] f 0

/-- Pole order at the point at infinity of a function regular on the affine curve. -/
noncomputable def poleOrder {K : Type} [Field K] {f : K[X]} (h : Coord f) : ℕ :=
  (QuadraticAlgebra.norm h).natDegree

/-- The number of Weierstrass gaps at the point at infinity. -/
noncomputable def genus {K : Type} [Field K] (f : K[X]) : ℕ :=
  {n : ℕ | ∀ h : Coord f, h ≠ 0 → poleOrder h ≠ n}.ncard

/-- Jacobian criterion on geometric points of the affine curve y ^ 2 = f(x). -/
def AffineSmooth {K : Type} [Field K] (f : K[X]) : Prop :=
  ∀ x y : AlgebraicClosure K, y ^ 2 = aeval x f → ¬ (2 * y = 0 ∧ aeval x (derivative f) = 0)

/-- A smooth curve y ^ 2 = f(x), f monic of odd degree, geometrically integral, of the given genus. -/
structure IsCurve {K : Type} [Field K] (f : K[X]) (g : ℕ) : Prop where
  monic : f.Monic
  odd : Odd f.natDegree
  smooth : AffineSmooth f
  integral : IsDomain (Coord (f.map (algebraMap K (AlgebraicClosure K))))
  genus_eq : genus f = g

/-- The member of the family at the parameter t: p(x) times t ^ deg(q) * q(x / t),
the second factor being the polynomial with coefficients q_i * t ^ (deg(q) - i). -/
noncomputable def connectedSum {K : Type} [Field K] (p q : K[X]) (t : K) : K[X] :=
  p * q.scaleRoots t

theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (p q : K[X]) (g₁ g₂ : ℕ),
    IsCurve (X * p) g₁ → IsCurve q g₂ →
    -- the general member is a smooth curve of genus g₁ + g₂
    {t : K | ¬ IsCurve (connectedSum p q t) (g₁ + g₂)}.Finite ∧
    -- the special member is birational to the first curve
    connectedSum p q 0 = (X ^ g₂) ^ 2 * (X * p) ∧
    -- the rescaled special member is a twist of the second curve
    (∀ s : K, (connectedSum p q (s ^ 2)).comp (C (s ^ 2) * X) =
      C (s ^ (2 * g₂ + 1)) ^ 2 * (p.comp (C (s ^ 2) * X) * q)) ∧
    p.comp (C ((0 : K) ^ 2) * X) * q = C (p.coeff 0) * q ∧ p.coeff 0 ≠ 0 := by
  sorry

end OMA.S_mo_336389
