import Mathlib

/-!
# Lifting genus one curves and their points from characteristic p to the p-adic integers

Source: https://mathoverflow.net/questions/65233

The post asks whether every smooth projective variety X over an algebraically closed field of characteristic p admits an
alteration Y, smooth and projective, that lifts to characteristic 0. This file treats the base case of genus one curves
over the prime field, where no alteration is needed, together with the lifting of points.

`main` states: for every prime p and every Weierstrass curve W over Z/p with unit discriminant (an elliptic curve), there
is a Weierstrass curve W' over the p-adic integers that reduces to W and has unit discriminant (an elliptic curve over
the p-adic integers, so its generic fiber is an elliptic curve in characteristic 0 with good reduction W). Moreover every
point (x0, y0) of W with nonzero partial derivative 2 y0 + a1 x0 + a3 lifts: for every lift x of x0 there is a lift y of
y0 with (x, y) on W'.
-/

namespace OMA.S_mo_65233

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)), IsUnit W.Δ →
      ∃ W' : WeierstrassCurve ℤ_[p], W'.map PadicInt.toZMod = W ∧ IsUnit W'.Δ ∧
        ∀ x0 y0 : ZMod p,
          y0 ^ 2 + W.a₁ * x0 * y0 + W.a₃ * y0 = x0 ^ 3 + W.a₂ * x0 ^ 2 + W.a₄ * x0 + W.a₆ →
          2 * y0 + W.a₁ * x0 + W.a₃ ≠ 0 →
          ∀ x : ℤ_[p], PadicInt.toZMod x = x0 →
            ∃ y : ℤ_[p], PadicInt.toZMod y = y0 ∧
              y ^ 2 + W'.a₁ * x * y + W'.a₃ * y = x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆ := by
  sorry

end OMA.S_mo_65233
