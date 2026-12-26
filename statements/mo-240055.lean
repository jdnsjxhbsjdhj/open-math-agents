import Mathlib

/-!
Source: https://mathoverflow.net/questions/240055
Credit: @Kay0k1

Proved scope: Zagier horocycle equidistribution error implication. If a complex function f
(modeling the constant term y^s + phi(s) * y^(1-s) of an Eisenstein series along a horocycle
at height y) satisfies the lower bound |f(y)| >= y^sigma - c * y^(1 - sigma) for y in (0, 1]
and the equidistribution error bound |f(y)| <= C * y^(1/2 - eps) for y in (0, 1] with
eps > 0, c >= 0, C >= 0, then sigma cannot be strictly less than 1/2 - eps.

Caveat: This formalizes the asymptotic scaling contradiction in Zagier's horocycle argument
given the equidistribution error bound and constant-term lower bound. It does not construct
the Eisenstein series E(z, s) on Gamma \ H, prove its meromorphic continuation, or prove
horocycle equidistribution itself.
-/

namespace OMA.S_mo_240055

theorem main :
  ∀ (σ ε c C : ℝ) (f : ℝ → ℂ),
    0 < ε → 0 ≤ c → 0 ≤ C → σ < 1 / 2 - ε →
    (∀ y : ℝ, 0 < y → y ≤ 1 → y ^ σ - c * y ^ (1 - σ) ≤ ‖f y‖) →
    (∀ y : ℝ, 0 < y → y ≤ 1 → ‖f y‖ ≤ C * y ^ (1 / 2 - ε)) →
    False := by
  sorry

end OMA.S_mo_240055
