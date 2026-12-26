import Mathlib

/-!
# Elementary uniform bounds for the 2-primary and 3-primary torsion of elliptic curves over Q

Source: https://mathoverflow.net/questions/495528

The question asks how hard it is to prove a uniform bound (for example 70) for the torsion of E(Q),
without the machinery of Mazur's theorem. Main proves, for every elliptic curve E over Q and with
constants independent of E, the bounds obtained from the group law and the ordering of Q alone:
the group E(Q)[2^n] has at most 2^(n+1) elements and E(Q)[3^n] has at most 3^n elements, for all n.
In particular E(Q)[2], E(Q)[4] and E(Q)[3] have at most 4, 8 and 3 elements.
The bounds depend on n, so no bound for the whole torsion subgroup follows from main.
-/

namespace OMA.S_mo_495528

/-- The `m`-torsion `E(Q)[m]` of the Mordell-Weil group of `W`. -/
def torsionPoints (W : WeierstrassCurve ℚ) (m : ℕ) : Set W.toAffine.Point :=
  {P | m • P = 0}

theorem main :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (n : ℕ),
      ((torsionPoints W (2 ^ n)).Finite ∧ (torsionPoints W (2 ^ n)).ncard ≤ 2 ^ (n + 1)) ∧
      ((torsionPoints W (3 ^ n)).Finite ∧ (torsionPoints W (3 ^ n)).ncard ≤ 3 ^ n) := by
  sorry

end OMA.S_mo_495528
