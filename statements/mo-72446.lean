import Mathlib

/-!
# A smooth proper family in characteristic p is not a fibre bundle for p-torsion coefficients

Source: https://mathoverflow.net/questions/72446

The post asks which notion plays the role of a smooth fibre bundle in characteristic p, with the stratification of
a proper morphism in mind. Over the complex numbers a smooth proper morphism is a fibre bundle, so all topological
invariants of the fibres are locally constant. `main` shows that this fails in characteristic p for invariants with
p-torsion coefficients, already for elliptic curves: in the family y^2 + t x y + y = x^3 over an algebraically closed
field of characteristic 2, with base t^3 != 1, every fibre is an elliptic curve, the fibre has exactly two points of
order dividing 2 for t != 0 and only one for t = 0. So a notion of fibre bundle has to be tested on coefficients
prime to p, or the base has to be stratified further even for smooth proper morphisms. The second part of `main` is
the contrast: over an algebraically closed field in which 2 is not zero, every Weierstrass curve with non-zero
discriminant has exactly four points of order dividing 2.

`curve K t` is the Weierstrass curve with a1 = t, a3 = 1 and a2 = a4 = a6 = 0. Points are the nonsingular points of
Mathlib with the point at infinity as zero, and the group law is the one of Mathlib.
-/

namespace OMA.S_mo_72446

/-- The Weierstrass curve `y ^ 2 + t * x * y + y = x ^ 3`. -/
def curve (K : Type) [Field K] (t : K) : WeierstrassCurve.Affine K := ⟨t, 0, 1, 0, 0⟩

theorem main :
    (∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] [DecidableEq K] (t : K), t ^ 3 ≠ 1 →
      (curve K t).Δ ≠ 0 ∧
      Nat.card {P : (curve K t).Point // P + P = 0} = if t = 0 then 1 else 2) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve.Affine K),
      (2 : K) ≠ 0 → W.Δ ≠ 0 → Nat.card {P : W.Point // P + P = 0} = 4) := by
  sorry

end OMA.S_mo_72446
