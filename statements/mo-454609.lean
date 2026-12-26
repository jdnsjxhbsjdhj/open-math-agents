import Mathlib

/-!
# Elliptic curves over the dual numbers in characteristic p: Frobenius forgets first order deformations

Source: https://mathoverflow.net/questions/454609

The post considers the functor from elliptic curves over a base X (with homomorphisms tensored with Z_ℓ) to
ℓ-adic local systems given by the Tate module, fully faithful over finite fields and number fields. It says
that full faithfulness obviously fails over F_q[ε] / (ε ^ 2), because the dual numbers have the same etale
site as F_q but more elliptic curves, and asks for other bases where it holds.

`main` treats the dual numbers k[ε] over a field k of characteristic p, with Weierstrass equations.
1. The p-th power map of k[ε] factors through k: x ^ p = incl ((red x) ^ p).
2. Hence the Frobenius twist of every Weierstrass curve over k[ε] is constant: it is the base change of the
   Frobenius twist of its reduction.
3. There is an elliptic curve W0 over k and an elliptic curve W' over k[ε] with reduction W0 that is not
   isomorphic (by any admissible change of variables over k[ε]) to the constant curve, although the Frobenius
   twists of W' and of the constant curve are equal.
-/

namespace OMA.S_mo_454609

/-- Reduction modulo ε. -/
def red (k : Type) [Field k] : DualNumber k →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom

/-- The inclusion of the constants. -/
def incl (k : Type) [Field k] : k →+* DualNumber k := TrivSqZeroExt.inlHom k k

/-- The Frobenius twist of a Weierstrass curve: all coefficients are raised to the power p. In
characteristic p this is the base change along the Frobenius endomorphism of the base ring. -/
def frobTwist {R : Type} [CommRing R] (p : ℕ) (W : WeierstrassCurve R) : WeierstrassCurve R :=
  ⟨W.a₁ ^ p, W.a₂ ^ p, W.a₃ ^ p, W.a₄ ^ p, W.a₆ ^ p⟩

theorem main :
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      -- 1. Frobenius of the dual numbers factors through the residue field
      (∀ x : DualNumber k, x ^ p = incl k ((red k x) ^ p)) ∧
      -- 2. the Frobenius twist of a curve over the dual numbers is constant
      (∀ W : WeierstrassCurve (DualNumber k),
        frobTwist p W = (frobTwist p (W.map (red k))).map (incl k)) ∧
      -- 3. a non trivial deformation with trivial Frobenius twist
      (∃ (W0 : WeierstrassCurve k) (W' : WeierstrassCurve (DualNumber k)),
        W0.IsElliptic ∧ W'.IsElliptic ∧ W'.map (red k) = W0 ∧
        (∀ C : WeierstrassCurve.VariableChange (DualNumber k), C • W0.map (incl k) ≠ W') ∧
        frobTwist p W' = frobTwist p (W0.map (incl k))) := by
  sorry

end OMA.S_mo_454609
