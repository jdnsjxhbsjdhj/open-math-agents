import Mathlib

/-!
# Triples (E, P, Q) and modular curves: the Legendre family for N = 2, rigidity for all N

Source: https://mathoverflow.net/questions/306099

The question asks for an explicit bijection between the points of a plane affine model of the
reduction of the modular curve `Y(N)` over the algebraic closure of `F_p` (`p` not dividing `N`)
and the triples `(E, P, Q)`, where `E` is an elliptic curve and `P, Q` is a basis of `E[N]`, up to
isomorphism. This file states the answer for `N = 2` ONLY (a partial result): over an algebraically
closed field `k` in which `2` is nonzero, the model is the `l`-line without `0` and `1`, and the
bijection is `l ↦ (y^2 = x (x - 1) (x - l), (0, 0), (1, 0))`, the Legendre family. For a general
`N` only a rigidity statement about the curve `V` of the question is included (see below).

Conventions.
* Curves are Weierstrass curves of Mathlib, points are `WeierstrassCurve.Affine.Point` with the
  group law of Mathlib. A basis of `E[2]` is given as two distinct nonzero points killed by `2`.
* An isomorphism of triples is an admissible change of variables `C = (u, r, s, t)` of Mathlib:
  `C • W = W2` means that `(X, Y) ↦ (u^2 X + r, u^3 Y + u^2 s X + t)` maps `W2` onto `W`.
  This map sends `(0, 0)` to `(r, t)` and `(1, 0)` to `(u^2 + r, u^2 s + t)`.

`main` has six parts. Parts (1) to (4) assume `2 ≠ 0` and are the case `N = 2`:
(1) for `l ≠ 0, 1` the Legendre triple is a triple of the required kind;
(2) every triple is isomorphic to the Legendre triple of exactly one `l ≠ 0, 1`;
(3) isomorphic Legendre triples have the same parameter; (4) the `j`-invariant of the Legendre
curve, that is the forgetful map to the `j`-line, is `256 (l^2 - l + 1)^3 / (l^2 (l - 1)^2)`.

Parts (5) and (6) hold in every characteristic and for every level `N`; they concern the curve
`V` of the question, whose points are pairs `(j, ±(P, Q))`:
(5) if `j ≠ 0, 1728`, every change of variables `C` with `C • W = W` acts on the plane either as
the identity or as `(x, y) ↦ (x, -y - a₁ x - a₃)`, the negation of the group law;
(6) the negation is such a change of variables for every `W`.
So two triples `(W, P, Q)` and `(W, P2, Q2)` on the same curve with `j ≠ 0, 1728` are isomorphic
exactly when `(P2, Q2) = ±(P, Q)`: over `j ≠ 0, 1728` the pair `(j, ±(P, Q))` is a complete
isomorphism invariant of the triple. Explicit plane models of `Y(N)` for `N > 2` and the
birationality with `V` as algebraic curves are not treated.
-/

namespace OMA.S_mo_306099

/-- The Legendre curve `y^2 = x (x - 1) (x - l)`, i.e. `y^2 = x^3 - (1 + l) x^2 + l x`. -/
def legendre {k : Type} [Field k] (l : k) : WeierstrassCurve k :=
  ⟨0, -(1 + l), 0, l, 0⟩

/-- The triple `(W, P, Q)` is isomorphic to the Legendre triple `(legendre l, (0, 0), (1, 0))`:
there is a change of variables `C` with `C • W = legendre l` whose point map
`(X, Y) ↦ (u^2 X + r, u^3 Y + u^2 s X + t)` sends `(0, 0)` to `P` and `(1, 0)` to `Q`. -/
def IsoToLegendre {k : Type} [Field k] (W : WeierstrassCurve k) (P Q : W.toAffine.Point)
    (l : k) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange k, C • W = legendre l ∧
    ∃ (hP : W.toAffine.Nonsingular C.r C.t)
      (hQ : W.toAffine.Nonsingular ((C.u : k) ^ 2 + C.r) ((C.u : k) ^ 2 * C.s + C.t)),
      P = WeierstrassCurve.Affine.Point.some C.r C.t hP ∧
        Q = WeierstrassCurve.Affine.Point.some ((C.u : k) ^ 2 + C.r)
          ((C.u : k) ^ 2 * C.s + C.t) hQ

theorem main : ∀ (k : Type) [Field k] [DecidableEq k] [IsAlgClosed k],
    ((2 : k) ≠ 0 →
      (∀ l : k, l ≠ 0 → l ≠ 1 →
        (legendre l).Δ ≠ 0 ∧
        ∃ (h0 : (legendre l).toAffine.Nonsingular 0 0)
          (h1 : (legendre l).toAffine.Nonsingular 1 0),
          (2 : ℕ) • WeierstrassCurve.Affine.Point.some 0 0 h0 = 0 ∧
          (2 : ℕ) • WeierstrassCurve.Affine.Point.some 1 0 h1 = 0) ∧
      (∀ (W : WeierstrassCurve k) (P Q : W.toAffine.Point), W.Δ ≠ 0 →
        P ≠ 0 → Q ≠ 0 → P ≠ Q → (2 : ℕ) • P = 0 → (2 : ℕ) • Q = 0 →
        ∃! l : k, l ≠ 0 ∧ l ≠ 1 ∧ IsoToLegendre W P Q l) ∧
      (∀ l m : k,
        (∃ C : WeierstrassCurve.VariableChange k, C • legendre m = legendre l ∧ C.r = 0 ∧
          C.t = 0 ∧ (C.u : k) ^ 2 + C.r = 1 ∧ (C.u : k) ^ 2 * C.s + C.t = 0) → l = m) ∧
      (∀ (l : k) [(legendre l).IsElliptic],
        (legendre l).j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2))) ∧
    (∀ (W : WeierstrassCurve k) [W.IsElliptic], W.j ≠ 0 → W.j ≠ 1728 →
      ∀ C : WeierstrassCurve.VariableChange k, C • W = W →
        (∀ x y : k, (C.u : k) ^ 2 * x + C.r = x ∧
          (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t = y) ∨
        (∀ x y : k, (C.u : k) ^ 2 * x + C.r = x ∧
          (C.u : k) ^ 3 * y + (C.u : k) ^ 2 * C.s * x + C.t = W.toAffine.negY x y)) ∧
    (∀ W : WeierstrassCurve k,
      (WeierstrassCurve.VariableChange.mk (-1) 0 (-W.a₁) (-W.a₃)) • W = W) := by
  sorry

end OMA.S_mo_306099
