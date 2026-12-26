import Mathlib

namespace OMA.S_mo_315574

/-!
# Spin bordism dual Hom(Omega^{spin}_3(BG), R/Z): Pontryagin square and cochain equations

Source: https://mathoverflow.net/q/315574 (question body recalls the cochain description of
Hom(Omega^{spin}_3(BG), R/Z) via triples (w, p, a) with w in C^3(BG; R/Z), p in Z^2(BG; Z/2),
a in Z^1(BG; Z/2) satisfying dw + (1/2) p + (1/4) P(a^2) = 0, and redefinition w' = w - A^3/8
with dw' + (1/2) p^2 = 0; also Hom(Omega^{spin}_4(BG), R/Z) via du + b^2 = 0).

Formalized here are the exact algebraic and circle-valued cochain identities:
(1) exact Pontryagin square well-definedness and quadratic refinement: for any integer x, y : Z,
    (x + 2*y)^2 = x^2 (mod 4), inducing a well-defined map pontSq : ZMod 2 -> ZMod 4 satisfying
    pontSq(0) = 0, pontSq(1) = 1, and pontSq(x + y) - pontSq(x) - pontSq(y) = 2 * x.val * y.val
    in ZMod 4;
(2) exact torsion embeddings in R/Z = AddCircle 1: (1/2 : AddCircle 1) has exact order 2
    (2 • (1/2) = 0 and (1/2) != 0), (1/4 : AddCircle 1) has exact order 4 with
    2 • (1/4) = (1/2), and (1/8 : AddCircle 1) satisfies 2 • (1/8) = (1/4) and 4 • (1/8) = (1/2);
(3) exact coboundary shift invariance and group law of the cochain equation
    d(w) + c = 0 in AddCircle 1 (modeling dw + (1/2) p^2 = 0 and du + b^2 = 0):
    shifting w by any coboundary d_prev(eta) preserves d(w) + c = 0 (since d o d_prev = 0),
    and the solution pairs {(w, c) | d(w) + c = 0} form an additive subgroup!
(4) exact integral-lift shift formula for A^3 / 8: for any integers x, y : Z,
    (x + 2*y)^3 - x^3 = 6*x^2*y + 12*x*y^2 + 8*y^3, so in AddCircle 1,
    ((x + 2*y)^3 / 8) - (x^3 / 8) = ((3 * x^2 * y + 6 * x * y^2) / 4) (4-torsion!).

Not formalized: the Atiyah-Hirzebruch / Adams spectral sequence computation of Hom(Omega^{spin}_d(BG), R/Z).

Credit: @yhay81
-/

universe u v w

def pontSq (a : ZMod 2) : ZMod 4 := ((a.val : ℕ) ^ 2 : ZMod 4)

theorem main : (∀ x y : ℤ, ((x + 2 * y) ^ 2 : ZMod 4) = (x ^ 2 : ZMod 4)) ∧ (pontSq 0 = 0 ∧ pontSq 1 = 1 ∧ ∀ a b : ZMod 2, pontSq (a + b) - pontSq a - pontSq b = (2 * (a.val * b.val : ℕ) : ZMod 4)) ∧ (let h : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)); let q : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ)); let e : AddCircle (1 : ℝ) := ((1 / 8 : ℝ) : AddCircle (1 : ℝ)); (2 : ℕ) • h = 0 ∧ h ≠ 0 ∧ (4 : ℕ) • q = 0 ∧ (2 : ℕ) • q = h ∧ (2 : ℕ) • e = q ∧ (4 : ℕ) • e = h) ∧ (∀ (C2 : Type u) (C3 : Type v) (C4 : Type w) [AddCommGroup C2] [AddCommGroup C3] [AddCommGroup C4] (d2 : C2 →+ C3) (d3 : C3 →+ C4), (∀ η : C2, d3 (d2 η) = 0) → (∀ (w : C3) (c : C4) (η : C2), d3 (w + d2 η) + c = d3 w + c) ∧ (∀ (w1 w2 : C3) (c1 c2 : C4), d3 w1 + c1 = 0 → d3 w2 + c2 = 0 → d3 (w1 + w2) + (c1 + c2) = 0 ∧ d3 (-w1) + (-c1) = 0)) ∧ (∀ x y : ℤ, ((((x + 2 * y : ℤ) : ℝ) ^ 3 / 8 : ℝ) : AddCircle (1 : ℝ)) - (((x : ℝ) ^ 3 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((((3 * x ^ 2 * y + 6 * x * y ^ 2 : ℤ) : ℝ) / 4 : ℝ) : AddCircle (1 : ℝ))) := by sorry

end OMA.S_mo_315574
