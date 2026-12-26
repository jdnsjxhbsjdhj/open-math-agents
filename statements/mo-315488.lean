import Mathlib

namespace OMA.S_mo_315488

/-!
# Kirby-Taylor Pin^- and Pin^+ and Spin Stiefel-Whitney obstruction formulas

Source: https://mathoverflow.net/q/315488 (question body recalls Kirby-Taylor: a Spin structure on
M^3 induces a Pin^- structure on the Poincare dual N^2 = PD(a) via TM^3|_N = TN^2 oplus det TN^2
and the bijection between Pin^- structures on V and Spin structures on V oplus det V; asks for
systematic analogues for Spin, Spin^c, Spin^h, Pin^+, Pin^-).

Formalized here over any commutative Z/2-algebra A (modeled as [CommRing A] with CharP A 2,
representing the mod-2 cohomology ring H^*(M; Z/2)) using truncated total Stiefel-Whitney
triples (w_1, w_2) (representing 1 + w_1 + w_2 mod deg >= 3):
(1) exact Whitney-sum multiplication law (w_1, w_2) * (v_1, v_2) = (w_1 + v_1, w_2 + w_1*v_1 + v_2):
    associative, commutative, with unit (0, 0) and inverse (w_1, w_2 + w_1^2) in characteristic 2;
(2) exact Kirby-Taylor Pin^- obstruction: for V oplus det V = (w_1, w_2) * (w_1, 0),
    w_1(V oplus det V) = 0 and w_2(V oplus det V) = w_2 + w_1^2, so V oplus det V is Spin
    iff w_2 + w_1^2 = 0 (Pin^- condition!);
(3) exact Pin^+ obstruction: for V oplus 3 * det V = (w_1, w_2) * (w_1, 0)^3,
    w_1(V oplus 3 det V) = 0 and w_2(V oplus 3 det V) = w_2, so V oplus 3 det V is Spin
    iff w_2 = 0 (Pin^+ condition!);
(4) exact codimension-1 Poincare dual induction: if M is Spin (w_1(M) = 0, w_2(M) = 0) and
    TM|_N = TN oplus L where L is a line bundle (w_2(L) = 0), then w_1(L) = w_1(TN) (i.e.
    L = det TN in mod-2 cohomology!) and w_2(TN) + w_1(TN)^2 = 0 (so N is automatically Pin^-!),
    and if N is orientable (w_1(TN) = 0) then N is automatically Spin (w_2(TN) = 0);
(5) exact Spin^c / Spin^h stabilization: twisting a Spin bundle by an orientable rank-2 or
    rank-3 bundle (e.g. U(1) or SU(2)/SO(3) with w_1 = 0, w_2 = c) shifts w_2 by c while
    keeping w_1 = 0, and twisting by a trivial-w_2 orientable bundle preserves Spin!

Not formalized: classification of torsors of Pin^+, Pin^-, and Spin^h structures or bundle-theoretic
bijection of lifts to Pin^-(n) and Spin(n+1).

Credit: @yhay81
-/

universe u

def swMul {A : Type u} [CommRing A] (x y : A × A) : A × A :=
  (x.1 + y.1, x.2 + x.1 * y.1 + y.2)

def swDet {A : Type u} [CommRing A] (x : A × A) : A × A :=
  (x.1, 0)

theorem main : ∀ (A : Type u) [CommRing A], (∀ a : A, a + a = 0) → (∀ x y z : A × A, swMul (swMul x y) z = swMul x (swMul y z) ∧ swMul x y = swMul y x ∧ swMul (0, 0) x = x ∧ swMul x (x.1, x.2 + x.1 ^ 2) = (0, 0)) ∧ (∀ x : A × A, swMul x (swDet x) = (0, x.2 + x.1 ^ 2) ∧ (swMul x (swDet x) = (0, 0) ↔ x.2 + x.1 ^ 2 = 0)) ∧ (∀ x : A × A, swMul x (swMul (swDet x) (swMul (swDet x) (swDet x))) = (0, x.2) ∧ (swMul x (swMul (swDet x) (swMul (swDet x) (swDet x))) = (0, 0) ↔ x.2 = 0)) ∧ (∀ (x : A × A) (wL : A), swMul x (wL, 0) = (0, 0) → wL = x.1 ∧ x.2 + x.1 ^ 2 = 0 ∧ (x.1 = 0 → x.2 = 0)) ∧ (∀ (x : A × A) (c : A), x.1 = 0 → swMul x (0, c) = (0, x.2 + c) ∧ (x.2 = 0 → c = 0 → swMul x (0, c) = (0, 0))) := by sorry

end OMA.S_mo_315488
