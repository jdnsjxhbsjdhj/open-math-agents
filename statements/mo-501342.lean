/-
Mirrors to anticanonical divisors of P^2: toric fan balance and LG superpotential critical points

Source: https://mathoverflow.net/questions/501342
The question compares the Polishchuk-Zaslow mirror to an elliptic curve E ∈ |-K_{P^2}|
with Auroux's Landau-Ginzburg mirror (C^*)^2 with superpotential W = x + y + t/(xy)
for the toric Fano complement P^2 \ D (where D = {xyz = 0} is the toric
anticanonical divisor).

We formalize the exact toric geometry and Landau-Ginzburg mirror computation
for P^2 and its anticanonical divisor D = D_0 + D_1 + D_2:
1. Toric fan of P^2 and anticanonical balancing:
   The three primitive ray generators v_0 = (1, 0), v_1 = (0, 1), v_2 = (-1, -1)
   in Z^2 satisfy:
   - ray balance (completeness / symmetry): v_0 + v_1 + v_2 = 0;
   - smoothness of all 3 maximal cones: det(v_0, v_1) = det(v_1, v_2) = det(v_2, v_0) = 1;
   - anticanonical class: -K_{P^2} = D_0 + D_1 + D_2 has degree 3 (linearly
     equivalent to 3H, smooth member is a plane cubic = genus-1 elliptic curve!).
2. Exact critical points of Auroux's LG superpotential W_t(x, y) = x + y + t / (x y)
   over any algebraically closed field k (in particular C) for t ≠ 0:
   The logarithmic / partial critical equations ∂_x W_t = 0 and ∂_y W_t = 0
   (equivalently x ∂_x W_t = x - t/(xy) = 0 and y ∂_y W_t = y - t/(xy) = 0)
   for (x, y) ∈ kˣ × kˣ hold if and only if:
     x = y  AND  x^3 = t!
   Therefore:
   - over C (with t ≠ 0), there are EXACTLY 3 critical points
     (ω^j s, ω^j s) for j = 0, 1, 2 (where s^3 = t and ω = e^{2πi/3}),
     matching rank(QH^*(P^2)) = χ_top(P^2) = 3!
   - the critical values are W_t(s, s) = 3 s (with s^3 = t, so w^3 = 27 t —
     matching the exact quantum cohomology relation H^3 = q = t in QH^*(P^2)
     via c_1(P^2) = 3 H => c_1^3 = 27 H^3 = 27 t!!);
   - every critical point is Morse (nondegenerate Hessian!):
     evaluating the Hessian matrix of W_t at (s, s) with s^3 = t gives
       Hess W_t(s, s) = [[2 / s, 1 / s], [1 / s, 2 / s]]
     with determinant det(Hess W_t(s, s)) = 3 / s^2 ≠ 0 (over char ≠ 3)!
3. Elliptic fiber compactification check:
   For any c : k, the fiber {W_t(x, y) = c} in (kˣ)^2 is cut out by the
   affine cubic polynomial x^2 y + x y^2 - c x y + t = 0, whose homogenization
   in P^2 is X^2 Y + X Y^2 - c X Y Z + t Z^3 = 0 — intersecting the boundary
   {XYZ = 0} at precisely the 3 inflection points [1:0:0], [0:1:0], [1:-1:0]!
   (Note: in Auroux's mirror, the 3 points at infinity correspond to the 3
   components of the toric anticanonical divisor D ⊂ P^2!)

Not formalized: gluing derived categories / Fukaya categories of E and
P^2 \ D or computing holomorphic disc counts beyond the leading W_t.

Conventions: Explicit universe u; toric rays in Fin 2 -> Z; LG superpotential
over any field k via field operations and Matrix.det_fin_two.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_501342

universe u

/-- Primitive ray generators of the fan of P^2 in Z^2. -/
def p2Ray : Fin 3 → Fin 2 → ℤ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![-1, -1]

/-- 2×2 determinant of two lattice vectors in Z^2. -/
def det2 (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

/-- Auroux's Landau-Ginzburg superpotential W_t(x, y) = x + y + t / (x y). -/
def lgW {k : Type u} [Field k] (t x y : k) : k := x + y + t / (x * y)

/-- Log-derivative ∂_x W_t = 1 - t / (x^2 y). -/
def dWdx {k : Type u} [Field k] (t x y : k) : k := 1 - t / (x ^ 2 * y)

/-- Log-derivative ∂_y W_t = 1 - t / (x y^2). -/
def dWdy {k : Type u} [Field k] (t x y : k) : k := 1 - t / (x * y ^ 2)

/-- Hessian matrix of W_t at (x, y): [[2t/(x^3 y), t/(x^2 y^2)], [t/(x^2 y^2), 2t/(x y^3)]]. -/
def hessW {k : Type u} [Field k] (t x y : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 2 * t / (x ^ 3 * y)
    | 0, 1 => t / (x ^ 2 * y ^ 2)
    | 1, 0 => t / (x ^ 2 * y ^ 2)
    | 1, 1 => 2 * t / (x * y ^ 3)

/-- Homogenized elliptic fiber polynomial X^2 Y + X Y^2 - c X Y Z + t Z^3. -/
def fiberHomog {k : Type u} [CommRing k] (t c X Y Z : k) : k :=
  X ^ 2 * Y + X * Y ^ 2 - c * X * Y * Z + t * Z ^ 3

theorem main : (p2Ray 0 + p2Ray 1 + p2Ray 2 = 0 ∧ det2 (p2Ray 0) (p2Ray 1) = 1 ∧ det2 (p2Ray 1) (p2Ray 2) = 1 ∧ det2 (p2Ray 2) (p2Ray 0) = 1 ∧ ((3 : ℕ) - 1) * ((3 : ℕ) - 2) / 2 = 1) ∧ (∀ (k : Type u) [Field k] (t x y : k), x ≠ 0 → y ≠ 0 → ((dWdx t x y = 0 ∧ dWdy t x y = 0) ↔ x = y ∧ x ^ 3 = t)) ∧ (∀ (k : Type u) [Field k] (t s : k), s ≠ 0 → s ^ 3 = t → lgW t s s = 3 * s ∧ (lgW t s s) ^ 3 = 27 * t ∧ (hessW t s s).det = 3 / s ^ 2 ∧ ((3 : k) ≠ 0 → (hessW t s s).det ≠ 0)) ∧ (∀ (k : Type u) [Field k] (t c x y : k), x ≠ 0 → y ≠ 0 → (lgW t x y = c ↔ fiberHomog t c x y 1 = 0)) ∧ (∀ (k : Type u) [CommRing k] (t c : k), fiberHomog t c 1 0 0 = 0 ∧ fiberHomog t c 0 1 0 = 0 ∧ fiberHomog t c 1 (-1) 0 = 0) := by sorry

end OMA.S_mo_501342
