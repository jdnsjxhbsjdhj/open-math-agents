import Mathlib

/-!
# Birational Calabi-Yau threefolds with different cohomology rings

Source: https://mathoverflow.net/questions/289445

The post asks for birational Calabi-Yau varieties having some non-isomorphic cohomological
invariant (Betti and Hodge numbers always agree).  This file gives an explicit pair of smooth
Calabi-Yau threefolds over the complex numbers, related by flops of 16 curves, whose cohomology rings
are not isomorphic, even with complex coefficients.

Take the quintic `Y : x0 Q + x1 R = 0` in `P^4`, where
`Q = x0^4 + x2^4 + x3^4 + x4^4` and `R = x1^4 + 2 x3^4 + 3 x4^4`.  It has two small resolutions:
* `X` in `P^4 x P^1` (coordinates `x`, `y`): `x0 y1 = x1 y0`, `y0 Q + y1 R = 0`, of bidegrees
  `(1,1)` and `(4,1)`;
* `X'` in the `P^1`-bundle over `P^4` with fibre coordinates `z0` of degree `(3,1)` and `z1` of
  degree `(0,1)`: `x0 z0 = z1 R`, `x1 z0 = - z1 Q`, both of degree `(4,1)`.
The degrees of the equations add up to those of the coordinates (`(5,2)` and `(8,2)`), so both are
Calabi-Yau by adjunction.

Proved:
(1) smoothness of `X` and `X'`: the Jacobian criterion in homogeneous coordinates;
(2) both project to `Y`, and over every point of `Y` other than the nodes `x0 = x1 = Q = R = 0` the
    fibre of each is one point, so `X` and `X'` are birational;
(3) the intersection form `D ↦ D^3` on the span of the two divisor classes, computed in the
    intersection ring of the ambient space, and the fact that the two cubic forms are not equivalent
    under any linear isomorphism, even up to a scalar.
An isomorphism of cohomology rings would induce such an equivalence on `H^2`.  Used without proof:
`H^2` is spanned by the two ambient classes (Lefschetz theorem, and invariance of the second Betti
number under flops), and the presentation of the two ambient intersection rings.
-/

namespace OMA.S_mo_289445

open MvPolynomial

/-- Polynomials in `x0, ..., x4` and two further coordinates. -/
abbrev Poly : Type := MvPolynomial (Fin 5 ⊕ Fin 2) ℂ

noncomputable def x (i : Fin 5) : Poly := X (Sum.inl i)
noncomputable def y (i : Fin 2) : Poly := X (Sum.inr i)

noncomputable def Q : Poly := x 0 ^ 4 + x 2 ^ 4 + x 3 ^ 4 + x 4 ^ 4
noncomputable def R : Poly := x 1 ^ 4 + 2 * x 3 ^ 4 + 3 * x 4 ^ 4

/-- The equations of `X`. -/
noncomputable def F₁ : Poly := x 0 * y 1 - x 1 * y 0
noncomputable def F₂ : Poly := y 0 * Q + y 1 * R
/-- The equations of `X'`. -/
noncomputable def G₁ : Poly := x 0 * y 0 - y 1 * R
noncomputable def G₂ : Poly := x 1 * y 0 + y 1 * Q

/-- `p = (x, y)` represents a point of the variety `F = G = 0`. -/
def OnVariety (F G : Poly) (p : Fin 5 ⊕ Fin 2 → ℂ) : Prop :=
  (fun i => p (Sum.inl i)) ≠ 0 ∧ (fun i => p (Sum.inr i)) ≠ 0 ∧ eval p F = 0 ∧ eval p G = 0

/-- The Jacobian criterion: the gradients of the equations are independent at all points. -/
def IsSmoothVariety (F G : Poly) : Prop :=
  ∀ p, OnVariety F G p → LinearIndependent ℂ
    ![fun i => eval p (pderiv i F), fun i => eval p (pderiv i G)]

/-- Over a point `a` of the quintic that is not a node there is exactly one point of `F = G = 0`:
the solutions in the last two coordinates form a line. -/
def IsBirationalToQuintic (F G : Poly) : Prop :=
  (∀ p, OnVariety F G p → eval p (x 0 * Q + x 1 * R) = 0) ∧
  ∀ a : Fin 5 → ℂ, a ≠ 0 → eval (Sum.elim a 0) (x 0 * Q + x 1 * R) = 0 →
    ¬ (a 0 = 0 ∧ a 1 = 0 ∧ eval (Sum.elim a 0) Q = 0 ∧ eval (Sum.elim a 0) R = 0) →
    ∃ b : Fin 2 → ℂ, b ≠ 0 ∧ ∀ c : Fin 2 → ℂ,
      (eval (Sum.elim a c) F = 0 ∧ eval (Sum.elim a c) G = 0) ↔ ∃ t : ℂ, c = t • b

/-- Integration over `P^4 x P^1`: `H = X 0` and `L = X 1` are the hyperplane classes. -/
def IsIntegral (I : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ) : Prop :=
  (∀ p, I (X 0 ^ 5 * p) = 0) ∧ (∀ p, I (X 1 ^ 2 * p) = 0) ∧ I (X 0 ^ 4 * X 1) = 1

/-- Integration over the `P^1`-bundle: `H = X 0`, and `X 1` is the class of `z1 = 0`, which is
disjoint from `z0 = 0`, of class `X 1 + 3 H`. -/
def IsIntegral' (I : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ) : Prop :=
  (∀ p, I (X 0 ^ 5 * p) = 0) ∧ (∀ p, I (X 1 * (X 1 + 3 * X 0) * p) = 0) ∧ I (X 0 ^ 4 * X 1) = 1

/-- The triple self-intersection of the divisor `v.1 X 0 + v.2 X 1` on the complete intersection of
two divisors of classes `A` and `B`. -/
noncomputable def cube (I : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ) (A B : MvPolynomial (Fin 2) ℂ)
    (v : ℂ × ℂ) : ℂ := I ((C v.1 * X 0 + C v.2 * X 1) ^ 3 * A * B)

theorem main :
    IsSmoothVariety F₁ F₂ ∧ IsSmoothVariety G₁ G₂ ∧
    IsBirationalToQuintic F₁ F₂ ∧ IsBirationalToQuintic G₁ G₂ ∧
    (∃ I, IsIntegral I) ∧ (∃ I, IsIntegral' I) ∧
    ∀ I I', IsIntegral I → IsIntegral' I' →
      (∀ v, cube I (X 0 + X 1) (4 * X 0 + X 1) v = 5 * v.1 ^ 3 + 12 * v.1 ^ 2 * v.2) ∧
      (∀ v, cube I' (4 * X 0 + X 1) (4 * X 0 + X 1) v =
        5 * v.1 ^ 3 + 3 * v.1 ^ 2 * v.2 - 9 * v.1 * v.2 ^ 2 + 9 * v.2 ^ 3) ∧
      ¬ ∃ (g : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (c : ℂ), c ≠ 0 ∧ ∀ v,
        cube I' (4 * X 0 + X 1) (4 * X 0 + X 1) (g v) =
          c * cube I (X 0 + X 1) (4 * X 0 + X 1) v := by
  sorry

end OMA.S_mo_289445
