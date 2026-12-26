import Mathlib

/- Homotopy transfer theorem up to arity 3 for differential graded Lie
algebras (mo-446061).
The post considers the dgLA D_poly of Hochschild cochains, its cohomology
T_poly (polyvector fields with the Schouten bracket), the HKR quasi-
isomorphism, and the homotopy transfer theorem via a deformation retract
(i, p, h), producing an L_infinity structure lambda on T_poly and an
L_infinity quasi-isomorphism U : (T_poly, lambda) -> (D_poly, d, [-,-]).
For any deformation retract (i, p, h) of a dgLA (D, d, [-,-]) onto a
module T (with d o i = 0, p o d = 0, p o i = id, i o p - id = d o h + h o d,
and side condition p o h = 0), defining the transferred binary and ternary
operations and L_infinity morphism components:
  lam2(x, y) := p [i x, i y]
  U2(x, y)   := h [i x, i y]
  lam3(x, y, z) := p ([h [i x, i y], i z] + [h [i y, i z], i x] + [h [i z, i x], i y])
  A(x, y, z)    := ([U2(x, y), i z] + U2(lam2(x, y), z)) + cyclic
  U3(x, y, z)   := h (A(x, y, z))
we prove:
1. (Skew-symmetry and Jacobi identity of lam2) lam2 is skew-symmetric and
   satisfies the exact Jacobi identity on T.
2. (Arity-2 L_infinity morphism relation) d (U2 x y) = i (lam2 x y) - [i x, i y].
3. (Closedness of the arity-3 defect) d (A x y z) = 0.
4. (Exact arity-3 L_infinity morphism relation) p (A x y z) = lam3 x y z and
   d (U3 x y z) + A x y z = i (lam3 x y z).
Does not include the full graded Koszul sign tower for arbitrary arities n >= 4
or compute the specific De Wilde-Lecomte retract on D_poly. -/
namespace OMA.S_mo_446061

theorem main :
    ∀ {R D T : Type*} [CommRing R]
      [AddCommGroup D] [Module R D]
      [AddCommGroup T] [Module R T]
      (d : D →ₗ[R] D)
      (br : D →ₗ[R] D →ₗ[R] D)
      (i : T →ₗ[R] D)
      (p : D →ₗ[R] T)
      (h : D →ₗ[R] D),
      (∀ a b : D, br a b = -br b a) →
      (∀ a b c : D, br (br a b) c + br (br b c) a + br (br c a) b = 0) →
      (∀ a b : D, d (br a b) = br (d a) b + br a (d b)) →
      (∀ x : T, d (i x) = 0) →
      (∀ a : D, p (d a) = 0) →
      (∀ x : T, p (i x) = x) →
      (∀ a : D, i (p a) - a = d (h a) + h (d a)) →
      (∀ a : D, p (h a) = 0) →
      let lam2 (x y : T) := p (br (i x) (i y))
      let U2 (x y : T) := h (br (i x) (i y))
      let lam3 (x y z : T) :=
        p (br (U2 x y) (i z) + br (U2 y z) (i x) + br (U2 z x) (i y))
      let A (x y z : T) :=
        (br (U2 x y) (i z) + U2 (lam2 x y) z) +
        (br (U2 y z) (i x) + U2 (lam2 y z) x) +
        (br (U2 z x) (i y) + U2 (lam2 z x) y)
      let U3 (x y z : T) := h (A x y z)
      (∀ x y : T, lam2 x y = -lam2 y x) ∧
      (∀ x y z : T, lam2 (lam2 x y) z + lam2 (lam2 y z) x + lam2 (lam2 z x) y = 0) ∧
      (∀ x y : T, d (U2 x y) = i (lam2 x y) - br (i x) (i y)) ∧
      (∀ x y z : T, d (A x y z) = 0) ∧
      (∀ x y z : T, p (A x y z) = lam3 x y z) ∧
      (∀ x y z : T, d (U3 x y z) + A x y z = i (lam3 x y z)) := by
  sorry

end OMA.S_mo_446061
