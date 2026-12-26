import Mathlib

/- Low weight part of the derived formal group law question. For a commutative unital law truncated after degree four, over every commutative ring and with arbitrary nilpotent test variables, the whole associator is a single universal relation times one polynomial. The relation is unimodular, so its solutions form an affine space. The associator of any commutative law satisfies two universal syzygies. Scope: classical weight at most three computation, no higher homotopy groups of the representing simplicial ring are computed. -/
namespace OMA.S_mo_391231

def law {R : Type} [CommRing R] (a b c d x y : R) : R :=
  x + y + a * x * y + b * (x ^ 2 * y + x * y ^ 2) + c * (x ^ 3 * y + x * y ^ 3) + d * x ^ 2 * y ^ 2

def assoc {R : Type} (F : R → R → R) [Sub R] (x y z : R) : R :=
  F (F x y) z - F x (F y z)

theorem main : ∀ (R : Type) [CommRing R],
    (∀ a b c d x y z e : R, e ^ 5 = 0 →
      assoc (law a b c d) (e * x) (e * y) (e * z) =
        (2 * a * b + 3 * c - 2 * d) * e ^ 4 * (x * y * z * (x - z))) ∧
    (∀ a b c d : R, 2 * a * b + 3 * c - 2 * d = 0 ↔
      ∃! t : R, c = 2 * t ∧ d = a * b + 3 * t) ∧
    (∀ F : R → R → R, (∀ x y, F x y = F y x) → ∀ x y z,
      assoc F z y x = - assoc F x y z ∧
      assoc F x y z + assoc F y z x + assoc F z x y = 0) := by
  sorry

end OMA.S_mo_391231
