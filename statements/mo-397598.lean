import Mathlib

namespace OMA.S_mo_397598

/- For finite additive Galois groups and integer cocycles with trivial action, row sums divided by group order split the cocycle over the rationals. The integer identities show additivity modulo the order and invariance under coboundaries. Evaluation at Frobenius applies after unramified valuation reduction. The ramified comparison is outside scope. -/
def row {G : Type} [Fintype G] (c : G → G → ℤ) (x : G) : ℤ := ∑ z, c x z

theorem main : ∀ (G : Type) [AddGroup G] [Fintype G] (c : G → G → ℤ),
    (∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)) →
    (∀ x y, row c x + row c y - row c (x+y) = (Fintype.card G : ℤ)*c x y) ∧
    ∀ (b : G → ℤ) (x : G),
      row (fun u v => c u v + (b u + b v - b (u+v))) x =
        row c x + (Fintype.card G : ℤ)*b x := by sorry

end OMA.S_mo_397598
