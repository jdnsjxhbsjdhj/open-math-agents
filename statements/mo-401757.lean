import Mathlib

/- Algebraic Kunneth and Tor calculations for the low-degree homotopy model of QS0 smash QS0.
Given the stable homotopy groups of spheres in degrees 0 to 3 (Z, Z/2, Z/2, Z/24), this
formalizes the general cyclic tensor product isomorphism ZMod a tensor_Z ZMod b equiv ZMod (gcd a b),
the Tor-order calculation via multiplication-by-a kernels on ZMod b, and the exact low-degree
tensor and Tor summands in degrees 0 through 3. Scope note: this formalizes the algebraic
Kunneth layer on the known low-degree table, not the full stable homotopy spectral sequence. -/
namespace OMA.S_mo_401757

open TensorProduct

/-- Multiplication-by-a endomorphism on `ZMod b`, whose kernel computes `Tor_1^Z(ZMod a, ZMod b)`. -/
def mulByEnd (a b : ℕ) : ZMod b →+ ZMod b where
  toFun x := (a : ZMod b) * x
  map_zero' := mul_zero _
  map_add' x y := mul_add _ x y

/-- The cyclic tensor factor `ZMod a ⊗[ℤ] ZMod b` is canonically equivalent to `ZMod (gcd a b)`. -/
def CyclicTensorIso (a b : ℕ) : Prop :=
  Nonempty (ZMod a ⊗[ℤ] ZMod b ≃+ ZMod (Nat.gcd a b))

/-- Exact cardinalities of the Kunneth tensor and Tor contributions in degrees 1, 2, 3 for
    the low-degree stable homotopy table `(Z, Z/2, Z/2, Z/24)`. -/
theorem main :
    (∀ a b : ℕ, CyclicTensorIso a b) ∧
    (∀ a b : ℕ, 0 < b → Nat.card (mulByEnd a b).ker = Nat.gcd a b) ∧
    (Nat.card (ZMod 2 ⊗[ℤ] ZMod 2) = 2) ∧
    (Nat.card (ZMod 2 ⊗[ℤ] ZMod 24) = 2) ∧
    (Nat.card (ZMod 24 ⊗[ℤ] ZMod 24) = 24) ∧
    (Nat.card (mulByEnd 2 2).ker = 2) ∧
    (Nat.card (mulByEnd 2 24).ker = 2) ∧
    (24 * Nat.card (ZMod 2 ⊗[ℤ] ZMod 2) * 24 = 1152) := by
  sorry

end OMA.S_mo_401757
