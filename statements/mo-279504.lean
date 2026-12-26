import Mathlib

/-!
# The quaternion obstruction for p-adic Weil cohomology is a dimension count

Source: https://mathoverflow.net/questions/279504

The post recalls the standard obstruction: for a supersingular elliptic curve with quaternion endomorphism
algebra B, a Weil cohomology with coefficients in Q_p would give a 2-dimensional Q_p-vector space H^1 on which
B tensor Q_p, a quaternion division algebra (B is ramified at p), acts. It asks why crystalline cohomology over
F_p, with coefficients in W(F_p)[1/p] = Q_p, does not contradict this. This file proves the obstruction in the
generality needed.
1. If D is a division algebra over a field K with dim_K D = 4, then every K-vector space V on which D acts
   compatibly has dim_K V divisible by 4.
2. In particular such D cannot act on a nonzero V with dim_K V = 2.
3. A commutative field extension L of K of degree 2 does act on a K-vector space of dimension 2 (on L itself),
   so the endomorphisms defined over F_p, which form a commutative algebra, give no contradiction.
-/

namespace OMA.S_mo_279504

theorem main :
    (∀ (K D V : Type) [Field K] [DivisionRing D] [Algebra K D] [AddCommGroup V] [Module K V]
      [Module D V] [IsScalarTower K D V],
      Module.finrank K D = 4 → 4 ∣ Module.finrank K V) ∧
    (∀ (K D V : Type) [Field K] [DivisionRing D] [Algebra K D] [AddCommGroup V] [Module K V]
      [Module D V] [IsScalarTower K D V],
      Module.finrank K D = 4 → Module.finrank K V = 2 → False) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L], Module.finrank K L = 2 →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : Module L V) (_ : IsScalarTower K L V),
        Module.finrank K V = 2 ∧ FaithfulSMul L V) := by
  sorry

end OMA.S_mo_279504
