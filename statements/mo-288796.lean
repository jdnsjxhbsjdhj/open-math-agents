import Mathlib

/-!
MathOverflow 288796: Picard rank of Jacobian.

By the Rosati involution theorem, the Neron-Severi group NS(J) of a principally
polarized Jacobian J is isomorphic to the additive subgroup End^s(J) of
endomorphisms fixed by the Rosati involution dagger. This file formalizes the
exact rank mechanism governing the three cases in the question:
  1. Generic Jacobian (End(J) = Z, trivial involution): End^s(J) is additively
     equivalent to Z (Picard rank 1).
  2. Real multiplication model (End(J) = Z x Z with trivial involution):
     End^s(J) is additively equivalent to Z x Z (Picard rank 2 > 1).
  3. Imaginary quadratic / CM model (End(J) = Z[i] modeled as Z x Z with
     conjugation (a, b) -> (a, -b)): End^s(J) is additively equivalent to Z
     (Picard rank 1, even though End(J) has rank 2).
  4. Split Jacobian model (End(E x E) = M_2(Z) with transpose involution):
     End^s(E x E) = Sym_2(Z) is additively equivalent to Z x Z x Z
     (Picard rank 3 > 1).

Scope note: formalizes the exact Rosati-symmetric subgroup equivalences and
ranks for the four prototypical endomorphism rings rather than proving the
global geometry of NS(J) for generic curves over C or F_p-bar.
-/

namespace OMA.S_mo_288796

/-- Additive subgroup of elements fixed by a Rosati-type additive involution. -/
def symSubgroup (R : Type*) [AddCommGroup R] (dag : R →+ R) : AddSubgroup R where
  carrier := { x | dag x = x }
  zero_mem' := map_zero dag
  add_mem' ha hb := by
    change dag (_ + _) = _
    rw [map_add, ha, hb]
  neg_mem' ha := by
    change dag (-_) = -_
    rw [map_neg, ha]

/-- Conjugation involution (a, b) -> (a, -b) modeling CM on Z x Z. -/
def conjInv : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun p := (p.1, -p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> simp [add_comm]

/-- Matrix transpose involution on M_2(Z). -/
def matTrans : Matrix (Fin 2) (Fin 2) ℤ →+ Matrix (Fin 2) (Fin 2) ℤ where
  toFun M := M.transpose
  map_zero' := Matrix.transpose_zero
  map_add' M N := Matrix.transpose_add M N

/-- Exact additive equivalences for Rosati-symmetric endomorphism subgroups in all four regimes. -/
theorem main :
    Nonempty (symSubgroup ℤ (AddMonoidHom.id ℤ) ≃+ ℤ) ∧
    Nonempty (symSubgroup (ℤ × ℤ) (AddMonoidHom.id (ℤ × ℤ)) ≃+ (ℤ × ℤ)) ∧
    Nonempty (symSubgroup (ℤ × ℤ) conjInv ≃+ ℤ) ∧
    Nonempty (symSubgroup (Matrix (Fin 2) (Fin 2) ℤ) matTrans ≃+ (ℤ × ℤ × ℤ)) := by
  sorry

end OMA.S_mo_288796
