import Mathlib

/-!
MathOverflow 89799: Deligne-Lusztig variety corresponding to group of type G_2.

Formalizes the exact Coxeter and root-system data governing the Coxeter
Deligne-Lusztig variety X(s_1 s_2) for the finite Chevalley group G_2(q):
1. Simple reflection matrices s_1, s_2 in GL_2(Z) for the G_2 root lattice
   (with Cartan matrix [[2, -1], [-3, 2]]): s_1^2 = 1, s_2^2 = 1, and the
   Coxeter element c = s_1 * s_2 has exact order 6 (c^6 = 1, c^2 != 1, c^3 != 1),
   giving the dihedral Weyl group W(G_2) of order 12.
2. Exact characteristic polynomial of the Coxeter element c:
     det(q * I - c) = q^2 - q + 1 = Phi_6(q),
   which is the order polynomial |T_c(q)| of the Coxeter maximal torus.
3. Exact G_2 root system in Z^2 (6 short roots and 6 long roots, 12 total),
   closed under both simple reflections s_1 and s_2, with exact length-ratio
   squared norm 3 between long and short roots.
4. Finite Chevalley group order factorization:
     |G_2(q)| = q^6 * (q^2 - 1) * (q^6 - 1)
              = q^6 * (q - 1)^2 * (q + 1)^2 * (q^2 - q + 1) * (q^2 + q + 1),
   so the Coxeter torus order q^2 - q + 1 divides |G_2(q)| identically in Z[q].

Scope note: formalizes the exact Coxeter/Weyl/root-system invariants and torus-order
factorization for G_2(q), not the explicit defining equations of the variety X(c).
-/

namespace OMA.S_mo_89799

open scoped Matrix

/-- First simple reflection matrix for G_2 in the simple-root basis (alpha_1 short, alpha_2 long). -/
def s1 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 3; 0, 1]

/-- Second simple reflection matrix for G_2 in the simple-root basis. -/
def s2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, -1]

/-- Coxeter element c = s_1 * s_2 of W(G_2). -/
def coxeterG2 : Matrix (Fin 2) (Fin 2) ℤ := s1 * s2

/-- G_2-invariant quadratic form Q(x, y) = 2x^2 - 6xy + 6y^2 (short roots have Q=2, long roots Q=6). -/
def normG2 (v : Fin 2 → ℤ) : ℤ :=
  2 * v 0 ^ 2 - 6 * v 0 * v 1 + 6 * v 1 ^ 2

/-- The 12 roots of G_2 in the simple-root basis (alpha_1 = (1,0), alpha_2 = (0,1)). -/
def rootsG2 : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1], ![3, 2],
   ![-1, 0], ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2]}

/-- Exact G_2 Weyl, Coxeter, root-system, and Chevalley group order invariants. -/
theorem main :
    -- (1) Simple reflections are involutions and preserve the G_2 quadratic form
    s1 * s1 = 1 ∧
    s2 * s2 = 1 ∧
    (∀ v : Fin 2 → ℤ, normG2 (Matrix.mulVec s1 v) = normG2 v) ∧
    (∀ v : Fin 2 → ℤ, normG2 (Matrix.mulVec s2 v) = normG2 v) ∧
    -- (2) Coxeter element c = s_1 * s_2 has exact order 6
    coxeterG2 ^ 6 = 1 ∧
    coxeterG2 ^ 2 ≠ 1 ∧
    coxeterG2 ^ 3 ≠ 1 ∧
    -- (3) Characteristic polynomial of c is the 6th cyclotomic polynomial q^2 - q + 1
    (∀ q : ℤ, Matrix.det (q • (1 : Matrix (Fin 2) (Fin 2) ℤ) - coxeterG2) = q ^ 2 - q + 1) ∧
    -- (4) Root system cardinality (12 total: 6 short with norm 2, 6 long with norm 6)
    rootsG2.card = 12 ∧
    (rootsG2.filter (fun v => normG2 v = 2)).card = 6 ∧
    (rootsG2.filter (fun v => normG2 v = 6)).card = 6 ∧
    -- (5) Root system is stable under s_1 and s_2
    (∀ v ∈ rootsG2, Matrix.mulVec s1 v ∈ rootsG2) ∧
    (∀ v ∈ rootsG2, Matrix.mulVec s2 v ∈ rootsG2) ∧
    -- (6) Finite Chevalley group order factorization and Coxeter torus divisibility
    (∀ q : ℤ,
      q ^ 6 * (q ^ 2 - 1) * (q ^ 6 - 1) =
        q ^ 6 * (q - 1) ^ 2 * (q + 1) ^ 2 * (q ^ 2 - q + 1) * (q ^ 2 + q + 1) ∧
      (q ^ 2 - q + 1) ∣ (q ^ 6 * (q ^ 2 - 1) * (q ^ 6 - 1))) := by
  sorry

end OMA.S_mo_89799
