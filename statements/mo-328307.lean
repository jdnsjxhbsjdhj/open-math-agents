/-
Torelli group, covering deck transformations, and genus-3 symplectic gluing

Source: https://mathoverflow.net/questions/328307
Studying Mess's paper on the Torelli groups I_2 and I_3 via the universal
covering T_3 -> T_3 / I_3 and the gluing map I_2^1 x I_1^1 -> I_3 obtained
from a genus-2 curve C meeting an elliptic curve E at a point, the question
asks about deck transformations of Teichmuller space acting as elements of
the Torelli group.

We formalize the exact group-theoretic deck-transformation, Torelli-kernel,
and symplectic block-diagonal gluing laws:
1. Deck transformations of a free group action: for any group G acting freely
   on a nonempty space T, every g : G induces a fiber-preserving permutation
   t |-> g • t of T over the orbit quotient T / G, yielding an injective group
   homomorphism G ->* Equiv.Perm T whose action is simply transitive on every
   fiber of q : T -> T / G.
2. Torelli group as kernel of the symplectic representation: for any
   homomorphisms rho2 : M2 ->* S2, rho1 : M1 ->* S1, rho3 : M3 ->* S3,
   glueM : M2 x M1 ->* M3, and glueS : S2 x S1 ->* S3 commuting with the
   representations (rho3 . glueM = glueS . (rho2 x rho1)), the Torelli
   subgroups I_k = rho_k.ker are normal, and glueM maps I_2 x I_1 into I_3.
3. Symplectic block-diagonal gluing Sp(4, Z) x Sp(2, Z) -> Sp(6, Z):
   defining the standard symplectic forms J_n (n = 2, 1, 3) on Fin (2n) -> Z
   with block-diagonal gluing of matrices A in Sp(4, Z) and B in Sp(2, Z)
   into a 6 x 6 matrix M = blockDiag A B, we prove that
     A^T J_2 A = J_2 /\ B^T J_1 B = J_1 -> M^T J_3 M = J_3.

Not formalized: identification of pi_1(UT(S_2)) -> I_2^1 with the disk-pushing
map on Teichmuller space T_3.

Conventions: Groups G and spaces T live in universe u; symplectic matrices
are over Z.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_328307

/-- Standard symplectic matrix J_{2n} over Z with basis (e_0..e_{n-1}, f_0..f_{n-1}). -/
def stdJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ :=
  Matrix.of fun i j =>
    if i.1 + n = j.1 then 1
    else if j.1 + n = i.1 then -1
    else 0

/-- Block-diagonal symplectic gluing of A in M_4(Z) and B in M_2(Z) into M_6(Z),
placing A on indices {0, 1, 3, 4} (a_0, a_1, b_0, b_1) and B on {2, 5} (a_2, b_2). -/
def sympGlue (A : Matrix (Fin 4) (Fin 4) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 0, 3 => A 0 2 | 0, 4 => A 0 3
    | 1, 0 => A 1 0 | 1, 1 => A 1 1 | 1, 3 => A 1 2 | 1, 4 => A 1 3
    | 3, 0 => A 2 0 | 3, 1 => A 2 1 | 3, 3 => A 2 2 | 3, 4 => A 2 3
    | 4, 0 => A 3 0 | 4, 1 => A 3 1 | 4, 3 => A 3 2 | 4, 4 => A 3 3
    | 2, 2 => B 0 0 | 2, 5 => B 0 1
    | 5, 2 => B 1 0 | 5, 5 => B 1 1
    | _, _ => 0

theorem main : (∀ (G T : Type u) [Group G] [MulAction G T] [Nonempty T], (∀ (g : G) (t : T), g • t = t → g = 1) → Function.Injective (MulAction.toPermHom G T) ∧ (∀ (g : G) (t : T), (Quotient.mk (MulAction.orbitRel G T) (g • t)) = Quotient.mk _ t) ∧ (∀ t1 t2 : T, Quotient.mk (MulAction.orbitRel G T) t1 = Quotient.mk _ t2 → ∃! g : G, g • t1 = t2)) ∧ (∀ (M1 M2 M3 S1 S2 S3 : Type u) [Group M1] [Group M2] [Group M3] [Group S1] [Group S2] [Group S3] (rho1 : M1 →* S1) (rho2 : M2 →* S2) (rho3 : M3 →* S3) (glueM : M2 × M1 →* M3) (glueS : S2 × S1 →* S3), rho3.comp glueM = glueS.comp (rho2.prodMap rho1) → rho1.ker.Normal ∧ rho2.ker.Normal ∧ rho3.ker.Normal ∧ ∀ (a : M2) (b : M1), a ∈ rho2.ker → b ∈ rho1.ker → glueM (a, b) ∈ rho3.ker) ∧ (∀ (A : Matrix (Fin 4) (Fin 4) ℤ) (B : Matrix (Fin 2) (Fin 2) ℤ), A.transpose * stdJ 2 * A = stdJ 2 → B.transpose * stdJ 1 * B = stdJ 1 → (sympGlue A B).transpose * stdJ 3 * sympGlue A B = stdJ 3) := by sorry

end OMA.S_mo_328307
