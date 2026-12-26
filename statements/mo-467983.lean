/-
Toric reduction monodromy sequence 0 -> M(A^v) -> M(A) -> Phi(A) -> 0 and component groups

Source: https://mathoverflow.net/questions/467983
For an abelian variety A over a local field with toric reduction, the
question recalls the exact sequence relating the character groups of the
Neron-model torus and the component group Phi(A) = A_s / A_s^0 via the
monodromy operator:
  0 -> M(A^v) --N--> M(A) -> Phi(A) -> 0.

We formalize the exact lattice, monodromy-pairing, and component-group theory
(Grothendieck SGA 7 IX):
1. Injectivity and exactness from positive-definite monodromy pairing:
   For any symmetric positive-definite integer matrix B ∈ M_g(ℤ)
   (Bᵀ = B and ∀ v ≠ 0, v · (B v) > 0), the monodromy homomorphism
   N_B : (Fin g -> ℤ) ->ₗ[ℤ] (Fin g -> ℤ), v ↦ B v, is ALWAYS injective,
   and defines an exact sequence
   0 -> M --N_B--> M --q--> M / im(N_B) -> 0
   (i.e. Function.Injective N_B, LinearMap.range N_B = LinearMap.ker q,
   Function.Surjective q).
2. Congruence invariance (change of basis of the character lattice M):
   For any P ∈ GL_g(ℤ), B' = Pᵀ B P preserves symmetry, positive definiteness,
   and determinant (B'.det = B.det = ±|Phi(A)|).
3. Explicit genus-1 case (Tate curve / Kodaira type I_n, n >= 1):
   For B = [[n]], N_B is injective and the component group satisfies
   Phi(E) = ℤ / nℤ ≃ₗ[ℤ] ZMod n, with |Phi(E)| = n = det(B)!
4. Explicit genus-2 case (symmetric positive-definite monodromy matrix
   B = [[2, -1], [-1, 2]] of determinant 3, Jacobian of a 3-edge banana graph!):
   - Bᵀ = B, B.det = 3, and B is strictly positive definite on ℤ² \ {0};
   - N_B is injective and Phi(J) = ℤ² / im(N_B) ≃ₗ[ℤ] ZMod 3, with
     exact cardinality |Phi(J)| = 3 = det(B)!

Not formalized: constructing the Neron model of A over a local field or
identifying RPhi(Z_l) with Phi(A) for general semistable reduction.

Conventions: Character lattices M = Fin g -> ℤ; monodromy matrices via
Matrix (Fin g) (Fin g) ℤ; quotients via Submodule.mkQ and ZMod n.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_467983

/-- Monodromy matrix [[2, -1], [-1, 2]] for the 3-edge banana curve (genus 2, det 3). -/
def bananaMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = j then 2 else -1

/-- Genus-1 Tate curve Kodaira I_n monodromy matrix [[n]]. -/
def tateMat (n : ℕ) : Matrix (Fin 1) (Fin 1) ℤ :=
  Matrix.of fun _ _ => (n : ℤ)

/-- Symmetry and strict positive definiteness of an integer monodromy pairing. -/
def IsMonodromyMat {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  B.transpose = B ∧ ∀ v : Fin g → ℤ, v ≠ 0 → 0 < dotProduct v (B.mulVec v)

theorem main : (∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), IsMonodromyMat B → Function.Injective B.mulVecLin ∧ LinearMap.range B.mulVecLin = LinearMap.ker (Submodule.mkQ (LinearMap.range B.mulVecLin)) ∧ Function.Surjective (Submodule.mkQ (LinearMap.range B.mulVecLin))) ∧ (∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ) (P : Matrix.GeneralLinearGroup (Fin g) ℤ), IsMonodromyMat B → IsMonodromyMat (P.val.transpose * B * P.val) ∧ (P.val.transpose * B * P.val).det = B.det) ∧ (∀ n : ℕ, 1 ≤ n → IsMonodromyMat (tateMat n) ∧ (tateMat n).det = (n : ℤ) ∧ Nonempty (((Fin 1 → ℤ) ⧸ LinearMap.range (tateMat n).mulVecLin) ≃ₗ[ℤ] ZMod n)) ∧ (IsMonodromyMat bananaMat ∧ bananaMat.det = 3 ∧ Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.range bananaMat.mulVecLin) ≃ₗ[ℤ] ZMod 3)) := by sorry

end OMA.S_mo_467983
