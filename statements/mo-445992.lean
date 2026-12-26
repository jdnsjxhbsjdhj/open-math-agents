import Mathlib

/-!
# Unramified Euler factors of motives versus unramified principal series

Source: https://mathoverflow.net/questions/445992
Credit: @Kay0k1

The post proposes, at a place v where a motive M is unramified, to take the eigenvalues
alpha_1, ..., alpha_n of the geometric Frobenius on an l-adic realization as Satake parameters
of an unramified principal series pi_v, so that L_v(pi_v, s) and L_v(M, s) are both
1 / ((1 - alpha_1 X) ... (1 - alpha_n X)) with X = q^(-s), and asks whether this attachment
is correct and compatible with tensor products, direct sums and duals.

Write eulerPoly F = det(1 - X F) for a Frobenius matrix F (the reciprocal of the Euler factor)
and satakePoly alpha = (1 - alpha_1 X) ... (1 - alpha_n X). For complex matrices:
1. If F = P diag(alpha) P^(-1) is semisimple, then eulerPoly F = satakePoly alpha.
2. Tensor products: for semisimple F, G with eigenvalues alpha, beta, the Kronecker product
   has eulerPoly equal to the product of (1 - alpha_i beta_j X) over all i, j, which is the
   unramified Rankin-Selberg factor of the corresponding principal series.
3. Direct sums and extensions: for a block upper triangular matrix with diagonal blocks A, B
   and any off-diagonal block E, eulerPoly is eulerPoly A times eulerPoly B. So Euler factors
   are multiplicative and do not see extension classes (they only see the semisimplification).
4. Duals: if the alpha_i are nonzero, the contragredient Frobenius (F^(-1)) transposed has
   eulerPoly equal to satakePoly of the inverses alpha_i^(-1).
5. For nonzero parameters, satakePoly alpha = satakePoly beta iff alpha and beta agree as
   multisets, so the Euler factor determines the unramified Satake parameters up to order.

Scope: only this local linear algebra at unramified places is formalized. Motives, l-adic
realizations, automorphic representations, ramified places, archimedean places and the global
existence of pi_M (which is the open Langlands conjecture) are not.
-/

namespace OMA.S_mo_445992

open Matrix
open scoped Polynomial Kronecker

/-- The polynomial det(1 - X F) of a Frobenius matrix F; the Euler factor is its inverse at
X = q^(-s). -/
noncomputable def eulerPoly {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) : ℂ[X] :=
  (1 - (Polynomial.X : ℂ[X]) • F.map Polynomial.C).det

/-- The polynomial (1 - alpha_1 X) ... (1 - alpha_n X) attached to Satake parameters alpha. -/
noncomputable def satakePoly {ι : Type} [Fintype ι] (α : ι → ℂ) : ℂ[X] :=
  ∏ i, (1 - Polynomial.C (α i) * Polynomial.X)

theorem main :
    (∀ (n : ℕ) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (α : Fin n → ℂ),
      eulerPoly (P.val * diagonal α * P.val⁻¹) = satakePoly α) ∧
    (∀ (n m : ℕ) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (Q : (Matrix (Fin m) (Fin m) ℂ)ˣ)
      (α : Fin n → ℂ) (β : Fin m → ℂ),
      eulerPoly ((P.val * diagonal α * P.val⁻¹) ⊗ₖ (Q.val * diagonal β * Q.val⁻¹)) =
        ∏ i, ∏ j, (1 - Polynomial.C (α i * β j) * Polynomial.X)) ∧
    (∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
      (E : Matrix (Fin n) (Fin m) ℂ),
      eulerPoly (fromBlocks A E 0 B) = eulerPoly A * eulerPoly B) ∧
    (∀ (n : ℕ) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (α : Fin n → ℂ), (∀ i, α i ≠ 0) →
      eulerPoly ((P.val * diagonal α * P.val⁻¹)⁻¹ᵀ) = satakePoly (fun i => (α i)⁻¹)) ∧
    (∀ (n : ℕ) (α β : Fin n → ℂ), (∀ i, α i ≠ 0) → (∀ i, β i ≠ 0) →
      (satakePoly α = satakePoly β ↔
        Multiset.map α Finset.univ.val = Multiset.map β Finset.univ.val)) := by
  sorry

end OMA.S_mo_445992
