import Mathlib

/-!
# Representation-finiteness of the local symmetric Nakayama algebras

Source: https://mathoverflow.net/questions/232526
Credit: @Kay0k1

For a field K and n a natural number, the truncated polynomial algebra K[X]/(X^n) is a local
symmetric Nakayama algebra, the local members of the first family in the classification
quoted in the post. Its modules are the K[X]-modules annihilated by X^n.
1. Every finitely generated K[X]-module annihilated by X^n is isomorphic to a finite direct
   sum of cyclic modules K[X]/(X^e) with e at most n (summands with e = 0 are zero).
2. The cyclic module K[X]/(X^e) has dimension e over K, so the possible nonzero summands
   K[X]/(X^1), ..., K[X]/(X^n) are pairwise non-isomorphic, and each is annihilated by X^n.
Hence the algebra has finitely many indecomposable modules up to isomorphism, all listed
explicitly. Only this local family is treated: the full classification of
representation-finite symmetric algebras up to stable equivalence is not proved.
-/

namespace OMA.S_mo_232526

open Polynomial DirectSum

theorem main :
    (∀ (K : Type) [Field K] (n : ℕ) (M : Type) [AddCommGroup M] [Module K[X] M]
      [Module.Finite K[X] M], (∀ m : M, (X : K[X]) ^ n • m = 0) →
      ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ), (∀ i, e i ≤ n) ∧
        Nonempty (M ≃ₗ[K[X]] ⨁ i : ι, K[X] ⧸ Ideal.span {(X : K[X]) ^ e i})) ∧
    (∀ (K : Type) [Field K] (e : ℕ),
      Module.finrank K (K[X] ⧸ Ideal.span {(X : K[X]) ^ e}) = e) ∧
    (∀ (K : Type) [Field K] (n e : ℕ), e ≤ n →
      ∀ m : K[X] ⧸ Ideal.span {(X : K[X]) ^ e}, (X : K[X]) ^ n • m = 0) := by
  sorry

end OMA.S_mo_232526
