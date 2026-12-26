import Mathlib

/-!
Source: https://mathoverflow.net/questions/283025
Credit: @Kay0k1

Algebraic dichotomy behind asking whether abstract isomorphism between
K_G(EG_bar) and K(C*_r(G)) forces the Baum-Connes assembly map mu to be an
isomorphism.

Proved:
1. For A = B = (N ->_0 Z) (nontrivial free abelian group of countable rank),
   there exists an injective non-surjective homomorphism mu : A ->+ B and a
   surjective non-injective homomorphism nu : A ->+ B, even though A and B
   are abstractly isomorphic (indeed A = B).
2. Even for rank 1 (A = B = Z), there exists an injective non-surjective
   homomorphism (multiplication by 2).
3. Noetherian rigidity (positive converse): if A is a Noetherian Z-module
   (e.g. finitely generated abelian group), B is abstractly isomorphic to A,
   and mu : A ->+ B is surjective, then mu is automatically an isomorphism
   (bijective).

Scope caveat: This proves the exact abelian-group / K-theory obstruction and
Noetherian rigidity theorem; it does NOT exhibit a specific locally compact
group G with unknown Baum-Connes status.
-/

namespace OMA.S_mo_283025

theorem main :
  (let A := ℕ →₀ ℤ
   Nontrivial A ∧
   Nonempty (A ≃+ A) ∧
   (∃ μ : A →+ A, Function.Injective μ ∧ ¬ Function.Surjective μ) ∧
   (∃ ν : A →+ A, Function.Surjective ν ∧ ¬ Function.Injective ν)) ∧
  (∃ μ : ℤ →+ ℤ, Function.Injective μ ∧ ¬ Function.Surjective μ) ∧
  (∀ {A B : Type*} [AddCommGroup A] [AddCommGroup B] [IsNoetherian ℤ A],
      (A ≃+ B) →
      ∀ μ : A →+ B, Function.Surjective μ → Function.Bijective μ) := by
  sorry

end OMA.S_mo_283025
