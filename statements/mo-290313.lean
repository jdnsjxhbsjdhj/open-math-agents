import Mathlib

/- The group H^k(X x Delta^n, X x boundary) in Bloch's regulator. With M the cohomology of X in the appropriate degree, the combinatorial complex of the pair (n-simplex, union of its faces) has cochains on the intersections of faces indexed by proper subsets I of the n+1 faces. It is exact below degree n, and in degree n its cohomology is M. -/
namespace OMA.S_mo_290313

def delta {n : ℕ} {M : Type*} [AddCommGroup M] (c : Finset (Fin (n + 1)) → M)
    (J : Finset (Fin (n + 1))) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • c (J.erase j)

theorem main : ∀ (n : ℕ) (M : Type) [AddCommGroup M],
    (∀ c : Finset (Fin (n + 1)) → M, ∀ J, delta (delta c) J = 0) ∧
    (∀ p < n, ∀ c : Finset (Fin (n + 1)) → M,
      (∀ J : Finset (Fin (n + 1)), J.card = p + 1 → delta c J = 0) →
      ∃ b : Finset (Fin (n + 1)) → M, ∀ I : Finset (Fin (n + 1)), I.card = p → c I = delta b I) ∧
    (∀ c : Finset (Fin (n + 1)) → M,
      (∃ b : Finset (Fin (n + 1)) → M, ∀ I : Finset (Fin (n + 1)), I.card = n → c I = delta b I) ↔
        delta c Finset.univ = 0) ∧
    (∀ m : M, ∃ c : Finset (Fin (n + 1)) → M, delta c Finset.univ = m) := by
  sorry

end OMA.S_mo_290313
