import Mathlib

/-!
Source: https://mathoverflow.net/questions/146240
Credit: @Kay0k1

Weighted monomial basis model for the polynomial homology presentations of BU(n) and loop SU(n). In weight n the BU basis is exactly the loop basis plus one monomial, and in lower weights they agree. Homology presentations and Thom isomorphisms are external. No spectrum equivalence or bud construction is formalized.
-/

namespace OMA.S_mo_146240

def basisAt (r k : ℕ) : Set (ℕ → ℕ) :=
  {a | (∀ i, r ≤ i → a i = 0) ∧ ∑ i ∈ Finset.range r, (i+1) * a i = k}

def gen (n : ℕ) : ℕ → ℕ := fun i => if i = n then 1 else 0

theorem main :
  ∀ n k : ℕ, k ≤ n + 1 →
    basisAt (n+1) k = basisAt n k ∪ {a | k = n+1 ∧ a = gen n} ∧
    gen n ∉ basisAt n k := by
  sorry

end OMA.S_mo_146240
