import Mathlib

/-!
# The combinatorial Hodge numbers of a smooth hypersurface in projective space

Source: https://mathoverflow.net/questions/347348

The post asks whether there is an algorithm for the Hodge numbers of a generic hypersurface or complete intersection in a
toric variety, in terms of the polytope, and whether there are unknowns that block it. This file treats the basic toric
case, a smooth hypersurface X of degree d in projective space P^n (polytope d times the standard simplex). By Griffiths
residues, for the Fermat (hence any smooth) hypersurface the primitive Hodge number h^{n-1-p,p} is the number of
exponent vectors a in {0, ..., d-2}^(n+1) with a_0 + ... + a_n = (p+1)d - n - 1. This count is `hprim n d p`, a
purely combinatorial algorithm.

`main` proves that this algorithm has the properties forced by Hodge theory and recovers known values:
1. Hodge symmetry: `hprim n d p = hprim n d q` when p + q = n - 1.
2. The primitive middle Betti number: d times the sum over p < n of `hprim n d p` equals
   (d-1)^(n+1) + (-1)^(n+1) (d-1).
3. Calabi-Yau case d = n + 1: h^{n-1,0} = 1.
4. The quintic threefold (n = 4, d = 5): h^{2,1} = 101.

The identification of `hprim` with the geometric Hodge numbers (Griffiths) is quoted, not proved.
-/

namespace OMA.S_mo_347348

/-- The number of exponent vectors `a : Fin (n + 1) → ℕ` with every `a i ≤ d - 2` and
`∑ i, a i + (n + 1) = (p + 1) * d`, that is the primitive Hodge number h^{n-1-p,p} of a smooth
hypersurface of degree `d` in P^n. -/
def hprim (n d p : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (d - 1)).filter
    (fun a => ∑ i, a i + (n + 1) = (p + 1) * d)).card

theorem main :
    (∀ n d : ℕ, 1 ≤ n → 2 ≤ d →
      (∀ p q : ℕ, p + q + 1 = n → hprim n d p = hprim n d q) ∧
      (d : ℤ) * ∑ p ∈ Finset.range n, (hprim n d p : ℤ) =
        ((d : ℤ) - 1) ^ (n + 1) + (-1) ^ (n + 1) * ((d : ℤ) - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → hprim n (n + 1) 0 = 1) ∧
    hprim 4 5 1 = 101 := by
  sorry

end OMA.S_mo_347348
