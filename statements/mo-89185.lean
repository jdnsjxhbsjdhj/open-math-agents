/-
Hodge and algebraic de Rham numbers of smooth hypersurfaces (Deligne, SGA 7 II Exp. XI)

Source: https://mathoverflow.net/questions/89185
The question asks how to compute the algebraic de Rham cohomology / Hodge numbers
of a smooth degree-d hypersurface X in P^n_k over an algebraically closed field
of characteristic p > 0. A comment notes that Deligne (SGA 7 II, Expose XI) proved
the same formulas hold as in characteristic 0 (via Griffiths residue / Hirzebruch-
Riemann-Roch formulas).

We formalize the exact Griffiths-Deligne primitive middle Hodge number formula
h_0^{p, n-1-p}(X) = coeff_{t^{(p+1)d - (n+1)}} ((1 + t + ... + t^{d-2})^{n+1})
(defined as 0 when (p + 1) * d < n + 1) in Polynomial Z:
1. Non-negativity: 0 <= primHodge n d p for all n, d, p.
2. Hodge / Serre symmetry: for n >= 1, d >= 2, and p <= n - 1,
   primHodge n d p = primHodge n d (n - 1 - p).
3. Adjunction / geometric genus formula: for n >= 1 and d >= 2,
   - if d < n + 1 (Fano hypersurface), primHodge n d 0 = 0;
   - if d >= n + 1, primHodge n d 0 = C(d - 1, n)
     (in particular, for Calabi-Yau hypersurfaces d = n + 1, primHodge n d 0 = 1).
4. Explicit SGA 7 II evaluations:
   - plane cubic (n = 2, d = 3): h^{1,0} = h^{0,1} = 1;
   - quartic K3 surface (n = 3, d = 4): (h^{2,0}, h_0^{1,1}, h^{0,2}) = (1, 19, 1);
   - quintic Calabi-Yau threefold (n = 4, d = 5):
     (h^{3,0}, h^{2,1}, h^{1,2}, h^{0,3}) = (1, 101, 101, 1).

Not formalized: the comparison theorem identifying algebraic de Rham cohomology
in characteristic p > 0 with these combinatorial Hodge numbers (SGA 7 II Exp. XI).

Conventions: Polynomial Z with Finset.sum defines the truncated geometric sum.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_89185

/-- Truncated geometric polynomial 1 + X + ... + X^{d-2} in Z[X]. -/
noncomputable def truncGeom (d : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d - 1), Polynomial.X ^ j

/-- Primitive middle Hodge number h_0^{p, n-1-p}(X) of a smooth degree-d hypersurface in P^n. -/
noncomputable def primHodge (n d p : ℕ) : ℤ :=
  if n + 1 ≤ (p + 1) * d then
    ((truncGeom d) ^ (n + 1)).coeff ((p + 1) * d - (n + 1))
  else 0

theorem main : (∀ n d p : ℕ, 0 ≤ primHodge n d p) ∧ (∀ n d p : ℕ, 1 ≤ n → 2 ≤ d → p ≤ n - 1 → primHodge n d p = primHodge n d (n - 1 - p)) ∧ (∀ n d : ℕ, 1 ≤ n → 2 ≤ d → (d < n + 1 → primHodge n d 0 = 0) ∧ (n + 1 ≤ d → primHodge n d 0 = (Nat.choose (d - 1) n : ℤ))) ∧ (primHodge 2 3 0 = 1 ∧ primHodge 2 3 1 = 1) ∧ (primHodge 3 4 0 = 1 ∧ primHodge 3 4 1 = 19 ∧ primHodge 3 4 2 = 1) ∧ (primHodge 4 5 0 = 1 ∧ primHodge 4 5 1 = 101 ∧ primHodge 4 5 2 = 101 ∧ primHodge 4 5 3 = 1) := by sorry

end OMA.S_mo_89185
