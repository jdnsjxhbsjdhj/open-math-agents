import Mathlib

/- Algebraic determinant-valuation invariant on the affine Grassmannian
GL_n(k((t))) / GL_n(k[[t]]) (mo-364818).
For a field k and dimension n, let R = k[[t]] be the formal power series ring
and K = k((t)) the Laurent series field, with canonical inclusion
R ->+* K and t-adic valuation ord : K^x -> Z (given by HahnSeries.order).
We prove:
1. The inclusion R ->+* K induces a group homomorphism
   incl : GL_n(R) ->* GL_n(K).
2. The composite detVal : GL_n(K) -> Z sending g to HahnSeries.order (det g).val
   is a group homomorphism (detVal (g * h) = detVal g + detVal h and detVal 1 = 0).
3. detVal vanishes identically on the image of the positive loop group
   GL_n(R) (since det g is a unit in R, its HahnSeries order is 0).
4. Consequently, detVal descends to a well-defined map on the left-coset
   quotient Gr_n = GL_n(K) / GL_n(R) (the affine Grassmannian points),
   invariant under right multiplication by GL_n(R) and left multiplication
   by GL_n(R).
5. For any diagonal cocharacter lambda : Fin n -> Z, the matrix
   diag(t^(lambda i)) lies in GL_n(K) and maps to sum_i lambda i.
6. For every n >= 1, the induced map Gr_n -> Z is surjective.
Does not formalize the analytic topology, homotopy equivalence with the
polynomial loop space, or the Beilinson-Drinfeld Grassmannian. -/
namespace OMA.S_mo_364818

/-- The canonical embedding from formal power series k[[t]] into Laurent series k((t)). -/
noncomputable abbrev psToLs (k : Type*) [Field k] : PowerSeries k →+* LaurentSeries k :=
  algebraMap (PowerSeries k) (LaurentSeries k)

/-- The induced group homomorphism GL_n(k[[t]]) ->* GL_n(k((t))). -/
noncomputable def inclGL (k : Type*) [Field k] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) (PowerSeries k) →*
    Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k) :=
  Units.map (psToLs k).mapMatrix.toMonoidHom

/-- The determinant valuation GL_n(k((t))) -> Z given by order(det g). -/
noncomputable def detVal (k : Type*) [Field k] (n : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k)) : ℤ :=
  (g.1.det : LaurentSeries k).order

theorem main :
    ∀ (k : Type*) [Field k] (n : ℕ),
      (∀ g h, detVal k n (g * h) = detVal k n g + detVal k n h) ∧
      (detVal k n 1 = 0) ∧
      (∀ u : Matrix.GeneralLinearGroup (Fin n) (PowerSeries k),
        detVal k n (inclGL k n u) = 0) ∧
      (∃ pi0 : (Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k) ⧸ (inclGL k n).range) → ℤ,
        (∀ g, pi0 (QuotientGroup.mk g) = detVal k n g) ∧
        (∀ (u : Matrix.GeneralLinearGroup (Fin n) (PowerSeries k))
           (q : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k) ⧸ (inclGL k n).range),
          pi0 (inclGL k n u • q) = pi0 q) ∧
        (∀ (lam : Fin n → ℤ),
          ∃ g : Matrix.GeneralLinearGroup (Fin n) (LaurentSeries k),
            (∀ i j, g.1 i j = if i = j then HahnSeries.single (lam i) (1 : k) else 0) ∧
            pi0 (QuotientGroup.mk g) = ∑ i : Fin n, lam i) ∧
        (0 < n → Function.Surjective pi0)) := by
  sorry

end OMA.S_mo_364818
