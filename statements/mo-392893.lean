import Mathlib

/-!
# `SL(n)` Center `μ_n`, `PGL(n)` Quotient, and `H*(ℂℙ^{n-1}) ≅ K[h]/(h^n)`

Source: https://mathoverflow.net/questions/392893 (question body recalling
Witten's example of geometric Langlands duality for `G^∨ = SL(n, ℂ)`,
`G = PGL(n, ℂ)`, standard representation `V = ℂ^n`, and
`H*(ℂℙ^{n-1}) ≅ V` as vector spaces).

This statement formalizes two exact algebraic pillars of that duality:
1. **Center of `SL(n)` is `μ_n`:** for any field `K` and `n : ℕ` (`1 ≤ n`), a
   scalar matrix `c • (1 : Matrix (Fin n) (Fin n) K)` belongs to
   `Matrix.SpecialLinearGroup (Fin n) K` (i.e. has determinant `1`) if and only
   if `c ^ n = 1`; and every scalar matrix `c • 1` commutes with all matrices
   in `Matrix.SpecialLinearGroup (Fin n) K` (lying in its center).
2. **Dimension match `dim_K(K[h] / (h^n)) = n = dim_K(K^n)`:** for any field `K`
   and `n : ℕ` (`1 ≤ n`), the truncated polynomial algebra
   `Polynomial K ⧸ Ideal.span {Polynomial.X ^ n}` satisfies
   `Module.finrank K (Polynomial K ⧸ Ideal.span {Polynomial.X ^ n}) = n`
   (`= Module.finrank K (Fin n → K)`), and the image of `Polynomial.X` is
   nilpotent of index `n` (`h ^ n = 0` and `∀ k < n, h ^ k ≠ 0`).

What is not formalized: clutching functions of holomorphic `PGL(n, ℂ)`-bundles
on `ℂℙ¹`, Uhlenbeck compactifications `𝒩̄(ρ)`, or orthogonal/symplectic
geometric Langlands.

Credit: @yhay81
-/

namespace OMA.S_mo_392893

theorem main : ∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n → (∀ c : K, (c • (1 : Matrix (Fin n) (Fin n) K)).det = 1 ↔ c ^ n = 1) ∧ (∀ (c : K) (A : Matrix (Fin n) (Fin n) K), (c • 1) * A = A * (c • 1)) ∧ (let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ n}; let h : Polynomial K ⧸ I := Ideal.Quotient.mk I Polynomial.X; h ^ n = 0 ∧ (∀ k : ℕ, k < n → h ^ k ≠ 0) ∧ Module.finrank K (Polynomial K ⧸ I) = n ∧ Module.finrank K (Fin n → K) = n) := by sorry

end OMA.S_mo_392893
