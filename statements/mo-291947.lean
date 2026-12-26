/-
Topological K-theory of ℙⁿ: filtration I^k / I^{k+1} ≃ ℤ and Chern character multiplicativity

Source: https://mathoverflow.net/questions/291947
Recalling the Barth–Larsen theorem that H^i(ℙⁿ, ℤ) → H^i(X, ℤ) is an
isomorphism for i ≤ n - 2 l when X ⊆ ℙⁿ has codimension l, the question asks
for a native K-theory analogue, noting that for torsion-free X the associated
graded ring of the topological filtration K(X) = K_{(0)} ⊇ K_{(1)} ⊇ ... is
the even integral cohomology ring.

We formalize the exact algebraic K-theory filtration, Chern character, and
Barth–Larsen range theorems:
1. Topological filtration of K(ℙⁿ) = ℤ[x] / (x^{n+1}) (x = [O(1)] - 1):
   Let Kring n := Polynomial ℤ ⧸ Ideal.span {Polynomial.X ^ (n + 1)} and
   Kfilt n k := Ideal.span {bar(x)^k} (equivalently polynomials divisible by x^k):
   - Descending filtration: Kfilt n 0 = ⊤ and Kfilt n (k + 1) ≤ Kfilt n k;
   - Exact vanishing: Kfilt n (n + 1) = ⊥;
   - Exact associated graded rank-1 isomorphism matching H^{2k}(ℙⁿ, ℤ) = ℤ:
     For ALL 0 ≤ k ≤ n, (Kfilt n k : Submodule ℤ (Kring n)) ⧸
       (Kfilt n (k + 1)).comap (Kfilt n k).subtype ≃ₗ[ℤ] ℤ!
     (Induced by extracting coeff k of the polynomial representative!)
2. Truncated exponential Chern character ch(t) = ∑_{j=0}^n t^j / j! in ℚ[t] / (t^{n+1}):
   For ALL n : ℕ and ALL a, b : ℚ:
   chPoly n a * chPoly n b ≡ chPoly n (a + b) (mod t^{n+1}),
   i.e., chPoly n a * chPoly n b - chPoly n (a + b) ∈ Ideal.span {t^{n+1}}
   (equivalently, coefficient-by-coefficient binomial identity for all j ≤ n)!
3. Barth–Larsen isomorphism range arithmetic:
   For codimension l ≤ n / 2, H²(ℙⁿ, ℤ) → H²(X, ℤ) (giving Pic / c₁) lies in
   the Barth–Larsen range (2 ≤ n - 2 l) iff 2 l + 2 ≤ n!

Not formalized: proving the topological Barth–Larsen theorem or constructing
the Atiyah–Hirzebruch spectral sequence for arbitrary smooth subvarieties X ⊆ ℙⁿ.

Conventions: K(ℙⁿ) as Polynomial ℤ quotiented by (X^{n+1}); Chern character
coefficients over ℚ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_291947

/-- K(ℙⁿ) = ℤ[x] / (x^{n+1}) where x = [O(1)] - 1. -/
abbrev Kring (n : ℕ) : Type :=
  Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}

/-- k-th step K_{(k)}(ℙⁿ) = (x^k) of the topological filtration on K(ℙⁿ). -/
noncomputable def Kfilt (n k : ℕ) : Ideal (Kring n) :=
  Ideal.span {(Ideal.Quotient.mk _ (Polynomial.X : Polynomial ℤ)) ^ k}

/-- Truncated exponential Chern character ch_n(a) = ∑_{j=0}^n (a^j / j!) t^j ∈ ℚ[t]. -/
noncomputable def chPoly (n : ℕ) (a : ℚ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (a ^ j / (Nat.factorial j : ℚ)) * Polynomial.X ^ j

theorem main : (∀ n : ℕ, Kfilt n 0 = ⊤ ∧ (∀ k : ℕ, Kfilt n (k + 1) ≤ Kfilt n k) ∧ Kfilt n (n + 1) = ⊥) ∧ (∀ (n k : ℕ), k ≤ n → Nonempty ((((Kfilt n k).restrictScalars ℤ) ⧸ ((Kfilt n (k + 1)).restrictScalars ℤ).comap ((Kfilt n k).restrictScalars ℤ).subtype) ≃ₗ[ℤ] ℤ)) ∧ (∀ (n : ℕ) (a b : ℚ), chPoly n a * chPoly n b - chPoly n (a + b) ∈ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (n + 1)}) ∧ (∀ n l : ℕ, 2 * l + 2 ≤ n ↔ 2 ≤ n - 2 * l) := by sorry

end OMA.S_mo_291947
