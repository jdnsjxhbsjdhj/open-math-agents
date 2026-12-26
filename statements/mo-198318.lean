import Mathlib

/-!
Source: https://mathoverflow.net/questions/198318
Credit: @Kay0k1

K-types of (g, K)-modules for the complex group G = SL(2, C), K = SU(2), computed with
characters of the maximal torus of K. chi a is the character of the irreducible K-type V_a of
dimension a + 1. A finite dimensional irreducible representation F(a, b) = V_a tensor conj(V_b)
of G restricts to K as V_a tensor V_b, with character chi a * chi b. A principal series
representation induced from the character n of M = the diagonal torus has, by Frobenius
reciprocity, K-type multiplicities equal to the multiplicity of the weight n in V_k, that is the
coefficient of T n in chi k. cg a b k is the Clebsch-Gordan multiplicity.
-/

namespace OMA.S_mo_198318

open LaurentPolynomial

/-- Character of the SU(2) representation V_a restricted to the diagonal torus. -/
noncomputable def chi (a : ℕ) : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range (a + 1), T ((a : ℤ) - 2 * i)

/-- The Clebsch-Gordan multiplicity of V_k in V_a tensor V_b. -/
def cg (a b k : ℕ) : ℤ :=
  if (a : ℤ) - b ≤ k ∧ (b : ℤ) - a ≤ k ∧ k ≤ a + b ∧ (a + b + k) % 2 = 0 then 1 else 0

theorem main :
    (∀ k : ℕ, ∀ n : ℤ,
      (chi k).coeff n = if -(k : ℤ) ≤ n ∧ n ≤ k ∧ ((k : ℤ) + n) % 2 = 0 then 1 else 0) ∧
    (∀ n : ℤ, (chi n.natAbs).coeff n = 1 ∧ ∀ k : ℕ, (chi k).coeff n ≠ 0 → n.natAbs ≤ k) ∧
    (∀ a b : ℕ, chi a * chi b = ∑ j ∈ Finset.range (min a b + 1), chi (a + b - 2 * j)) ∧
    (∀ a b : ℕ, ∑ k ∈ Finset.range (a + b + 1), cg a b k • chi k = chi a * chi b) ∧
    (∀ (a b N : ℕ) (m : ℕ → ℤ), ∑ k ∈ Finset.range N, m k • chi k = chi a * chi b →
      ∀ k < N, m k = cg a b k) ∧
    (∀ a b k : ℕ, cg a b k ≠ 0 → Nat.dist a b ≤ k) ∧
    (∀ a b : ℕ, cg a b (Nat.dist a b) = 1) := by
  sorry

end OMA.S_mo_198318
