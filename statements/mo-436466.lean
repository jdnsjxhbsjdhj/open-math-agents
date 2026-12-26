import Mathlib

/-!
# Hodge Symmetry, Betti Symmetry, and Evenness of Odd Betti Numbers

Source: https://mathoverflow.net/questions/436466 (question body and comments
deriving Hodge symmetry `h^{p,q} = h^{q,p}` from Hodge–de Rham degeneration,
Serre duality `h^{p,q} = h^{n-p,n-q}`, and hard Lefschetz
`h^{p,q} = h^{n-q,n-p}`).

For a dimension `n : ℕ` and Hodge numbers `h : ℕ → ℕ → ℕ` satisfying Serre
duality and hard Lefschetz on `{0, …, n}²`, define the Betti numbers
`b k := ∑ p ∈ Finset.range (k + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0`.
Then:
1. Hodge symmetry: `h p q = h q p` for all `p, q ≤ n`.
2. Poincaré/Betti symmetry: `b k = b (2 * n - k)` for all `k ≤ 2 * n`.
3. Evenness of odd Betti numbers: `Even (b k)` for every odd `k` (using
   `h p (k - p) = h (k - p) p` and `p ≠ k - p`).
4. Euler characteristic identity:
   `∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (b k : ℤ) = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ (p + q) * (h p q : ℤ)`.

What is not formalized: algebraic de Rham cohomology, Deligne–Illusie
degeneration mod `p²`, Serre duality, or hard Lefschetz for smooth projective
varieties in characteristic `0`.

Credit: @yhay81
-/

namespace OMA.S_mo_436466

theorem main : ∀ (n : ℕ) (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, p ≤ n → q ≤ n → h p q = h (n - p) (n - q)) → (∀ p q : ℕ, p ≤ n → q ≤ n → h p q = h (n - q) (n - p)) → let b := fun k : ℕ ↦ ∑ p ∈ Finset.range (k + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0; (∀ p q : ℕ, p ≤ n → q ≤ n → h p q = h q p) ∧ (∀ k : ℕ, k ≤ 2 * n → b k = b (2 * n - k)) ∧ (∀ k : ℕ, Odd k → Even (b k)) ∧ ((∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (b k : ℤ)) = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ (p + q) * (h p q : ℤ)) := by sorry

end OMA.S_mo_436466
