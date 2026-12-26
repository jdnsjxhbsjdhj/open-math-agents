import Mathlib

/- Minuscule cocharacter dimension and p-adic lattice index identities for the GL_n local model of a Shimura variety (Drinfeld / Grassmannian case). For integers 0 <= r <= n, the pairing of 2*rho with the minuscule cocharacter mu = (1^r, 0^(n-r)) equals the Grassmannian dimension r*(n - r), is symmetric under dualization r <-> n - r, is strictly positive for 0 < r < n, and satisfies the p-adic lattice index factorization p^r * p^(n - r) = p^n. This captures the exact numerical invariants of the GL_n local model and Grassmannian without developing adic spaces, diamonds, or shtukas. -/
namespace OMA.S_mo_413650

def twoRhoPairMu (n r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range r, ((n : ℤ) - 1 - 2 * (i : ℤ))

theorem main : ∀ (n r p : ℕ), r ≤ n →
    twoRhoPairMu n r = (r : ℤ) * ((n : ℤ) - (r : ℤ)) ∧
    twoRhoPairMu n r = twoRhoPairMu n (n - r) ∧
    (0 < r → r < n → 0 < twoRhoPairMu n r) ∧
    p ^ r * p ^ (n - r) = p ^ n ∧
    (2 ≤ p → 1 ≤ r → 1 < p ^ r) := by
  sorry

end OMA.S_mo_413650
