import Mathlib

/- Riemann-Hurwitz genus, Hodge eigenspace dimensions, and Torelli codimension for the cyclic
cover families C_n : y^n = x(x - 1)(x - t) branched over {0, 1, t, infinity}.
For every n >= 2:
(1) Riemann-Hurwitz gives 2 * g(C_n) - 2 = n * (-2) + 3 * (n - 1) + (n - gcd(n, 3)),
    with g(C_4) = 3 and g(C_6) = 4 (Moller's two Shimura-Teichmuller curves in M_3 and M_4);
(2) the cyclic-group Hodge eigenspace dimensions d_a = [3a/n] - 1_{n | 3a} (for 1 <= a < n)
    sum exactly to g(C_n) via the pairing d_a + d_{n-a};
(3) the dimension gap between A_g and M_g satisfies 2 * (dim A_g - dim M_g) = (g - 2) * (g - 3)
    for all g >= 2, so dim M_3 = dim A_3 = 6 while dim M_g < dim A_g for all g >= 4.
This clarifies the exact genus, Hodge-decomposition, and M_g vs A_g dimension structure behind
cyclic covers; the full classification of Shimura and Teichmuller curves is not formalized. -/
namespace OMA.S_mo_226516

/-- Genus of the cyclic cover C_n : y^n = x(x-1)(x-t) branched over 4 points. -/
def cyclicGenus (n : ℕ) : ℕ :=
  (2 * n - 1 - Nat.gcd n 3) / 2

/-- Dimension of the a-th eigenspace H^(1,0)(C_n)[zeta_n^a] for 1 <= a < n. -/
def hodgeDim (n a : ℕ) : ℕ :=
  if n ∣ 3 * a then (3 * a) / n - 1 else (3 * a) / n

/-- Complex dimension of the moduli space of curves M_g (for g >= 2). -/
def dimMg (g : ℕ) : ℕ := 3 * g - 3

/-- Complex dimension of the moduli space of principally polarized abelian varieties A_g. -/
def dimAg (g : ℕ) : ℕ := g * (g + 1) / 2

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (2 * cyclicGenus n : ℤ) - 2 = (n : ℤ) * (-2) + 3 * ((n : ℤ) - 1) + ((n : ℤ) - Nat.gcd n 3)) ∧
    cyclicGenus 4 = 3 ∧
    cyclicGenus 6 = 4 ∧
    (∀ n : ℕ, 2 ≤ n → ∑ a ∈ Finset.Ico 1 n, hodgeDim n a = cyclicGenus n) ∧
    (∀ g : ℕ, 2 ≤ g → 2 * (dimAg g - dimMg g) = (g - 2) * (g - 3)) ∧
    dimMg 3 = dimAg 3 ∧
    (∀ g : ℕ, 4 ≤ g → dimMg g < dimAg g) := by
  sorry

end OMA.S_mo_226516
