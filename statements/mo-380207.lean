/-
Rank of the top Chow group: cellular decomposition and Fulton blowup formula

Source: https://mathoverflow.net/questions/380207
For a regular integral finite-type scheme X/Z of dimension d, the question asks
when the rank of the finitely generated top Chow group CH^d(X) is computable
(beyond cellular stratifications and q = 1, d). A comment highlights blowing up
projective space along a curve Z with known Chow groups.

We formalize the exact rank, torsion-freeness, and Fulton blowup formulas:
1. Cellular / affine-stratification Chow groups (CH^q(X) ~= Fin (c q) -> Z):
   Every free finitely generated abelian group Fin r -> Z is Module.Finite Z,
   torsion-free (1 <= k -> k • x = 0 -> x = 0), and satisfies
     Module.finrank Z (Fin r -> Z) = r!
   In particular, cellular spaces with rank sequence c give exact Chow ranks.
2. Fulton blowup formula for Bl_Z X along a smooth center Z of codimension r >= 2:
     rkChowBlowup rkX rkZ r q = rkX q + sum_{i=1}^{r-1} rkZ (q - i)
   (with rkZ t = 0 for t < 0).
   Prove:
   - Total rank across all codimensions (for dim X = d, dim Z = d - r):
       sum_{q=0}^d rkChowBlowup = sum_{q=0}^d rkX q + (r - 1) * sum_{j=0}^{d-r} rkZ j.
   - Blowup of P^n (n >= 3) along a smooth curve Z (codim r = n - 1, rkZ 0 = 1,
     rkZ j = 0 for j < 0 or j >= 2):
       rk CH^0 = 1,  rk CH^1 = 2,  rk CH^{n-1} = 1 + rkZ 1,  rk CH^n = 1
     (matching birational invariance of CH_0 = CH^n and placing the CH^1(Z) summand
     at codimension n - 1).
   - Blowup of P^2 at a point (r = 2, rkZ = [1, 0, ...]):
       rk CH^0 = 1,  rk CH^1 = 2,  rk CH^2 = 1,  total rank = 4.

Not formalized: finite generation of CH^d(X) over Z (Bloch-Kato / K-theory)
for arbitrary regular integral schemes X/Z of finite type.

Conventions: Chow ranks are modeled over Z and N.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_380207

/-- Fulton blowup Chow-rank formula for codimension-r center Z in X. -/
def rkBlowup (rkX rkZ : ℤ → ℤ) (r : ℕ) (q : ℤ) : ℤ :=
  rkX q + ∑ i ∈ Finset.Icc 1 (r - 1), rkZ (q - (i : ℤ))

theorem main : (∀ r : ℕ, Module.Finite ℤ (Fin r → ℤ) ∧ Module.finrank ℤ (Fin r → ℤ) = r ∧ (∀ (k : ℕ) (x : Fin r → ℤ), 1 ≤ k → k • x = 0 → x = 0)) ∧ (∀ (d r : ℕ) (rkX rkZ : ℤ → ℤ), 2 ≤ r → r ≤ d → (∀ t : ℤ, (t < 0 ∨ ((d - r : ℕ) : ℤ) < t) → rkZ t = 0) → (∑ q ∈ Finset.range (d + 1), rkBlowup rkX rkZ r (q : ℤ)) = (∑ q ∈ Finset.range (d + 1), rkX (q : ℤ)) + ((r : ℤ) - 1) * (∑ j ∈ Finset.range (d - r + 1), rkZ (j : ℤ))) ∧ (∀ (n : ℕ) (rkZ : ℤ → ℤ), 3 ≤ n → rkZ 0 = 1 → (∀ t : ℤ, (t < 0 ∨ 1 < t) → rkZ t = 0) → let rkPn : ℤ → ℤ := fun q => if 0 ≤ q ∧ q ≤ (n : ℤ) then 1 else 0; rkBlowup rkPn rkZ (n - 1) 0 = 1 ∧ rkBlowup rkPn rkZ (n - 1) 1 = 2 ∧ rkBlowup rkPn rkZ (n - 1) ((n : ℤ) - 1) = 1 + rkZ 1 ∧ rkBlowup rkPn rkZ (n - 1) (n : ℤ) = 1) ∧ (let rkP2 : ℤ → ℤ := fun q => if 0 ≤ q ∧ q ≤ 2 then 1 else 0; let rkPt : ℤ → ℤ := fun q => if q = 0 then 1 else 0; rkBlowup rkP2 rkPt 2 0 = 1 ∧ rkBlowup rkP2 rkPt 2 1 = 2 ∧ rkBlowup rkP2 rkPt 2 2 = 1 ∧ (∑ q ∈ Finset.range 3, rkBlowup rkP2 rkPt 2 (q : ℤ)) = 4) := by sorry

end OMA.S_mo_380207
