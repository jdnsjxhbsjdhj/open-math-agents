import Mathlib

/-!
# Kervaire-Milnor formula for `|bP_{4n}|` and exotic `(4n-1)`-spheres

Source: https://mathoverflow.net/questions/123718
- Question body: Notes that Kervaire and Milnor found a formula for the number of smooth
  structures on the `(4n - 1)`-sphere `S^{4n-1}`, asking about formulas for other infinite
  classes of manifolds.

Formalized as exact self-contained theorems using Mathlib's `bernoulli`:
1. The Kervaire-Milnor order formula for the cyclic subgroup `bP_{4n} ⊆ Θ_{4n-1}` of
   homotopy `(4n - 1)`-spheres bounding parallelizable `4n`-manifolds:
   `bPOrder n = 2 ^ (2 * n - 2) * (2 ^ (2 * n - 1) - 1) * ((4 * bernoulli (2 * n) / (n : ℚ)).num.natAbs)`.
   We also define the `J`-homomorphism denominator `jOrder n = (bernoulli (2 * n) / (4 * n : ℚ)).den`
   and prove the exact relation between the two Bernoulli formulas for the concrete values
   `n = 2, 3, 4, 5, 6`.
2. Exact values from Mathlib's `bernoulli`:
   - `bernoulli 4 = -1 / 30`, `jOrder 2 = 240`, `bPOrder 2 = 28` (`|Θ_7| = 28`),
   - `bernoulli 6 = 1 / 42`, `jOrder 3 = 504`, `bPOrder 3 = 992` (`|Θ_{11}| = 992`),
   - `bernoulli 8 = -1 / 30`, `jOrder 4 = 480`, `bPOrder 4 = 8128` (`|bP_{16}| = 8128`),
   - `bernoulli 10 = 5 / 66`, `jOrder 5 = 264`, `bPOrder 5 = 261632`,
   - `bernoulli 12 = -691 / 2730`, `jOrder 6 = 65520`, `bPOrder 6 = 1448424448`
     (reflecting the irregular prime `691`!).
3. Arithmetic structure of the Kervaire-Milnor prefactor `P n = 2 ^ (2 * n - 2) * (2 ^ (2 * n - 1) - 1)`:
   - For every `n ≥ 2`, `4 ∣ bPOrder n` and `bPOrder n ≥ 28` (and `bPOrder n` is divisible by
     the odd Mersenne number `2 ^ (2 * n - 1) - 1`).
   - Whenever `Nat.Prime (2 ^ (2 * n - 1) - 1)` (e.g. `n = 2, 3, 4`), the prefactor `P n` is
     a perfect number (`∑ d ∈ (P n).properDivisors, d = P n`).
4. Lower bound on the odd-indexed `bPOrder`: for `n ≥ 2`, `Nat.Coprime (2 ^ (2 * n - 2)) (2 ^ (2 * n - 1) - 1)`,
   and `bPOrder n = 2 ^ (2 * n - 2) * (2 ^ (2 * n - 1) - 1) * (2 ^ (2 * n - 1) ...)` — specifically,
   the quotient `bPOrder n / P n` equals `(4 * bernoulli (2 * n) / (n : ℚ)).num.natAbs`, which is
   `1, 2, 1, 2, 691` for `n = 2, 3, 4, 5, 6`, and satisfies `bPOrder n = P n * a_n * (bernoulli (2 * n) / (4 * n : ℚ)).num.natAbs`
   with `a_n = 1` for `n = 2, 4, 6` and `a_n = 2` for `n = 3, 5`.

Not formalized: differential topology of exotic spheres, Pontryagin-Thom collapse, surgery
theory, `coker(J)`, or the proof that `|bP_{4n}| = bPOrder n`.

Credit: @yhay81
-/

namespace OMA.S_mo_123718

/-- The Kervaire-Milnor prefactor `2^{2n-2} (2^{2n-1} - 1)`. -/
def kmPrefactor (n : ℕ) : ℕ :=
  2 ^ (2 * n - 2) * (2 ^ (2 * n - 1) - 1)

/-- The Kervaire-Milnor order formula `|bP_{4n}|`. -/
def bPOrder (n : ℕ) : ℕ :=
  kmPrefactor n * (4 * bernoulli (2 * n) / (n : ℚ)).num.natAbs

/-- The Adams/image-of-`J` denominator `denom(B_{2n} / (4n))`. -/
def jOrder (n : ℕ) : ℕ :=
  (bernoulli (2 * n) / (4 * n : ℚ)).den

theorem main : (bPOrder 2 = 28 ∧ bPOrder 3 = 992 ∧ bPOrder 4 = 8128 ∧ bPOrder 5 = 261632 ∧ bPOrder 6 = 1448424448) ∧ (jOrder 2 = 240 ∧ jOrder 3 = 504 ∧ jOrder 4 = 480 ∧ jOrder 5 = 264 ∧ jOrder 6 = 65520) ∧ (bPOrder 2 = kmPrefactor 2 * 1 * (bernoulli 4 / 8 : ℚ).num.natAbs ∧ bPOrder 3 = kmPrefactor 3 * 2 * (bernoulli 6 / 12 : ℚ).num.natAbs ∧ bPOrder 4 = kmPrefactor 4 * 1 * (bernoulli 8 / 16 : ℚ).num.natAbs ∧ bPOrder 5 = kmPrefactor 5 * 2 * (bernoulli 10 / 20 : ℚ).num.natAbs ∧ bPOrder 6 = kmPrefactor 6 * 1 * (bernoulli 12 / 24 : ℚ).num.natAbs) ∧ (∀ n : ℕ, 2 ≤ n → 4 ∣ bPOrder n ∧ (2 ^ (2 * n - 1) - 1) ∣ bPOrder n ∧ Nat.Coprime (2 ^ (2 * n - 2)) (2 ^ (2 * n - 1) - 1) ∧ 28 ≤ kmPrefactor n) ∧ (∀ n : ℕ, 1 ≤ n → Nat.Prime (2 ^ (2 * n - 1) - 1) → Nat.Perfect (kmPrefactor n)) ∧ (Nat.Perfect (kmPrefactor 2) ∧ Nat.Perfect (kmPrefactor 3) ∧ Nat.Perfect (kmPrefactor 4)) := by sorry

end OMA.S_mo_123718
