import Mathlib

/-!
# Quadratic Height Pairings: Scaling, Parallelogram Law, and Torsion Kernel

Source: https://mathoverflow.net/questions/181150 (question body asking whether
the `p`-adic height of a non-torsion point on a CM abelian variety over a number
field at a prime of ordinary reduction is nonzero, generalizing Bertrand's
theorem for CM elliptic curves).

For any additive commutative group `A` (representing `A(K)`), any field `K` of
characteristic `0` (`CharZero K`, covering both `ℝ` and `ℚ_p`), and any
symmetric bi-additive pairing `B : A →+ A →+ K` with quadratic height
`h x := B x x`, this statement formalizes:
1. **Quadratic scaling and parallelogram law:** `h (n • x) = (n : K) ^ 2 * h x`
   for all `n : ℤ`, and `h (x + y) + h (x - y) = 2 * h x + 2 * h y`.
2. **Torsion lies in the radical:** if `n : ℕ` satisfies `0 < n` and `n • x = 0`,
   then `∀ y : A, B x y = 0` and `h x = 0`.
3. **Non-vanishing characterization:** if `h` has torsion kernel
   (`∀ x : A, h x = 0 → ∃ n : ℕ, 0 < n ∧ n • x = 0`), then every non-torsion
   point has `h x ≠ 0`, and for every non-torsion `x : A` and `m : ℤ`,
   `h (m • x) = 0 ↔ m = 0`.

What is not formalized: construction of the `p`-adic canonical height pairing on
abelian varieties or Bertrand's transcendence theorem for CM elliptic curves.

Credit: @yhay81
-/

namespace OMA.S_mo_181150

theorem main : ∀ (A K : Type) [AddCommGroup A] [Field K] [CharZero K] (B : A →+ A →+ K), (∀ x y : A, B x y = B y x) → (∀ (n : ℤ) (x : A), B (n • x) (n • x) = (n : K) ^ 2 * B x x) ∧ (∀ x y : A, B (x + y) (x + y) + B (x - y) (x - y) = 2 * B x x + 2 * B y y) ∧ (∀ (n : ℕ) (x : A), 0 < n → n • x = 0 → (∀ y : A, B x y = 0) ∧ B x x = 0) ∧ ((∀ x : A, B x x = 0 → ∃ n : ℕ, 0 < n ∧ n • x = 0) → ∀ x : A, (∀ n : ℕ, 0 < n → n • x ≠ 0) → B x x ≠ 0 ∧ ∀ m : ℤ, B (m • x) (m • x) = 0 ↔ m = 0) := by sorry

end OMA.S_mo_181150
