import Mathlib

/-!
# Kummer Root-Adjunction Valuation Scaling and Frobenius Surjectivity Mod `p`

Source: https://mathoverflow.net/questions/515410 (question body on Faltings's
almost purity theorem using the Kummer tower
`R_{i,m} = 𝒪_K[π_K^{1/p^m}, t_i^{±1/p^m}]`).

This statement formalizes three exact algebraic pillars of the Kummer tower:
1. **Valuation scaling in `p^m`-th root towers:** for any prime `p : ℕ`
   (`2 ≤ p`), additive valuation `v : ℕ → ℚ` with `v 0 = 1`, and compatible
   root tower relation `∀ m : ℕ, (p : ℚ) * v (m + 1) = v m`, we have
   `v m = 1 / (p : ℚ) ^ m` for every `m : ℕ` (so the ramification value group
   contains `p^{-m} ℤ` and shrinks toward `0`).
2. **Tower power compatibility:** in any commutative monoid `M`, if
   `x : ℕ → M` satisfies `x 0 = π` and `∀ m : ℕ, x (m + 1) ^ p = x m`, then
   `x m ^ (p ^ m) = π` for every `m : ℕ`.
3. **Frobenius congruence mod `p` (surjectivity on `R / p R`):** for any
   prime `p : ℕ`, `m : ℕ`, and commutative ring `R`, in `ZMod p`-characteristic
   `(a + b) ^ (p ^ m) = a ^ (p ^ m) + b ^ (p ^ m)` (hence in `R` with
   `CharP R p`, the `m`-fold Frobenius is a ring endomorphism); and in `ℤ`,
   `(a + b) ^ p ≡ a ^ p + b ^ p [ZMOD p]` for all `a b : ℤ`.

What is not formalized: Faltings's almost purity theorem, almost étale
extensions `S_∞ / T_∞`, or the Hodge–Tate decomposition of `H¹(E_{K̄}, ℚ_p)`.

Credit: @yhay81
-/

namespace OMA.S_mo_515410

theorem main : (∀ (p : ℕ), 2 ≤ p → ∀ (v : ℕ → ℚ), v 0 = 1 → (∀ m : ℕ, (p : ℚ) * v (m + 1) = v m) → ∀ m : ℕ, v m = 1 / (p : ℚ) ^ m) ∧ (∀ (M : Type) [CommMonoid M] (p : ℕ) (π : M) (x : ℕ → M), x 0 = π → (∀ m : ℕ, x (m + 1) ^ p = x m) → ∀ m : ℕ, x m ^ (p ^ m) = π) ∧ (∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p] (a b : R) (m : ℕ), (a + b) ^ (p ^ m) = a ^ (p ^ m) + b ^ (p ^ m)) ∧ (∀ (p : ℕ), Nat.Prime p → ∀ a b : ℤ, (p : ℤ) ∣ (a + b) ^ p - a ^ p - b ^ p) := by sorry

end OMA.S_mo_515410
