import Mathlib

/-!
# Multiplicative Order Growth `ord_{p^n}(q) → ∞` and Bounded `q`-Valuation

Source: https://mathoverflow.net/questions/310235 (question body citing
Washington's 1978 theorem that for distinct primes `q ≠ p`, the `q`-adic
valuation of the class number of the `n`-th layer `ℚ_n` of the cyclotomic
`ℤ_p`-extension is bounded independently of `n`).

This statement formalizes two exact arithmetic pillars:
1. **Unbounded growth of `orderOf (q : ZMod (p ^ n))`:** for any distinct
   primes `p ≠ q`, for every `m ≥ 1` and `n : ℕ`, if `q ^ m ≡ 1 [MOD p ^ n]`,
   then `p ^ n ≤ q ^ m` (and in fact `p ^ n ≤ q ^ m - 1`), and hence
   `∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ orderOf (q : ZMod (p ^ n))`!
2. **Bounded `q`-primary part:** for any prime `q`, sequence `h : ℕ → ℕ` with
   `∀ n, 1 ≤ h n`, and constant `B : ℕ`, if `∀ n, padicValNat q (h n) ≤ B`,
   then for every `n : ℕ`, `q ^ padicValNat q (h n) ∣ h n`,
   `q ^ padicValNat q (h n) ≤ q ^ B`, and `¬ q ^ (B + 1) ∣ h n`.

What is not formalized: class groups of cyclotomic `ℤ_p`-extensions,
Washington's theorem, or Selmer-group analogues.

Credit: @yhay81
-/

namespace OMA.S_mo_310235

theorem main : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q → (∀ m n : ℕ, 1 ≤ m → q ^ m ≡ 1 [MOD p ^ n] → p ^ n ≤ q ^ m - 1) ∧ (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ orderOf (q : ZMod (p ^ n)))) ∧ (∀ (q B : ℕ) (h : ℕ → ℕ), Nat.Prime q → (∀ n, 1 ≤ h n) → (∀ n, padicValNat q (h n) ≤ B) → ∀ n : ℕ, q ^ padicValNat q (h n) ∣ h n ∧ q ^ padicValNat q (h n) ≤ q ^ B ∧ ¬ q ^ (B + 1) ∣ h n) := by sorry

end OMA.S_mo_310235
