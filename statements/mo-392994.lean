import Mathlib

/-!
# Factoring `n = p q²`: Cube-Root Factor Bound and Stage-1 GCD Splitting

Source: https://mathoverflow.net/questions/392994 (question body on factoring
integers `n = p q²` using the elliptic curve method, reaching the identity
modulo `p` after multiplying by `M = ∏ r^{⌊log_r n⌋}` for primes `r ≤ B₁`).

This statement formalizes three exact arithmetic facts:
1. **Cube-root small factor bound:** for distinct primes `p, q : ℕ` with
   `n = p * q ^ 2`, we have `1 < p`, `p < n`, `1 < q`, `q < n`, and
   `(min p q) ^ 3 ≤ n`.
2. **Stage-1 smooth-order annihilation:** in any finite group `G` (modeling
   `E(𝔽_p)`), if `orderOf P ∣ M` then `P ^ M = 1`; moreover, for any prime-power
   factorization `M = ∏ r ∈ S, r ^ e r`, if every prime power `r ^ v_r(orderOf P)`
   divides `r ^ e r` then `orderOf P ∣ M` (in particular, if `r ^ e r ≥ orderOf P`
   for all primes `r ∣ orderOf P`, i.e., `orderOf P` is `B₁`-powersmooth).
3. **GCD splitting of `n = p q²`:** for distinct primes `p, q : ℕ` and
   `n = p * q ^ 2`, if `p ∣ a` and `¬ q ∣ a` then `Nat.gcd a n = p`; and if
   `p ∣ a`, `q ∣ a`, and `¬ q ^ 2 ∣ a` then `Nat.gcd a n = p * q` with
   `n / Nat.gcd a n = q`.

What is not formalized: runtime `O(B₁ + √U)` of ECM/Pollard-rho Stage 2,
elliptic curves over `ℤ/nℤ`, or birthday-paradox collision probabilities.

Credit: @yhay81
-/

namespace OMA.S_mo_392994

theorem main : (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q → let n := p * q ^ 2; 1 < p ∧ p < n ∧ 1 < q ∧ q < n ∧ min p q ^ 3 ≤ n) ∧ (∀ (G : Type) [Group G] (P : G) (M : ℕ), (orderOf P ∣ M → P ^ M = 1) ∧ (∀ (S : Finset ℕ), (∀ r ∈ S, Nat.Prime r) → (∀ r : ℕ, Nat.Prime r → r ∣ orderOf P → r ∈ S) → (∀ r ∈ S, r ^ padicValNat r (orderOf P) ∣ M) → 0 < orderOf P → orderOf P ∣ M)) ∧ (∀ (p q a : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q → (p ∣ a → ¬ q ∣ a → Nat.gcd a (p * q ^ 2) = p) ∧ (p ∣ a → q ∣ a → ¬ q ^ 2 ∣ a → Nat.gcd a (p * q ^ 2) = p * q ∧ (p * q ^ 2) / Nat.gcd a (p * q ^ 2) = q)) := by sorry

end OMA.S_mo_392994
