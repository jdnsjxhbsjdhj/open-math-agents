import Mathlib

/-!
# Splitting a Torsion Abelian Group into `p`-Primary and Prime-to-`p` Parts

Source: https://mathoverflow.net/questions/247624 (question body recalling
that for a smooth complete intersection `X` of dimension `≥ 3` over a
separably closed field of char `p`, the prime-to-`p` part of `Br(X)` is
trivial, and asking whether the `p`-part also vanishes).

This statement formalizes the exact torsion-group decomposition governing
`Br(X)`:
1. **Exact decomposition `a = a_p + a_{p'}`:** for any prime `p : ℕ` and
   additive commutative group `B`, if `a : B` has finite positive order
   dividing `n = p ^ k * m` with `Nat.Coprime p m` (`1 ≤ m`), then there exist
   `a_p, a_prime : B` such that `a = a_p + a_prime`, `p ^ k • a_p = 0`, and
   `m • a_prime = 0` (and in fact both `a_p, a_prime` are integer multiples of
   `a`!).
2. **Triviality criterion:** for any prime `p : ℕ` and torsion additive
   commutative group `B`, `B` is trivial (`∀ a : B, a = 0`) if and only if
   both its `p`-primary part (`∃ k, p ^ k • a = 0`) and its prime-to-`p` part
   (`∃ m, 1 ≤ m ∧ ¬ p ∣ m ∧ m • a = 0`) vanish.

What is not formalized: cohomological Brauer groups `Br(X) = H²_{ét}(X, 𝔾_m)`
or the vanishing of the `p`-part for smooth complete intersections of dim `≥ 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_247624

theorem main : ∀ (p : ℕ), Nat.Prime p → ∀ (B : Type) [AddCommGroup B], (∀ (a : B) (k m : ℕ), Nat.Coprime p m → (p ^ k * m) • a = 0 → ∃ a₁ a₂ : B, a = a₁ + a₂ ∧ p ^ k • a₁ = 0 ∧ m • a₂ = 0) ∧ ((∀ a : B, ∃ n : ℕ, 1 ≤ n ∧ n • a = 0) → ((∀ a : B, a = 0) ↔ (∀ a : B, (∃ k : ℕ, p ^ k • a = 0) → a = 0) ∧ (∀ a : B, (∃ m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ m • a = 0) → a = 0))) := by sorry

end OMA.S_mo_247624
