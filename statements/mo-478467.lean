import Mathlib

/-!
# Optimal Ate Pairing Bilinearity and Embedding Degree `12` Cyclotomic Criterion

Source: https://mathoverflow.net/questions/478467 (question body on optimal
Ate pairings over prime-order groups `G₁, G₂` with embedding degree `12`,
checking triple products `Miller(c, d) * Miller(a, b) * Miller(O, P) = 1` in
`𝔽_{p^{12}}ˣ`).

This statement formalizes two exact algebraic pillars:
1. **Bilinear pairing properties:** for any additive groups `G₁, G₂`,
   commutative group `M`, prime `r : ℕ`, and biadditive-to-multiplicative map
   `e : G₁ → G₂ → M` (`e (a + b) q = e a q * e b q`,
   `e p (q₁ + q₂) = e p q₁ * e p q₂`), if `r • p = 0` then `e p q ^ r = 1`,
   `e (m • p) (n • q) = e p q ^ (m * n)` for all `m n : ℕ`, and
   `e c d * e a b * e O P = 1 ↔ e O P = (e c d * e a b)⁻¹`.
2. **Embedding degree `12` cyclotomic divisibility:** for any integers `p, r : ℤ`
   with `Prime r`, the factorization
   `p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1)` holds, and
   whenever `r ∣ p ^ 12 - 1`, `¬ r ∣ p ^ 6 - 1`, and `¬ r ∣ p ^ 4 - 1`, we have
   `r ∣ Φ₁₂(p) = p ^ 4 - p ^ 2 + 1`.

What is not formalized: Miller's algorithm, twisted curves over `𝔽_{p²}`,
the optimal Ate pairing formula, or subexponential complexity of inversion.

Credit: @yhay81
-/

namespace OMA.S_mo_478467

theorem main : (∀ (G₁ G₂ M : Type) [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup M] (e : G₁ → G₂ → M), (∀ a b q, e (a + b) q = e a q * e b q) → (∀ p q₁ q₂, e p (q₁ + q₂) = e p q₁ * e p q₂) → (∀ q, e 0 q = 1) ∧ (∀ p, e p 0 = 1) ∧ (∀ (m n : ℕ) p q, e (m • p) (n • q) = e p q ^ (m * n)) ∧ (∀ (r : ℕ) p q, r • p = 0 → e p q ^ r = 1) ∧ (∀ c d a b O P, e c d * e a b * e O P = 1 ↔ e O P = (e c d * e a b)⁻¹)) ∧ (∀ p r : ℤ, Prime r → p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) ∧ (r ∣ p ^ 12 - 1 → ¬ r ∣ p ^ 6 - 1 → ¬ r ∣ p ^ 4 - 1 → r ∣ p ^ 4 - p ^ 2 + 1)) := by sorry

end OMA.S_mo_478467
