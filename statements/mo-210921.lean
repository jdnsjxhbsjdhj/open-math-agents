import Mathlib

/-!
# Discrete Logarithm Uniqueness and Iterated-Power Periodicity in Cyclic Groups

Source: https://mathoverflow.net/questions/210921 (question body on the Strong
Discrete Log problem given `g, g^r, g^(r^2), ...` in a cyclic group `𝒢`).

For any finite group `G` and element `g : G`:
1. Discrete logarithm uniqueness modulo `orderOf g`: for all `r₁, r₂ : ℕ`,
   `g ^ r₁ = g ^ r₂ ↔ r₁ % orderOf g = r₂ % orderOf g`.
2. Periodicity of the Strong Discrete Log sequence `i ↦ g ^ (r ^ i)`:
   if `r ^ k % orderOf g = 1` (`k ≥ 1`), then `g ^ (r ^ (i + k)) = g ^ (r ^ i)`
   for every `i : ℕ`, and in particular `g ^ (r ^ k) = g`.
3. Every `r : ℕ` coprime to `orderOf g` satisfies
   `g ^ (r ^ Nat.totient (orderOf g)) = g`.

What is not formalized: complexity-theoretic separation between the Discrete Log
problem and the Strong Discrete Log problem.

Credit: @yhay81
-/

namespace OMA.S_mo_210921

theorem main : ∀ (G : Type) [Group G] (g : G), (∀ r₁ r₂ : ℕ, g ^ r₁ = g ^ r₂ ↔ r₁ % orderOf g = r₂ % orderOf g) ∧ (∀ (r k : ℕ), r ^ k % orderOf g = 1 → ∀ i : ℕ, g ^ (r ^ (i + k)) = g ^ (r ^ i)) ∧ (∀ r : ℕ, 0 < orderOf g → r.Coprime (orderOf g) → g ^ (r ^ Nat.totient (orderOf g)) = g) := by sorry

end OMA.S_mo_210921
