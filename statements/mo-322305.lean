import Mathlib

/-!
# Rigidity of Hodge Numbers from Upper Semicontinuity and Constant Betti Sums

Source: https://mathoverflow.net/questions/322305 (question body and comment
noting that for Kähler manifolds, Hodge numbers `h^{p,q}(M_t)` are constant
under small deformations over the unit disk).

This statement formalizes the Kodaira–Spencer rigidity mechanism:
1. Upper semicontinuity + constant Betti sum: if `h : D → ℕ → ℕ → ℕ` satisfies
   `h t p q ≤ h t₀ p q` for all `p + q = k` (upper semicontinuity at `t₀`) and
   `∑ p ∈ Finset.range (k + 1), h t p (k - p) = ∑ p ∈ Finset.range (k + 1), h t₀ p (k - p)`
   (constant Betti number `b_k` from Frölicher degeneration at `E₁`), then
   `h t p (k - p) = h t₀ p (k - p)` for all `p ≤ k`!
2. Global constancy: on any connected topological space `D`, if for every
   `(p, q)` the function `t ↦ h t p q` is locally constant, then
   `h t p q = h t₀ p q` for all `t, t₀ : D` and all `p, q : ℕ`.

What is not formalized: Kodaira–Spencer deformation theory of complex
manifolds, upper semicontinuity of coherent sheaf cohomology, or Kähler metrics.

Credit: @yhay81
-/

namespace OMA.S_mo_322305

theorem main : (∀ (D : Type) (t t₀ : D) (k : ℕ) (h : D → ℕ → ℕ → ℕ), (∀ p ≤ k, h t p (k - p) ≤ h t₀ p (k - p)) → (∑ p ∈ Finset.range (k + 1), h t p (k - p)) = (∑ p ∈ Finset.range (k + 1), h t₀ p (k - p)) → ∀ p ≤ k, h t p (k - p) = h t₀ p (k - p)) ∧ (∀ (D : Type) [TopologicalSpace D] [ConnectedSpace D] (h : D → ℕ → ℕ → ℕ), (∀ p q : ℕ, IsLocallyConstant (fun t : D ↦ h t p q)) → ∀ (t t₀ : D) (p q : ℕ), h t p q = h t₀ p q) := by sorry

end OMA.S_mo_322305
