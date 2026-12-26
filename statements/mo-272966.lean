import Mathlib

/-!
# `ℂ^*`-Fixed Higgs Bundles: Eigenvalue Vanishing, Weight Grading, and Nilpotency

Source: https://mathoverflow.net/questions/272966 (question body on `ℂ^*`-fixed
semistable Higgs bundles `(E, θ)` and variations of (mixed) Hodge structures).

Linear-algebraic core of a `ℂ^*`-fixed Higgs field `g ∘ θ ∘ g⁻¹ = t • θ` on a
finite-dimensional vector space `E` over a field `K` (where `t : K` is nonzero
and not a root of unity, i.e. `∀ m ≥ 1, t ^ m ≠ 1`):
1. Eigenvalue vanishing: `θ` has NO nonzero eigenvalue (`θ v = λ • v ∧ v ≠ 0 → λ = 0`).
2. Hodge weight grading: if `E` has weight spaces `E_p := ker(g - t^p • id)`
   (`p : ℤ`), then `g ∘ θ = t • (θ ∘ g)` forces `θ` to shift weight by `+1`:
   `v ∈ E_p → θ v ∈ E_{p + 1}`.
3. Bounded-weight nilpotency: if `E` is spanned by weight spaces in `[a, b]`
   (`a ≤ b : ℤ`), i.e. `∀ v ∈ E, v ∈ ⨆ p ∈ Finset.Icc a b, E_p`, then
   `θ ^ (b - a + 1).toNat = 0`.

What is not formalized: Simpson's correspondence, polystability vs. semistability
of Higgs bundles, or variations of mixed Hodge structures on quasiprojective
varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_272966

theorem main : ∀ (K : Type) [Field K] (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (g : E ≃ₗ[K] E) (θ : E →ₗ[K] E) (t : K), t ≠ 0 → (∀ m : ℕ, 1 ≤ m → t ^ m ≠ 1) → (∀ v : E, g (θ v) = t • θ (g v)) → (∀ (lam : K) (v : E), v ≠ 0 → θ v = lam • v → lam = 0) ∧ (∀ (p : ℤ) (v : E), g v = t ^ p • v → g (θ v) = t ^ (p + 1) • θ v) ∧ (∀ (a b : ℤ), a ≤ b → (∀ v : E, v ∈ ⨆ p ∈ Finset.Icc a b, LinearMap.ker (g.toLinearMap - t ^ p • LinearMap.id)) → θ ^ (b - a + 1).toNat = 0) := by sorry

end OMA.S_mo_272966
