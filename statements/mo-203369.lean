import Mathlib

/-!
# Inertia Invariants and Descended Residue-Galois Action on Vanishing Cycles

Source: https://mathoverflow.net/questions/203369 (question body on the stalk
`(RΨ ℚ̄_ℓ)_x` carrying a `Gal(η̄/η)`-action compatible with `Gal(s̄/s)`).

Model `Gal(η̄/η) → Gal(s̄/s)` by a surjective group homomorphism `π : Gη →* Gs`
with inertia subgroup `I := π.ker`, and a representation on a `K`-vector space
`M` by `σ : Gη →* (M ≃ₗ[K] M)`:
1. The inertia-fixed submodule `M^I := {m : M | ∀ g ∈ I, σ g m = m}` is
   `Gη`-stable (`∀ g : Gη, ∀ m ∈ M^I, σ g m ∈ M^I`, since `I ◁ Gη`).
2. `σ` descends uniquely to a residue-group representation
   `τ : Gs →* (M^I ≃ₗ[K] M^I)` satisfying `(τ (π g) m : M) = σ g (m : M)` for
   all `g : Gη` and `m : M^I`.

What is not formalized: derived categories of constructible `ℓ`-adic sheaves
`D^b_c(X_s ×_s η, ℚ̄_ℓ)` or the vanishing-cycles functor `RΨ`.

Credit: @yhay81
-/

namespace OMA.S_mo_203369

theorem main : ∀ (K Gη Gs M : Type) [Field K] [Group Gη] [Group Gs] [AddCommGroup M] [Module K M] (π : Gη →* Gs) (σ : Gη →* (M ≃ₗ[K] M)), Function.Surjective π → ∃ (MI : Submodule K M) (τ : Gs →* (↥MI ≃ₗ[K] ↥MI)), (∀ m : M, m ∈ MI ↔ ∀ g ∈ π.ker, σ g m = m) ∧ (∀ g : Gη, ∀ m ∈ MI, σ g m ∈ MI) ∧ (∀ g : Gη, ∀ m : ↥MI, (τ (π g) m : M) = σ g (m : M)) := by sorry

end OMA.S_mo_203369
