import Mathlib

/-!
# Subgroup Orbits and Commuting Product Factors in Shimura-Type Subgroups

Source: https://mathoverflow.net/questions/283676 (question body on orbits
`H(ℝ) · x ⊆ X` of a `ℚ`-subgroup `H ⊆ G` and factorizations `M^ad = H₁ × H₂`).

1. Orbit inclusion and stabilizer intersection: for any group `G` acting on `X`,
   subgroup `H ≤ G`, and point `x : X`:
   - `H · x ⊆ G · x`,
   - for every `h : H`, `(h : G) • x = x ↔ (h : G) ∈ MulAction.stabilizer G x`.
2. Direct-product factor subgroups: for any injective homomorphism
   `φ : M →* H₁ × H₂` (modeling a subgroup `M` with `M → M^ad = H₁ × H₂`),
   the inverse images `N₁ := ker (snd ∘ φ)` and `N₂ := ker (fst ∘ φ)` are normal
   subgroups of `M` that commute elementwise (`∀ a ∈ N₁, ∀ b ∈ N₂, a * b = b * a`)
   and intersect trivially (`N₁ ⊓ N₂ = ⊥`).

What is not formalized: Hermitian symmetric domain criteria for `H(ℝ) · x` or
Moonen's characterization of totally geodesic subvarieties of Shimura varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_283676

theorem main : (∀ (G X : Type) [Group G] [MulAction G X] (H : Subgroup G) (x : X), (∀ y ∈ MulAction.orbit H x, y ∈ MulAction.orbit G x) ∧ (∀ h : H, (h : G) • x = x ↔ (h : G) ∈ MulAction.stabilizer G x)) ∧ (∀ (M H₁ H₂ : Type) [Group M] [Group H₁] [Group H₂] (φ : M →* H₁ × H₂), Function.Injective φ → let N₁ : Subgroup M := ((MonoidHom.snd H₁ H₂).comp φ).ker; let N₂ : Subgroup M := ((MonoidHom.fst H₁ H₂).comp φ).ker; N₁.Normal ∧ N₂.Normal ∧ N₁ ⊓ N₂ = ⊥ ∧ (∀ a ∈ N₁, ∀ b ∈ N₂, a * b = b * a)) := by sorry

end OMA.S_mo_283676
