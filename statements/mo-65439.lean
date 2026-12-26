import Mathlib

/-!
# PEL-Type Shimura Varieties: Cohomology Ranks `C(2g, q)` and Conjugation Action

Source: https://mathoverflow.net/questions/65439 (question body on expressing
`R^q a_* ℚ_ℓ` for the universal abelian scheme `a : A → M` over a PEL-type
Shimura variety in terms of representations of `G^c`).

1. Exterior-power cohomology ranks for `R^q a_* ℚ_ℓ ≅ ⋀^q (R¹ a_* ℚ_ℓ)` of a
   `g`-dimensional abelian scheme (`rank R¹ = 2 * g`):
   - `(Finset.univ.powersetCard q : Finset (Finset (Fin (2 * g)))).card = Nat.choose (2 * g) q`,
   - Degree `0` and `2g` have rank `1`, degree `1` has rank `2 * g`,
   - Poincaré duality symmetry: `Nat.choose (2 * g) q = Nat.choose (2 * g) (2 * g - q)`
     for all `q ≤ 2 * g`.
2. Induced conjugation representation on `Module.End K V`: given any
   representation `ρ : G →* (V ≃ₗ[K] V)`, conjugation
   `(conj g f) v := ρ g (f (ρ g⁻¹ v))` defines a group homomorphism
   `G →* (Module.End K V ≃ₗ[K] Module.End K V)`.

What is not formalized: Milne's canonical-model construction of automorphic
vector bundles or the comparison isomorphism for `R^q a_* ℚ_ℓ` on PEL Shimura
varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_65439

theorem main : (∀ g q : ℕ, (Finset.powersetCard q (Finset.univ : Finset (Fin (2 * g)))).card = Nat.choose (2 * g) q ∧ Nat.choose (2 * g) 0 = 1 ∧ Nat.choose (2 * g) 1 = 2 * g ∧ Nat.choose (2 * g) (2 * g) = 1 ∧ (q ≤ 2 * g → Nat.choose (2 * g) q = Nat.choose (2 * g) (2 * g - q))) ∧ (∀ (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V] (ρ : G →* (V ≃ₗ[K] V)), ∃ γ : G →* (Module.End K V ≃ₗ[K] Module.End K V), ∀ g f v, γ g f v = ρ g (f (ρ g⁻¹ v))) := by sorry

end OMA.S_mo_65439
