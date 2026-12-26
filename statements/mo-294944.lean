import Mathlib

/-!
# Extension-by-Zero Excision Sequence and Poincaré Duality Adjunction

Source: https://mathoverflow.net/questions/294944 (question body on the open
embeddings `i : U ↪ X`, `j : U ↪ Y`, morphism `f : X → Y` with `f ∘ i = j`,
the inclusion `j_! j^*(ℤ/ℓℤ) ↪ ℤ/ℓℤ`, and compatibility with Poincaré duality).

1. Discrete excision exact sequence over `ZMod ℓ`: for any type `Y` and
   decidable subset `U ⊆ Y`, the extension-by-zero map
   `j_! : (U → ZMod ℓ) →ₗ[ZMod ℓ] (Y → ZMod ℓ)` is injective, restriction to the
   complement `k^* : (Y → ZMod ℓ) →ₗ[ZMod ℓ] ({y : Y // y ∉ U} → ZMod ℓ)` is
   surjective, and `LinearMap.range j_! = LinearMap.ker k^*`.
2. Poincaré duality adjunction compatibility: given linear maps
   `f_star : HY →ₗ[R] HX`, `i_star : HX →ₗ[R] HU`, `j_star : HY →ₗ[R] HU` with
   `i_star ∘ f_star = j_star`, extension-by-zero `i_shriek : HcU →ₗ[R] HX`,
   `j_shriek : HcU →ₗ[R] HY` with `f_star ∘ j_shriek = i_shriek`, and pairings
   `pairX : HX →ₗ[R] HcX →ₗ[R] R`, `pairU : HU →ₗ[R] HcU →ₗ[R] R`,
   `push_i : HcU →ₗ[R] HcX` satisfying `pairX α (push_i β) = pairU (i_star α) β`:
   for every `α ∈ HY` and `β ∈ HcU`, `pairX (f_star α) (push_i β) = pairU (j_star α) β`,
   and for every `β, γ ∈ HcU`, `pairX (f_star (j_shriek β)) (push_i γ) = pairU (i_star (i_shriek β)) γ`.

What is not formalized: étale cohomology groups `H^n_{ét}(X̄, ℤ/ℓℤ)` or the
nondegeneracy of Poincaré duality for smooth varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_294944

theorem main : (∀ (ℓ : ℕ) (Y : Type) (U : Set Y) [DecidablePred (· ∈ U)], let jShriek : ({y : Y // y ∈ U} → ZMod ℓ) →ₗ[ZMod ℓ] (Y → ZMod ℓ) := { toFun := fun g y ↦ if hy : y ∈ U then g ⟨y, hy⟩ else 0, map_add' := fun f g ↦ funext fun y ↦ by by_cases hy : y ∈ U <;> simp [hy], map_smul' := fun c g ↦ funext fun y ↦ by by_cases hy : y ∈ U <;> simp [hy] }; let kStar : (Y → ZMod ℓ) →ₗ[ZMod ℓ] ({y : Y // y ∉ U} → ZMod ℓ) := { toFun := fun h y ↦ h y.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }; Function.Injective jShriek ∧ Function.Surjective kStar ∧ LinearMap.range jShriek = LinearMap.ker kStar) ∧ (∀ (R : Type) [CommRing R] (HX HY HU HcX HcU : Type) [AddCommGroup HX] [Module R HX] [AddCommGroup HY] [Module R HY] [AddCommGroup HU] [Module R HU] [AddCommGroup HcX] [Module R HcX] [AddCommGroup HcU] [Module R HcU] (fStar : HY →ₗ[R] HX) (iStar : HX →ₗ[R] HU) (jStar : HY →ₗ[R] HU) (iShriek : HcU →ₗ[R] HX) (jShriek : HcU →ₗ[R] HY) (pushI : HcU →ₗ[R] HcX) (pairX : HX →ₗ[R] HcX →ₗ[R] R) (pairU : HU →ₗ[R] HcU →ₗ[R] R), iStar.comp fStar = jStar → fStar.comp jShriek = iShriek → (∀ α β, pairX α (pushI β) = pairU (iStar α) β) → (∀ α β, pairX (fStar α) (pushI β) = pairU (jStar α) β) ∧ (∀ β γ, pairX (fStar (jShriek β)) (pushI γ) = pairU (iStar (iShriek β)) γ)) := by sorry

end OMA.S_mo_294944
