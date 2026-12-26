import Mathlib

/- Algebraic quotient and function-space isomorphism underlying L^2(G(Q)\G(A)^1) vs L^2(G(Q)\G(A)) in Arthur's trace formula.
Given a group G, a central subgroup A (modeling A_G(R)^0), a subgroup Gamma <= G (modeling G(Q)), and a homomorphism H : G ->* M (modeling the Harish-Chandra map) such that Gamma <= ker H (product formula) and H restricts to a bijection on A:
1. G splits as a direct product ker H x A.
2. The inclusion ker H -> G induces a bijection between right-coset spaces Gamma \ ker H and (Gamma * A) \ G.
3. Restriction to ker H induces a C-linear equivalence between A-invariant functions on Gamma \ G and all functions on Gamma \ ker H.
Does not formalize adelic Haar measure or the analytic spectral decomposition into cuspidal data L^2_chi. -/
namespace OMA.S_mo_425345

/-- Right-coset space Gamma \ G represented as the quotient by the left-action orbit relation. -/
def rightCosetSetoid {G : Type*} [Group G] (Γ : Subgroup G) : Setoid G where
  r x y := ∃ γ ∈ Γ, γ * x = y
  iseqv :=
    ⟨fun x => ⟨1, Γ.one_mem, one_mul x⟩,
     fun ⟨γ, hγ, h⟩ => ⟨γ⁻¹, Γ.inv_mem hγ, by rw [← h, inv_mul_cancel_left]⟩,
     fun ⟨γ₁, hγ₁, h₁⟩ ⟨γ₂, hγ₂, h₂⟩ =>
       ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, by rw [mul_assoc, h₁, h₂]⟩⟩

/-- Space of right-cosets Gamma \ G. -/
abbrev RightCosets {G : Type*} [Group G] (Γ : Subgroup G) : Type _ :=
  Quotient (rightCosetSetoid Γ)

/-- Functions on Gamma \ G that are invariant under right multiplication by a central subgroup A. -/
def aInvariantFunctions {G : Type*} [Group G] (Γ A : Subgroup G) : Submodule ℂ (RightCosets Γ → ℂ) where
  carrier := { f | ∀ (g : G) (a : A), f (Quotient.mk (rightCosetSetoid Γ) (g * a)) =
      f (Quotient.mk (rightCosetSetoid Γ) g) }
  add_mem' ha hb g a := by simp [ha g a, hb g a]
  zero_mem' _ _ := rfl
  smul_mem' c f hf g a := by simp [hf g a]

theorem main : ∀ {G M : Type*} [Group G] [CommGroup M]
    (Γ A : Subgroup G) (H : G →* M),
    A ≤ Subgroup.center G →
    Γ ≤ H.ker →
    Function.Bijective (H.comp A.subtype) →
    Nonempty (G ≃* H.ker × A) ∧
    Nonempty (RightCosets (Γ.subgroupOf H.ker) ≃ RightCosets (Γ ⊔ A)) ∧
    Nonempty ((aInvariantFunctions Γ A) ≃ₗ[ℂ] (RightCosets (Γ.subgroupOf H.ker) → ℂ)) := by
  sorry

end OMA.S_mo_425345
