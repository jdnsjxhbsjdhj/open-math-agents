import Mathlib

namespace OMA.S_mo_95236

/- Diagonal kernel calculation for the classifying stack BG of a finite group in the ordinary representation model. Tensoring with functions on G and taking diagonal left invariants gives equivariant functions G → V. Evaluation at the identity is a linear equivalence intertwining right translation with the original action. The kernel is expressed in function coordinates. General derived transforms and the literature survey are outside the result. -/

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

def sections (ρ : G →* Module.End K V) : Submodule K (G → V) where
  carrier := {f | ∀ g h, f (g * h) = ρ g (f h)}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro f k hf hk g h
    simp only [Pi.add_apply, hf g h, hk g h, map_add]
  smul_mem' := by
    intro c f hf g h
    simp only [Pi.smul_apply, hf g h, map_smul]

def translate (ρ : G →* Module.End K V) (g : G) (f : sections ρ) : sections ρ :=
  ⟨fun h => f.val (h * g), fun a b => by
    simp only [mul_assoc]
    exact f.property a (b * g)⟩

theorem main : ∀ (G K V : Type) [Group G] [Finite G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V),
    ∃ E : sections ρ ≃ₗ[K] V, (∀ f, E f = f.val 1) ∧
      ∀ g f, E (translate ρ g f) = ρ g (E f) := by
  sorry

end OMA.S_mo_95236
