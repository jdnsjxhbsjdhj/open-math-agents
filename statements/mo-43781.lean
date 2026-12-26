import Mathlib

/- Uniqueness of continuous extensions in a cocompact model. A compact fundamental set bounds the twisted discrepancy, so a target in which every nonidentity element has conjugates escaping every compact set under the lattice forces equality. The escape hypothesis is explicit. No existence, nonuniform case or general superrigidity is proved. -/
namespace OMA.S_mo_43781

theorem main : ∀ (G H : Type) [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (Γ : Subgroup G)
    (K : Set G), IsCompact K → (∀ g : G, ∃ k ∈ K, ∃ γ ∈ Γ, g = k * γ) →
    ∀ f h : G →* H, Continuous f → Continuous h → (∀ γ ∈ Γ, f γ = h γ) →
    (∀ a : H, a ≠ 1 → ∀ C : Set H, IsCompact C →
      ∃ γ ∈ Γ, f γ * a * (f γ)⁻¹ ∉ C) → f = h := by
  sorry

end OMA.S_mo_43781
