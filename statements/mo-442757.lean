import Mathlib

/- Binary descent for sheaves of sections of a family of sets. Compatible sections on two arbitrary subsets extend uniquely over their union. This treats discrete fibers in a common ambient family and omits higher coherence. -/
namespace OMA.S_mo_442757

theorem main : ∀ (X : Type) (F : X → Type) (U V : Set X)
    (s : ∀ x, x ∈ U → F x) (t : ∀ x, x ∈ V → F x),
    (∀ x hu hv, s x hu = t x hv) ↔
    ∃! g : ∀ x, x ∈ U ∪ V → F x,
      (∀ x hu, g x (Or.inl hu) = s x hu) ∧ (∀ x hv, g x (Or.inr hv) = t x hv) := by
  sorry

end OMA.S_mo_442757
