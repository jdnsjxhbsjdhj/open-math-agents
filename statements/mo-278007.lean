import Mathlib

namespace OMA.S_mo_278007

/- Componentwise smoothing criterion for a Kuranishi base in the Zariski topology. For a closed discriminant and a cover by preirreducible pieces, a single smooth parameter on each piece forces smooth parameters in every nonempty open set. Neither existence of those parameters for log terminal singularities nor the geometric hypotheses are proved. -/

theorem main : ∀ (B I : Type) [TopologicalSpace B] (D : Set B) (C : I → Set B),
    IsClosed D → (∀ x, ∃ i, x ∈ C i) → (∀ i, IsPreirreducible (C i)) →
    (∀ i, ∃ x ∈ C i, x ∉ D) →
    ∀ U : Set B, IsOpen U → U.Nonempty → ∃ x ∈ U, x ∉ D := by sorry

end OMA.S_mo_278007
