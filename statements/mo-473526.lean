import Mathlib

/- In the thin analogue, presheaves are lower sets. Each lower set is the union of its principal lower sets, and any monotone map to a complete lattice extends uniquely to a map preserving indexed unions. This treats ordinary joins only and does not distinguish pseudo, lax or colax Cat-valued completions. -/
namespace OMA.S_mo_473526

theorem main : ∀ (P L : Type) [Preorder P] [CompleteLattice L] (f : P → L), Monotone f →
    ∃ F : Set P → L, (∀ x, F (Set.Iic x) = f x) ∧
      (∀ (ι : Type) (s : ι → Set P), F (⋃ i, s i) = ⨆ i, F (s i)) ∧
      ∀ H : Set P → L, (∀ x, H (Set.Iic x) = f x) →
        (∀ (ι : Type) (s : ι → Set P), H (⋃ i, s i) = ⨆ i, H (s i)) →
        ∀ S : Set P, IsLowerSet S → H S = F S := by
  sorry

end OMA.S_mo_473526
