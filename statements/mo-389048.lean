import Mathlib

namespace OMA.S_mo_389048

/- Freyd obstruction for a family of arrows into a fixed object. If postcomposition tests distinguish every ordered pair by vanishing, any zero-preserving realization respecting composition misses a nonzero composite once the family is indexed by the double powerset of the underlying set. The motivic family itself is not constructed. -/

theorem main :
    ∀ (X I : Type) (Y : I → Type) (Z T : Type) (M : I → Type)
      (zero : ∀ i, M i) (z : Z) (f : ∀ i, Y i → X) (g : T → X → Z)
      (comp : ∀ i, T → M i) (H : ∀ i, M i → Y i → Z),
      (∀ i y, H i (zero i) y = z) →
      (∀ i t y, H i (comp i t) y = g t (f i y)) →
      (∀ i j, i ≠ j → ∃ t, comp i t = zero i ∧ comp j t ≠ zero j) →
      (∃ e : Set (Set X) → I, Function.Injective e) →
      ∃ i m, m ≠ zero i ∧ H i m = H i (zero i) := by
  sorry

end OMA.S_mo_389048
