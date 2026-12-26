import Mathlib

/-!
Source: https://mathoverflow.net/questions/147049
Credit: @Kay0k1

For the Bousfield minimality criterion, a deflationary monotone idempotent localization preserving nonzero subobjects of fixed classes has exactly the surviving global atoms as local atoms. The nonvanishing hypothesis is essential to the argument. No spectral realization or general localization theorem.
-/

namespace OMA.S_mo_147049

theorem main :
  ∀ {L : Type} [PartialOrder L] [OrderBot L] (loc : L → L),
    Monotone loc → (∀ x, loc x ≤ x) → (∀ x, loc (loc x) = loc x) →
    (∀ x y, loc x = x → y ≤ x → y ≠ ⊥ → loc y ≠ ⊥) →
    ∀ x, loc x = x → ( 
      (x ≠ ⊥ ∧ ∀ y, loc y = y → y < x → y = ⊥) ↔
      ∃ a, IsAtom a ∧ loc a = x ∧ x ≠ ⊥) := by
  sorry

end OMA.S_mo_147049
