import Mathlib

/-!
Source: https://mathoverflow.net/questions/275200
Credit: @Kay0k1

Peripheral criterion for ideal points with nonzero integral translation character.
In meridian-longitude coordinates, compute every primitive kernel slope when
the longitude has zero translation, and characterize absence of longitudinal
slopes across a family. This obstructs Seifert surfaces but does not infer a
single boundary component from slope or construct the tree actions.
-/

namespace OMA.S_mo_275200

theorem main :
  ∀ (I : Type) (m l : I → ℤ), (∀ i, m i ≠ 0 ∨ l i ≠ 0) →
    (∀ i, l i = 0 → ∀ a b : ℤ, IsCoprime a b →
      (a * m i + b * l i = 0 ↔ a = 0 ∧ IsUnit b)) ∧
    ((¬ ∃ i, ∃ a b : ℤ, IsCoprime a b ∧ a = 0 ∧ a*m i + b*l i = 0) ↔
      ∀ i, l i ≠ 0) := by
  sorry

end OMA.S_mo_275200
