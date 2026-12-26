import Mathlib

/- Ordinary cusp local model modulo the conductor. Lines in k[t]/(t²) are classified by finite slope or the boundary line. The units 1+ut act transitively on finite slopes and fix the boundary. This is a pointwise calculation only. -/
namespace OMA.S_mo_431181

theorem main : ∀ (k : Type) [Field k] (x y : k), (x,y) ≠ (0,0) →
    ((x = 0 ∧ y ≠ 0) ∨ ∃! a : k, y = a * x) ∧
    (∀ z : k, (∃ u : k, y + u * x = z) ↔ x ≠ 0 ∨ y = z) ∧
    (∀ u v : k, y + u * x = y + v * x ↔ x = 0 ∨ u = v) := by
  sorry

end OMA.S_mo_431181
