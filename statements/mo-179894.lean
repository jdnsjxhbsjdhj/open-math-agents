import Mathlib

/- Toric Gorenstein lattice criterion for the degree d Veronese monoid in dimension two. Its strictly positive points form a single translate exactly for d dividing two. The ring criterion and the Vinberg case are outside scope. -/
namespace OMA.S_mo_179894

def cone (d x y : ℕ) : Prop := d ∣ x + y

theorem main : ∀ d : ℕ, 0 < d →
    ((∃ a b : ℕ, ∀ x y : ℕ, (0 < x ∧ 0 < y ∧ cone d x y) ↔
      ∃ i j : ℕ, cone d i j ∧ x = a + i ∧ y = b + j) ↔ d ∣ 2) := by
  sorry

end OMA.S_mo_179894
