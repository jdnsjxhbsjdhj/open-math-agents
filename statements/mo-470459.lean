import Mathlib

/- Split localization step for adding a torus factor. Given the exact segment with injective restriction and a section of the boundary, every class splits uniquely into a restricted class and a boundary lift. The inputs model higher Chow groups in adjacent degrees. Geometric localization, the unit section and singular cone calculations are outside the result. -/
namespace OMA.S_mo_470459

theorem main : ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (δ : B →+ C) (s : C →+ B),
    Function.Injective i → (∀ b, δ b = 0 ↔ ∃ a, i a = b) →
    (∀ c, δ (s c) = c) →
    Function.Bijective (fun p : A × C => i p.1 + s p.2) := by
  sorry

end OMA.S_mo_470459
