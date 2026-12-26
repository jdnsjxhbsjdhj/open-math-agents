import Mathlib

open CategoryTheory

namespace OMA.S_mo_353546

theorem main : ∀ (G : Type) [Group G],
    ((∃ μ : SingleObj G × SingleObj G ⥤ SingleObj G, ∃ a b : G, ∀ g : G,
        μ.map ((g, 1) : (SingleObj.star G, SingleObj.star G) ⟶ (SingleObj.star G, SingleObj.star G)) = (a * g * a⁻¹ : G) ∧
        μ.map ((1, g) : (SingleObj.star G, SingleObj.star G) ⟶ (SingleObj.star G, SingleObj.star G)) = (b * g * b⁻¹ : G))
      ↔ ∀ x y : G, x * y = y * x) ∧
    (∃ m : Discrete G × Discrete G ⥤ Discrete G, ∀ g h : G, m.obj (⟨g⟩, ⟨h⟩) = ⟨g * h⟩) := by
  sorry

end OMA.S_mo_353546
