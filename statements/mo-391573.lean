import Mathlib

/- Discrete enrichment case of the mapping space comparison. In the ordinary nerve a simplex in the endpoint fiber is a commutative grid with identity horizontal edges. Evaluation gives a bijection with the hom set in every degree, compatible with arbitrary ordinal reindexing. No comparison for general Kan enriched categories is claimed. -/
namespace OMA.S_mo_391573

open CategoryTheory

def Grid {C : Type} [Category.{0} C] (x y : C) (n : ℕ) :=
  {u : Fin (n+1) → (x ⟶ y) // ∀ i j, i ≤ j → 𝟙 x ≫ u j = u i ≫ 𝟙 y}

theorem main : ∀ (C : Type) [Category.{0} C] (x y : C) (n : ℕ),
    Function.Bijective (fun g : Grid x y n => g.val 0) ∧
    ∀ (m : ℕ) (f : Fin (m+1) →o Fin (n+1)) (g : Grid x y n),
      g.val (f 0) = g.val 0 := by
  sorry

end OMA.S_mo_391573
