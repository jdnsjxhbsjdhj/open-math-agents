import OMAStatements.S_mo_468445

open CategoryTheory AlgebraicGeometry

namespace OMA_Helpers

universe v w

abbrev indiscrete (α : Type) : Category.{v} α where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

theorem impossible {A B : Type} [Category.{v} A] [Category.{w} B]
    (e : A ≌ B) (a : A) (f : B → False) : False :=
  f (e.functor.obj a)

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468445.main) := by
  intro h
  obtain ⟨e⟩ := @h (Spec (CommRingCat.of ℤ)) Unit Empty
    (OMA_Helpers.indiscrete Unit) (OMA_Helpers.indiscrete Empty)
  exact @OMA_Helpers.impossible Unit Empty (OMA_Helpers.indiscrete Unit)
    (OMA_Helpers.indiscrete Empty) e () Empty.elim
