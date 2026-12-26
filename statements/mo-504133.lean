import Mathlib

universe u

namespace OMA.S_mo_504133

open CategoryTheory PreGaloisCategory

variable (C : Type u) [Category.{u} C] [GaloisCategory C]

/- A point of the Galois category is a fibre functor (for finite etale covers of S this is what a
geometric point gives). Morphisms are isomorphisms of fibre functors, the etale paths. -/
structure Point where
  fib : C ⥤ FintypeCat.{u}
  isFib : FiberFunctor fib

instance : Category (Point C) where
  Hom P Q := P.fib ≅ Q.fib
  id P := Iso.refl P.fib
  comp f g := f ≪≫ g

/- The functor sending a cover X to the family of its fibres with the path action. -/
def ev : C ⥤ (Point C ⥤ FintypeCat.{u}) where
  obj X :=
    { obj := fun P => P.fib.obj X
      map := fun {_ _} e => e.hom.app X
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map f :=
    { app := fun P => P.fib.map f
      naturality := fun _ _ e => (e.hom.naturality f).symm }
  map_id X := by
    ext P x
    simp
  map_comp f g := by
    ext P x
    simp

/- Continuity: at every point, every element has an open stabiliser in the profinite group. -/
def IsCont (V : Point C ⥤ FintypeCat.{u}) : Prop :=
  ∀ (P : Point C) (x : V.obj P),
    IsOpen {σ : Aut P.fib | V.map (show P ⟶ P from σ) x = x}

/- Theorem A for the fundamental groupoid. The groupoid is connected, and covers are equivalent to
continuous finite representations of the whole groupoid. -/
theorem main :
    (∀ P Q : Point C, Nonempty (P ⟶ Q)) ∧
    (ev C).Faithful ∧ (ev C).Full ∧
    (∀ X : C, IsCont C ((ev C).obj X)) ∧
    (∀ V : Point C ⥤ FintypeCat.{u}, IsCont C V → ∃ X : C, Nonempty ((ev C).obj X ≅ V)) := by
  sorry

end OMA.S_mo_504133
