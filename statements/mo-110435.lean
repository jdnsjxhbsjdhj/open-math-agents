import Mathlib

/-!
# Summation of local systems is a two-sided adjoint of pull-back

Source: https://mathoverflow.net/questions/110435

The post suspects that the functor Sum_n of Freed, Hopkins, Lurie and Teleman is characterized
by an adjointness property: for a map f : X -> Y of classical backgrounds, pull-back of
C-valued local systems along f should have an adjoint, and Sum should be the push-forward
along X -> *. The statement proves this in the first categorical layer (n = 1): X and Y are
finite groupoids, a C-valued local system on X is a functor X -> C, and C is a K-linear
category with finite colimits over a field K of characteristic zero (for instance finite
dimensional vector spaces).

1. For every functor f : X -> Y of finite groupoids there is one functor S from local systems
   on X to local systems on Y which is both left adjoint and right adjoint to pull-back
   along f. Its value at y is the colimit of the local system over the homotopy fibre of f.
2. For Y a point: there is one functor Sum from local systems on X to C which is both left and
   right adjoint to the constant local system functor, and Sum A is at the same time a
   colimit and a limit of A.

Adjoints are unique up to unique isomorphism, so either property characterizes S and Sum, and
push-forward is compatible with composition of maps, since pull-back is.

Scope: this is the 1-categorical case, on objects and morphisms of local systems. The
(infinity, n)-category Fam_n(C), its symmetric monoidal structure, higher n, the action of Sum
on correspondences and the cobordism hypothesis are not formalized.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_110435

/-- Pull-back of C-valued local systems along f. -/
abbrev pull {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (f : X ⥤ Y)
    (C : Type 1) [Category.{0} C] : (Y ⥤ C) ⥤ (X ⥤ C) :=
  (Functor.whiskeringLeft X Y C).obj f

theorem main : ∀ (K : Type) [Field K] [CharZero K] (C : Type 1) [Category.{0} C]
    [Preadditive C] [Linear K C] [HasFiniteColimits C] (X : Type) [Groupoid.{0} X] [Finite X]
    [∀ a b : X, Finite (a ⟶ b)],
    (∀ (Y : Type) [Groupoid.{0} Y] [Finite Y] [∀ a b : Y, Finite (a ⟶ b)] (f : X ⥤ Y),
      ∃ S : (X ⥤ C) ⥤ (Y ⥤ C),
        Nonempty (S ⊣ pull f C) ∧ Nonempty (pull f C ⊣ S) ∧
        ∀ (A : X ⥤ C) (y : Y), ∃ c : Cocone (CostructuredArrow.proj f y ⋙ A),
          Nonempty (IsColimit c) ∧ c.pt = (S.obj A).obj y) ∧
    (∃ Sum : (X ⥤ C) ⥤ C,
      Nonempty (Sum ⊣ Functor.const X) ∧ Nonempty (Functor.const X ⊣ Sum) ∧
      ∀ A : X ⥤ C,
        (∃ c : Cocone A, Nonempty (IsColimit c) ∧ c.pt = Sum.obj A) ∧
        (∃ c : Cone A, Nonempty (IsLimit c) ∧ c.pt = Sum.obj A)) := by
  sorry

end OMA.S_mo_110435
