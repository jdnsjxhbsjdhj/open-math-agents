import Mathlib

/-!
# When is the functor from mixed Tate motives to Nori mixed Tate motives an equivalence?

Source: https://mathoverflow.net/questions/272158

For a field k for which the vanishing conjecture of Beilinson and Soule holds, there is an exact fully faithful functor H
from the abelian category TM_k of mixed Tate motives to the category of Nori mixed Tate motives, sending Q(n) to 1(n).
The question asks when H is an equivalence, and (edit) whether H induces isomorphisms on Ext^1.

`main` shows that the two questions are the same. Let F be an exact fully faithful functor between (small) abelian
categories, T n a family of objects of the source, and assume that every object of the target is an iterated extension of
the objects F (T n), as is the case for Nori mixed Tate motives. Then F is injective on Ext^1, and F is an equivalence iff
it is bijective on all Ext^1 groups iff it is surjective on the groups Ext^1 (T n, X). If moreover every object of the
source is an iterated extension of the T n and Ext^2 (T n, T m) = 0, as is known over a number field, it is enough to test
surjectivity on Ext^1 (T n, T m). The two categories of motives are not constructed here.
-/

namespace OMA.S_mo_272158

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

/-- `Iterated T X`: the object `X` is obtained from a zero object by finitely many extensions, each of which has one of
the objects `T n` as quotient. -/
inductive Iterated {C : Type} [SmallCategory C] [Abelian C] (T : ℤ → C) : C → Prop
  | zero (X : C) (hX : IsZero X) : Iterated T X
  | ext (S : ShortComplex C) (hS : S.ShortExact) (n : ℤ) (e : S.X₃ ≅ T n) (h : Iterated T S.X₁) : Iterated T S.X₂

theorem main : ∀ (A B : Type) [SmallCategory A] [SmallCategory B] [Abelian A] [Abelian B]
    [HasExt.{0} A] [HasExt.{0} B] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Full] [F.Faithful] (T : ℤ → A)
    (_ : ∀ X : B, Iterated (fun n => F.obj (T n)) X),
    (∀ X Y : A, Function.Injective (F.mapExtAddHom X Y 1)) ∧
    (F.IsEquivalence ↔ ∀ X Y : A, Function.Bijective (F.mapExtAddHom X Y 1)) ∧
    (F.IsEquivalence ↔ ∀ (n : ℤ) (X : A), Function.Surjective (F.mapExtAddHom (T n) X 1)) ∧
    ((∀ X : A, Iterated T X) → (∀ n m : ℤ, Subsingleton (Ext (T n) (T m) 2)) →
      (F.IsEquivalence ↔ ∀ n m : ℤ, Function.Surjective (F.mapExtAddHom (T n) (T m) 1))) := by
  sorry

end OMA.S_mo_272158
