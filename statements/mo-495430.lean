import Mathlib

/-!
# Stable analogues of topoi and closed symmetric monoidal structures

Source: https://mathoverflow.net/questions/495430

The post observes that a cartesian closed category with a zero object is trivial, that stable presentable categories are exactly the left exact
localizations of presheaves of spectra, says that such categories need not have a closed symmetric monoidal structure, and asks which of them do.
The theorem treats the additive 1-categorical shadow of the question: abelian groups replace spectra, Grothendieck abelian categories replace
stable presentable categories.

1. A cartesian closed category with a zero object is trivial.

2. Additive Giraud theorem: a category is Grothendieck abelian if and only if it is a left exact reflective localization of the category of modules over
a ring (additive presheaves on a category with one object).

3. Which localizations are closed symmetric monoidal: let E be closed symmetric monoidal and let L : E -> C be a localization with fully
faithful right adjoint i. Then C has a closed symmetric monoidal structure making L strong symmetric monoidal if and only if the
internal hom [d, i c] is local for all d in E and c in C.

4. For a ring R, the category of R-modules has a closed symmetric monoidal structure with unit R if and only if R is commutative.

5. The structure may fail to exist at all: for a division ring D, the category of D-modules has a closed monoidal structure (with any unit, symmetric or not)
if and only if D is commutative. So modules over the quaternions form a Grothendieck abelian category without any closed monoidal structure.
-/

open CategoryTheory Limits MonoidalCategory
open scoped Quaternion

namespace OMA.S_mo_495430

universe v u u'

/-- C is a left exact reflective localization of the category of modules over some ring. -/
def IsLexLocalizationOfModules (C : Type u) [Category.{v} C] : Prop :=
  ∃ (R : Type v) (_ : Ring R) (L : ModuleCat.{v} R ⥤ C) (i : C ⥤ ModuleCat.{v} R) (_ : L ⊣ i),
    i.Full ∧ i.Faithful ∧ PreservesFiniteLimits L

/-- C admits some monoidal structure which is closed (tensoring with every object has a right adjoint). -/
def HasClosedMonoidalStructure (C : Type u) [Category.{v} C] : Prop :=
  ∃ _ : MonoidalCategory C, Nonempty (MonoidalClosed C)

/-- C is Grothendieck abelian, for some choice of abelian structure. -/
def IsGrothendieck (C : Type u) [Category.{v} C] : Prop :=
  ∃ _ : Abelian C, IsGrothendieckAbelian.{v} C

theorem main :
    (∀ (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C] [HasZeroObject C] (X : C), IsZero X) ∧
    (∀ (C : Type u) [Category.{v} C], IsGrothendieck C ↔ IsLexLocalizationOfModules C) ∧
    (∀ (E : Type u) [Category.{v} E] [MonoidalCategory E] [SymmetricCategory E] [MonoidalClosed E] (C : Type u') [Category.{v} C]
        (L : E ⥤ C) (i : C ⥤ E) (adj : L ⊣ i) [i.Full] [i.Faithful],
      (∀ (d : E) (c : C), IsIso (adj.unit.app ((ihom d).obj (i.obj c)))) ↔
        ∃ (_ : MonoidalCategory C) (_ : SymmetricCategory C), Nonempty (MonoidalClosed C) ∧ Nonempty L.Braided) ∧
    (∀ (R : Type v) [Ring R],
      (∃ (_ : MonoidalCategory (ModuleCat.{v} R)) (_ : SymmetricCategory (ModuleCat.{v} R)),
        Nonempty (MonoidalClosed (ModuleCat.{v} R)) ∧ Nonempty (𝟙_ (ModuleCat.{v} R) ≅ ModuleCat.of R R)) ↔ ∀ x y : R, x * y = y * x) ∧
    (∀ (D : Type v) [DivisionRing D], HasClosedMonoidalStructure (ModuleCat.{v} D) ↔ ∀ x y : D, x * y = y * x) ∧
    (IsGrothendieck (ModuleCat.{0} ℍ[ℝ]) ∧ ¬ HasClosedMonoidalStructure (ModuleCat.{0} ℍ[ℝ])) := by
  sorry

end OMA.S_mo_495430
