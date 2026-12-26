import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.Etale.Basic
import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Subgroups of a group algebraic space

Source: https://mathoverflow.net/questions/135525 (mton, revision 2, CC BY-SA)
Credit: @PianothShaveck

The question asks for conditions, without proposing a criterion. We give an iff
on any one fixed scheme atlas of the ambient group, and a sufficient condition
in terms of equations on that atlas. No normality or deformation hypothesis.

We use the big étale site over the base and the étale-sheaf convention for
algebraic spaces (representable diagonal and a surjective étale scheme atlas).
The two tests of representability below spell out the fiber products against
schemes, using Yoneda. The group operations are natural in the test scheme.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_135525

universe u

variable {S : Scheme.{u}}

abbrev Points (G : (Over S)ᵒᵖ ⥤ GrpCat.{u}) := G ⋙ forget GrpCat

/-- The affine-local test for étaleness. The proof identifies this with
Mathlib's scheme predicate and the topology below with the big étale site. -/
def et : MorphismProperty Scheme.{u} :=
  affineLocally (fun {A B} _ _ f => @Algebra.Etale A B _ _ f.toAlgebra)

abbrev etSite := (Scheme.precoverage et.{u}).toGrothendieck

def Cover {X Y : Over S} (p : X ⟶ Y) : Prop :=
  et p.left ∧ AlgebraicGeometry.Surjective p.left

variable {G H : (Over S)ᵒᵖ ⥤ GrpCat.{u}}

/-- Any two schemes over the sheaf have a scheme as their fiber product. -/
def SchemeDiagonal (F : (Over S)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (X Y : Over S) (x : yoneda.obj X ⟶ F) (y : yoneda.obj Y ⟶ F),
    ∃ (B : Over S) (a : B ⟶ X) (b : B ⟶ Y),
      IsPullback (yoneda.map a) (yoneda.map b) x y

/-- All base changes of the chart to schemes are étale surjections of schemes. -/
def Atlas {F : (Over S)ᵒᵖ ⥤ Type u} {U : Over S} (p : yoneda.obj U ⟶ F) : Prop :=
  ∀ (T : Over S) (y : yoneda.obj T ⟶ F),
    ∃ (B : Over S) (a : B ⟶ U) (b : B ⟶ T),
      IsPullback (yoneda.map a) (yoneda.map b) p y ∧ Cover b

def GroupSpace (F : (Over S)ᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  Presheaf.IsSheaf (etSite.over S) (Points F) ∧
  SchemeDiagonal (Points F) ∧
  ∃ (U : Over S) (p : yoneda.obj U ⟶ Points F), Atlas p

/-- The section represented by a test map to U belongs to the subgroup. -/
def Belongs (i : Points H ⟶ Points G) {U : Over S} (p : yoneda.obj U ⟶ Points G)
    {T : Over S} (t : T ⟶ U) : Prop :=
  ∃ y : yoneda.obj T ⟶ Points H, y ≫ i = yoneda.map t ≫ p

/-- A single scheme map over U, tested using ordinary scheme pullbacks.
No fiber product with the unknown space H is assumed representable. -/
def ChartTest (i : Points H ⟶ Points G) {U : Over S} (p : yoneda.obj U ⟶ Points G) : Prop :=
  ∃ (V : Over S) (f : V ⟶ U), Belongs i p f ∧
    ∀ (T : Over S) (t : T ⟶ U), Belongs i p t →
      ∃ (Z : Over S) (a : Z ⟶ V) (b : Z ⟶ T), IsPullback a b f t ∧ Cover b

/-- Membership on U can be tested by equality of two maps to a scheme. -/
def ByEquations (i : Points H ⟶ Points G) {U : Over S} (p : yoneda.obj U ⟶ Points G) : Prop :=
  ∃ (W : Over S) (a b : U ⟶ W),
    ∀ (T : Over S) (t : T ⟶ U), Belongs i p t ↔ t ≫ a = t ≫ b

theorem main :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (G H : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u}) (j : H ⟶ G),
      let i := Functor.whiskerRight j (forget GrpCat)
      Mono i → GroupSpace G →
      Presheaf.IsSheaf (etSite.over (Spec (.of R))) (Points H) →
      ∀ (U : Over (Spec (.of R))) (p : yoneda.obj U ⟶ Points G), Atlas p →
        (GroupSpace H ↔ ChartTest i p) ∧ (ByEquations i p → GroupSpace H) := by
  sorry

end OMA.S_mo_135525
