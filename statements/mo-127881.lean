import Mathlib

/-!
# What does it mean that two maps agree after rational localization?

Source: https://mathoverflow.net/questions/127881
Credit: @Kay0k1

Let γ be the localization functor inverting rational equivalences. The post asks whether the
equality of γ(f) and γ(g) for continuous maps f and g has a description analogous to deforming f
continuously into g.

Setting. P is a class of topological spaces closed under homotopy equivalence, for instance the
simply connected spaces of the homotopy type of a CW complex. A map is a rational equivalence if
it induces isomorphisms on singular homology with rational coefficients. A space Z in P is
rational if every rational equivalence from A to B in P induces a bijection from homotopy classes
of maps from B to Z onto homotopy classes of maps from A to Z. A rationalization of Y is a
rational equivalence from Y to a rational space. The functor γ is any localization of the full
subcategory of spaces in P at the rational equivalences.

The theorem states:
1. Homotopic maps have the same image under γ.
2. If η from Y to Z is a rationalization, then γ(f) = γ(g) if and only if there is an honest
   homotopy between the composites of f and g with η. So the deformation exists, but it moves
   through the rationalization Z instead of Y.
3. In that case every morphism from γ(X) to γ(Y) in the localized category is represented by a map
   from X to Z, followed by the inverse of γ(η), and this map is unique up to homotopy.

Existence of rationalizations is a classical theorem (Sullivan, Quillen, Bousfield) for suitable
spaces. It is not proved here and enters as the hypothesis on η.
-/

namespace OMA.S_mo_127881

open CategoryTheory

/-- `f` induces isomorphisms on singular homology with rational coefficients. -/
def IsRationalEquiv {X Y : TopCat.{0}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ, IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).map f)

/-- The class of spaces `P` is closed under homotopy equivalence. -/
def HomotopyClosed (P : ObjectProperty TopCat.{0}) : Prop :=
  ∀ X Y : TopCat.{0}, Nonempty (ContinuousMap.HomotopyEquiv X Y) → P X → P Y

/-- The rational equivalences between spaces in `P`. -/
def rationalEquivs (P : ObjectProperty TopCat.{0}) : MorphismProperty P.FullSubcategory :=
  fun _ _ f => IsRationalEquiv f.hom

/-- The maps `f` and `g` are homotopic. -/
def Htpic {P : ObjectProperty TopCat.{0}} {X Y : P.FullSubcategory} (f g : X ⟶ Y) : Prop :=
  ContinuousMap.Homotopic f.hom.hom g.hom.hom

/-- Rational equivalences induce bijections on homotopy classes of maps to `Z`. -/
def IsRationalSpace {P : ObjectProperty TopCat.{0}} (Z : P.FullSubcategory) : Prop :=
  ∀ (A B : P.FullSubcategory) (w : A ⟶ B), IsRationalEquiv w.hom →
    (∀ a : A ⟶ Z, ∃ b : B ⟶ Z, Htpic (w ≫ b) a) ∧
    (∀ b b' : B ⟶ Z, Htpic (w ≫ b) (w ≫ b') → Htpic b b')

theorem main :
    ∀ (P : ObjectProperty TopCat.{0}), HomotopyClosed P →
      ∀ (D : Type 1) [Category.{1} D] (γ : P.FullSubcategory ⥤ D)
        [γ.IsLocalization (rationalEquivs P)],
        (∀ (X Y : P.FullSubcategory) (f g : X ⟶ Y), Htpic f g → γ.map f = γ.map g) ∧
        (∀ (Y Z : P.FullSubcategory) (η : Y ⟶ Z), IsRationalEquiv η.hom → IsRationalSpace Z →
          (∀ (X : P.FullSubcategory) (f g : X ⟶ Y),
            γ.map f = γ.map g ↔ Htpic (f ≫ η) (g ≫ η)) ∧
          (∀ (X : P.FullSubcategory) (φ : γ.obj X ⟶ γ.obj Y),
            (∃ h : X ⟶ Z, φ ≫ γ.map η = γ.map h) ∧
            (∀ h h' : X ⟶ Z, φ ≫ γ.map η = γ.map h → φ ≫ γ.map η = γ.map h' → Htpic h h')) ∧
          IsIso (γ.map η)) := by
  sorry

end OMA.S_mo_127881
