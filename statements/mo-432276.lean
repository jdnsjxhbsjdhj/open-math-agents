import Mathlib

/-!
# Commutative algebras in dg-categories: what strict models can and cannot do

Source: https://mathoverflow.net/questions/432276

The post asks how the commutative algebras of the `∞`-category of dg-categories can be described on
the level of the category `dgCat_k`, whose tensor product is not compatible with the model
structure. Two statements are proved.

1. *Strictly commutative algebras are not enough.* A commutative monoid for the tensor product of
   `k`-linear categories (`StrictCommAlgebra`) is a category with a strictly commutative tensor
   product. If a symmetric monoidal category admits a faithful functor to it that is compatible with
   the tensor products and the symmetries, then all self-braidings `X ⊗ X ⟶ X ⊗ X` are identities.
   For every ring `k` with `2 ≠ 0` there is a `k`-linear symmetric monoidal category for which this
   fails: the full subcategory of the graded `k`-modules on `k` and `k[1]`, with the Koszul sign.
   Passing to `Z⁰` or to `H⁰` turns a commutative monoid in `dgCat_k` into one of `k`-linear
   categories, so no category of strictly commutative dg-categories, whatever model structure one
   puts on it, contains the symmetric monoidal dg-category of perfect complexes.

2. *Flat objects suffice for the derived tensor product.* Let `W` be the weak equivalences of a
   symmetric monoidal category `C` and `P` a class of flat objects: it is closed under the tensor
   product, tensoring with a flat object preserves weak equivalences between flat objects, and
   there is a functorial flat replacement. No compatibility with a model structure is assumed. Then
   the homotopy category `C[W⁻¹]` has a symmetric monoidal structure for which the functor from the
   flat objects is symmetric monoidal. The product is the tensor product of flat replacements, and
   flat commutative monoids become commutative monoids in `C[W⁻¹]`. For `dgCat_k` with the Morita
   equivalences one takes the dg-categories with flat complexes of morphisms.
-/

namespace OMA.S_mo_432276

open CategoryTheory MonoidalCategory

/-- A strictly commutative algebra in the category of `k`-linear categories: a commutative monoid
for the tensor product of `k`-linear categories, i.e. a `k`-bilinear functor of two variables that is
associative, commutative and unital on the nose. -/
structure StrictCommAlgebra (k D : Type) [CommRing k] [Category.{0} D] [Preadditive D]
    [Linear k D] where
  /-- the multiplication -/
  mul : D × D ⥤ D
  /-- the unit -/
  one : D
  add_left : ∀ {X X' : D} (f g : X ⟶ X') (Y : D),
    mul.map (Prod.mkHom (f + g) (𝟙 Y)) = mul.map (Prod.mkHom f (𝟙 Y)) + mul.map (Prod.mkHom g (𝟙 Y))
  smul_left : ∀ {X X' : D} (r : k) (f : X ⟶ X') (Y : D),
    mul.map (Prod.mkHom (r • f) (𝟙 Y)) = r • mul.map (Prod.mkHom f (𝟙 Y))
  comm : CategoryTheory.Prod.swap D D ⋙ mul = mul
  assoc : (mul.prod (𝟭 D)) ⋙ mul = prod.associator D D D ⋙ ((𝟭 D).prod mul) ⋙ mul
  one_mul : Prod.sectR one D ⋙ mul = 𝟭 D

/-- A faithful functor from a symmetric monoidal category to a strictly commutative algebra which is
compatible with the tensor products and with the symmetries. -/
structure SymmetricEmbedding {k D : Type} [CommRing k] [Category.{0} D] [Preadditive D]
    [Linear k D] (A : StrictCommAlgebra k D) (S : Type) [Category.{0} S] [MonoidalCategory S]
    [SymmetricCategory S] where
  /-- the functor -/
  functor : S ⥤ D
  faithful : functor.Faithful
  /-- the comparison of the products -/
  μ : ∀ X Y : S, A.mul.obj (functor.obj X, functor.obj Y) ≅ functor.obj (X ⊗ Y)
  symm : ∀ X Y : S, (μ X Y).hom ≫ functor.map (β_ X Y).hom =
    eqToHom (show A.mul.obj (functor.obj X, functor.obj Y) = A.mul.obj (functor.obj Y, functor.obj X)
      from Functor.congr_obj A.comm (functor.obj Y, functor.obj X)) ≫ (μ Y X).hom

/-- See the header of the file. -/
theorem main :
    -- the self-braidings obstruct strict commutativity
    (∀ (k D S : Type) [CommRing k] [Category.{0} D] [Preadditive D] [Linear k D]
      (A : StrictCommAlgebra k D) [Category.{0} S] [MonoidalCategory S] [SymmetricCategory S],
      SymmetricEmbedding A S → ∀ X : S, (β_ X X).hom = 𝟙 (X ⊗ X)) ∧
    -- there are `k`-linear symmetric monoidal categories without a strict model
    (∀ (k : Type) [CommRing k], (2 : k) ≠ 0 →
      ∃ (S : Type) (_ : Category.{0} S) (_ : Preadditive S) (_ : Linear k S)
        (_ : MonoidalCategory S) (_ : MonoidalPreadditive S) (_ : MonoidalLinear k S)
        (_ : SymmetricCategory S),
        ∀ (D : Type) [Category.{0} D] [Preadditive D] [Linear k D] (A : StrictCommAlgebra k D),
          IsEmpty (SymmetricEmbedding A S)) ∧
    -- flat objects give the symmetric monoidal structure of the homotopy category
    (∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
      (W : MorphismProperty C) [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] [W.RespectsIso]
      (P : ObjectProperty C) [P.IsMonoidal],
      (∀ X Y Z : C, P X → P Y → P Z → ∀ f : Y ⟶ Z, W f → W (X ◁ f)) →
      ∀ (R : C ⥤ C) (ρ : R ⟶ 𝟭 C), (∀ X, P (R.obj X)) → (∀ X, W (ρ.app X)) →
      ∃ (_ : MonoidalCategory W.Localization) (_ : SymmetricCategory W.Localization)
        (_ : (P.ι ⋙ W.Q).Braided),
        (∀ X Y : C, Nonempty (W.Q.obj X ⊗ W.Q.obj Y ≅ W.Q.obj (R.obj X ⊗ R.obj Y))) ∧
        ∀ A : C, P A → ∀ [MonObj A] [IsCommMonObj A], ∃ _ : MonObj (W.Q.obj A),
          IsCommMonObj (W.Q.obj A)) := by
  sorry

end OMA.S_mo_432276
