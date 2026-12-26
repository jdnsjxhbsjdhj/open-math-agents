import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Simplicial localization with a 3-arrow calculus and functor categories

MathOverflow question 173540 (Mike Shulman, 2014):
Let `(C, W)` be a category with a class of weak equivalences admitting a 3-arrow calculus
in the sense of Dwyer-Hirschhorn-Kan-Smith (subcategories `U, V` of `C` satisfying the
functorial left and right Ore conditions respectively, and a functorial factorization of
every morphism in `W` as a morphism in `U` followed by a morphism in `V`), and let `D` be
a small category. Must the simplicial localization `L(C^D, W^D)` of the diagram category
with objectwise weak equivalences be equivalent as an `(infinity, 1)`-category to the
`(infinity, 1)`-functor category `L(C, W)^D`?

Source: https://mathoverflow.net/questions/173540
-/

open CategoryTheory CategoryTheory.MonoidalCategory Simplicial SSet

namespace OMA.S_mo_173540

/-- The two-out-of-six property for a class of weak equivalences `W` on a category `C`
(Dwyer-Hirschhorn-Kan-Smith, homotopical categories). -/
def HasTwoOutOfSix {C : Type} [Category C] (W : MorphismProperty C) : Prop :=
  ∀ ⦃X Y Z T : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T),
    W (f ≫ g) → W (g ≫ h) → W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h)

/-- A functorial factorization of every morphism `w : X ⟶ Y` in `W` as a morphism in `U`
followed by a morphism in `V` (`u ≫ v = w`), functorial with respect to all commutative
squares in `C`. -/
structure FunctorialFactorization {C : Type} [Category C]
    (W U V : MorphismProperty C) where
  mid : ∀ ⦃X Y : C⦄ (w : X ⟶ Y), W w → C
  leftMap : ∀ ⦃X Y : C⦄ (w : X ⟶ Y) (hw : W w), X ⟶ mid w hw
  rightMap : ∀ ⦃X Y : C⦄ (w : X ⟶ Y) (hw : W w), mid w hw ⟶ Y
  left_mem : ∀ ⦃X Y : C⦄ (w : X ⟶ Y) (hw : W w), U (leftMap w hw)
  right_mem : ∀ ⦃X Y : C⦄ (w : X ⟶ Y) (hw : W w), V (rightMap w hw)
  fac : ∀ ⦃X Y : C⦄ (w : X ⟶ Y) (hw : W w), leftMap w hw ≫ rightMap w hw = w
  midMap : ∀ ⦃X Y X' Y' : C⦄ {w : X ⟶ Y} {w' : X' ⟶ Y'} (hw : W w) (hw' : W w')
    (α : X ⟶ X') (β : Y ⟶ Y'), w ≫ β = α ≫ w' → (mid w hw ⟶ mid w' hw')
  midMap_left : ∀ ⦃X Y X' Y' : C⦄ {w : X ⟶ Y} {w' : X' ⟶ Y'} (hw : W w) (hw' : W w')
    (α : X ⟶ X') (β : Y ⟶ Y') (hsq : w ≫ β = α ≫ w'),
    leftMap w hw ≫ midMap hw hw' α β hsq = α ≫ leftMap w' hw'
  midMap_right : ∀ ⦃X Y X' Y' : C⦄ {w : X ⟶ Y} {w' : X' ⟶ Y'} (hw : W w) (hw' : W w')
    (α : X ⟶ X') (β : Y ⟶ Y') (hsq : w ≫ β = α ≫ w'),
    midMap hw hw' α β hsq ≫ rightMap w' hw' = rightMap w hw ≫ β
  midMap_id : ∀ ⦃X Y : C⦄ {w : X ⟶ Y} (hw : W w) (hsq : w ≫ 𝟙 Y = 𝟙 X ≫ w),
    midMap hw hw (𝟙 X) (𝟙 Y) hsq = 𝟙 (mid w hw)
  midMap_comp : ∀ ⦃X₀ Y₀ X₁ Y₁ X₂ Y₂ : C⦄
    {w₀ : X₀ ⟶ Y₀} {w₁ : X₁ ⟶ Y₁} {w₂ : X₂ ⟶ Y₂}
    (hw₀ : W w₀) (hw₁ : W w₁) (hw₂ : W w₂)
    (α₀ : X₀ ⟶ X₁) (β₀ : Y₀ ⟶ Y₁) (α₁ : X₁ ⟶ X₂) (β₁ : Y₁ ⟶ Y₂)
    (hsq₀ : w₀ ≫ β₀ = α₀ ≫ w₁) (hsq₁ : w₁ ≫ β₁ = α₁ ≫ w₂)
    (hsq : w₀ ≫ (β₀ ≫ β₁) = (α₀ ≫ α₁) ≫ w₂),
    midMap hw₀ hw₂ (α₀ ≫ α₁) (β₀ ≫ β₁) hsq =
      midMap hw₀ hw₁ α₀ β₀ hsq₀ ≫ midMap hw₁ hw₂ α₁ β₁ hsq₁

/-- The functorial left Ore condition on a morphism property `U` of `C`: every span
`Y ←u— X —f→ X'` with `u ∈ U` completes functorially to a commutative square
`u ≫ inl = f ≫ inr` with `inr : X' ⟶ apex` in `U`. -/
structure FunctorialLeftOre {C : Type} [Category C] (U : MorphismProperty C) where
  apex : ∀ ⦃X Y X' : C⦄ (u : X ⟶ Y), U u → (X ⟶ X') → C
  inl : ∀ ⦃X Y X' : C⦄ (u : X ⟶ Y) (hu : U u) (f : X ⟶ X'), Y ⟶ apex u hu f
  inr : ∀ ⦃X Y X' : C⦄ (u : X ⟶ Y) (hu : U u) (f : X ⟶ X'), X' ⟶ apex u hu f
  inr_mem : ∀ ⦃X Y X' : C⦄ (u : X ⟶ Y) (hu : U u) (f : X ⟶ X'), U (inr u hu f)
  comm : ∀ ⦃X Y X' : C⦄ (u : X ⟶ Y) (hu : U u) (f : X ⟶ X'),
    u ≫ inl u hu f = f ≫ inr u hu f
  apexMap : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C⦄
    {u₀ : X₀ ⟶ Y₀} {u₁ : X₁ ⟶ Y₁} (hu₀ : U u₀) (hu₁ : U u₁)
    (f₀ : X₀ ⟶ X'₀) (f₁ : X₁ ⟶ X'₁)
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁),
    u₀ ≫ αY = αX ≫ u₁ → f₀ ≫ αX' = αX ≫ f₁ →
    (apex u₀ hu₀ f₀ ⟶ apex u₁ hu₁ f₁)
  apexMap_inl : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C⦄
    {u₀ : X₀ ⟶ Y₀} {u₁ : X₁ ⟶ Y₁} (hu₀ : U u₀) (hu₁ : U u₁)
    (f₀ : X₀ ⟶ X'₀) (f₁ : X₁ ⟶ X'₁)
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁)
    (hu : u₀ ≫ αY = αX ≫ u₁) (hf : f₀ ≫ αX' = αX ≫ f₁),
    inl u₀ hu₀ f₀ ≫ apexMap hu₀ hu₁ f₀ f₁ αX αY αX' hu hf = αY ≫ inl u₁ hu₁ f₁
  apexMap_inr : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C⦄
    {u₀ : X₀ ⟶ Y₀} {u₁ : X₁ ⟶ Y₁} (hu₀ : U u₀) (hu₁ : U u₁)
    (f₀ : X₀ ⟶ X'₀) (f₁ : X₁ ⟶ X'₁)
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁)
    (hu : u₀ ≫ αY = αX ≫ u₁) (hf : f₀ ≫ αX' = αX ≫ f₁),
    inr u₀ hu₀ f₀ ≫ apexMap hu₀ hu₁ f₀ f₁ αX αY αX' hu hf = αX' ≫ inr u₁ hu₁ f₁
  apexMap_id : ∀ ⦃X Y X' : C⦄ {u : X ⟶ Y} (hu : U u) (f : X ⟶ X')
    (h₁ : u ≫ 𝟙 Y = 𝟙 X ≫ u) (h₂ : f ≫ 𝟙 X' = 𝟙 X ≫ f),
    apexMap hu hu f f (𝟙 X) (𝟙 Y) (𝟙 X') h₁ h₂ = 𝟙 (apex u hu f)
  apexMap_comp : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ X₂ Y₂ X'₂ : C⦄
    {u₀ : X₀ ⟶ Y₀} {u₁ : X₁ ⟶ Y₁} {u₂ : X₂ ⟶ Y₂}
    (hu₀ : U u₀) (hu₁ : U u₁) (hu₂ : U u₂)
    (f₀ : X₀ ⟶ X'₀) (f₁ : X₁ ⟶ X'₁) (f₂ : X₂ ⟶ X'₂)
    (αX : X₀ ⟶ X₁) (αY : Y₀ ⟶ Y₁) (αX' : X'₀ ⟶ X'₁)
    (βX : X₁ ⟶ X₂) (βY : Y₁ ⟶ Y₂) (βX' : X'₁ ⟶ X'₂)
    (huα : u₀ ≫ αY = αX ≫ u₁) (hfα : f₀ ≫ αX' = αX ≫ f₁)
    (huβ : u₁ ≫ βY = βX ≫ u₂) (hfβ : f₁ ≫ βX' = βX ≫ f₂)
    (huγ : u₀ ≫ (αY ≫ βY) = (αX ≫ βX) ≫ u₂)
    (hfγ : f₀ ≫ (αX' ≫ βX') = (αX ≫ βX) ≫ f₂),
    apexMap hu₀ hu₂ f₀ f₂ (αX ≫ βX) (αY ≫ βY) (αX' ≫ βX') huγ hfγ =
      apexMap hu₀ hu₁ f₀ f₁ αX αY αX' huα hfα ≫
        apexMap hu₁ hu₂ f₁ f₂ βX βY βX' huβ hfβ

/-- The functorial right Ore condition on a morphism property `V` of `C`: every cospan
`X' —f→ Y ←v— X` with `v ∈ V` completes functorially to a commutative square
`fst ≫ f = snd ≫ v` with `fst : apex ⟶ X'` in `V`. -/
structure FunctorialRightOre {C : Type} [Category C] (V : MorphismProperty C) where
  apex : ∀ ⦃X Y X' : C⦄ (_ : X' ⟶ Y) (v : X ⟶ Y), V v → C
  fst : ∀ ⦃X Y X' : C⦄ (f : X' ⟶ Y) (v : X ⟶ Y) (hv : V v), apex f v hv ⟶ X'
  snd : ∀ ⦃X Y X' : C⦄ (f : X' ⟶ Y) (v : X ⟶ Y) (hv : V v), apex f v hv ⟶ X
  fst_mem : ∀ ⦃X Y X' : C⦄ (f : X' ⟶ Y) (v : X ⟶ Y) (hv : V v), V (fst f v hv)
  comm : ∀ ⦃X Y X' : C⦄ (f : X' ⟶ Y) (v : X ⟶ Y) (hv : V v),
    fst f v hv ≫ f = snd f v hv ≫ v
  apexMap : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C⦄
    (f₀ : X'₀ ⟶ Y₀) (f₁ : X'₁ ⟶ Y₁)
    {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} (hv₀ : V v₀) (hv₁ : V v₁)
    (αX' : X'₀ ⟶ X'₁) (αY : Y₀ ⟶ Y₁) (αX : X₀ ⟶ X₁),
    f₀ ≫ αY = αX' ≫ f₁ → v₀ ≫ αY = αX ≫ v₁ →
    (apex f₀ v₀ hv₀ ⟶ apex f₁ v₁ hv₁)
  apexMap_fst : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C⦄
    (f₀ : X'₀ ⟶ Y₀) (f₁ : X'₁ ⟶ Y₁)
    {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} (hv₀ : V v₀) (hv₁ : V v₁)
    (αX' : X'₀ ⟶ X'₁) (αY : Y₀ ⟶ Y₁) (αX : X₀ ⟶ X₁)
    (hf : f₀ ≫ αY = αX' ≫ f₁) (hv : v₀ ≫ αY = αX ≫ v₁),
    apexMap f₀ f₁ hv₀ hv₁ αX' αY αX hf hv ≫ fst f₁ v₁ hv₁ = fst f₀ v₀ hv₀ ≫ αX'
  apexMap_snd : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ : C⦄
    (f₀ : X'₀ ⟶ Y₀) (f₁ : X'₁ ⟶ Y₁)
    {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} (hv₀ : V v₀) (hv₁ : V v₁)
    (αX' : X'₀ ⟶ X'₁) (αY : Y₀ ⟶ Y₁) (αX : X₀ ⟶ X₁)
    (hf : f₀ ≫ αY = αX' ≫ f₁) (hv : v₀ ≫ αY = αX ≫ v₁),
    apexMap f₀ f₁ hv₀ hv₁ αX' αY αX hf hv ≫ snd f₁ v₁ hv₁ = snd f₀ v₀ hv₀ ≫ αX
  apexMap_id : ∀ ⦃X Y X' : C⦄ (f : X' ⟶ Y) {v : X ⟶ Y} (hv : V v)
    (h₁ : f ≫ 𝟙 Y = 𝟙 X' ≫ f) (h₂ : v ≫ 𝟙 Y = 𝟙 X ≫ v),
    apexMap f f hv hv (𝟙 X') (𝟙 Y) (𝟙 X) h₁ h₂ = 𝟙 (apex f v hv)
  apexMap_comp : ∀ ⦃X₀ Y₀ X'₀ X₁ Y₁ X'₁ X₂ Y₂ X'₂ : C⦄
    (f₀ : X'₀ ⟶ Y₀) (f₁ : X'₁ ⟶ Y₁) (f₂ : X'₂ ⟶ Y₂)
    {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂}
    (hv₀ : V v₀) (hv₁ : V v₁) (hv₂ : V v₂)
    (αX' : X'₀ ⟶ X'₁) (αY : Y₀ ⟶ Y₁) (αX : X₀ ⟶ X₁)
    (βX' : X'₁ ⟶ X'₂) (βY : Y₁ ⟶ Y₂) (βX : X₁ ⟶ X₂)
    (hfα : f₀ ≫ αY = αX' ≫ f₁) (hvα : v₀ ≫ αY = αX ≫ v₁)
    (hfβ : f₁ ≫ βY = βX' ≫ f₂) (hvβ : v₁ ≫ βY = βX ≫ v₂)
    (hfγ : f₀ ≫ (αY ≫ βY) = (αX' ≫ βX') ≫ f₂)
    (hvγ : v₀ ≫ (αY ≫ βY) = (αX ≫ βX) ≫ v₂),
    apexMap f₀ f₂ hv₀ hv₂ (αX' ≫ βX') (αY ≫ βY) (αX ≫ βX) hfγ hvγ =
      apexMap f₀ f₁ hv₀ hv₁ αX' αY αX hfα hvα ≫
        apexMap f₁ f₂ hv₁ hv₂ βX' βY βX hfβ hvβ

/-- `(C, W)` admits a 3-arrow calculus in the sense of Dwyer-Hirschhorn-Kan-Smith if there
exist wide subcategories `U, V ⊆ W` such that `U` satisfies the functorial left Ore
condition, `V` satisfies the functorial right Ore condition, and every morphism in `W`
factors functorially as a morphism in `U` followed by a morphism in `V`. -/
def HasThreeArrowCalculus {C : Type} [Category C] (W : MorphismProperty C) : Prop :=
  ∃ (U V : MorphismProperty C),
    U.IsMultiplicative ∧ V.IsMultiplicative ∧ U ≤ W ∧ V ≤ W ∧
    Nonempty (FunctorialFactorization W U V) ∧
    Nonempty (FunctorialLeftOre U) ∧
    Nonempty (FunctorialRightOre V)

/-- Objectwise weak equivalences `W^D` on the diagram category `D ⥤ C`. -/
def objectwise {C : Type} [Category C] (W : MorphismProperty C)
    (D : Type) [Category D] : MorphismProperty (D ⥤ C) :=
  fun _ _ η => ∀ d : D, W (η.app d)

/-- The internal functor simplicial set `Fun(A, B)` with `n`-simplices `Hom(A × Δ[n], B)`
(modeling the `(infinity, 1)`-functor category when `B` is a quasi-category). -/
def ssetFun (A B : SSet.{0}) : SSet.{0} where
  obj n := A ⊗ stdSimplex.obj n.unop ⟶ B
  map α := TypeCat.ofHom (fun g => (A ◁ stdSimplex.map α.unop) ≫ g)
  map_id n := congrArg TypeCat.ofHom (funext (fun g =>
    (congrArg (fun k => (A ◁ k) ≫ g) (stdSimplex.map_id n.unop)).trans
      ((congrArg (fun k => k ≫ g) (MonoidalCategory.whiskerLeft_id A _)).trans
        (Category.id_comp g))))
  map_comp α β := congrArg TypeCat.ofHom (funext (fun g =>
    (congrArg (fun k => (A ◁ k) ≫ g) (stdSimplex.map_comp β.unop α.unop)).trans
      ((congrArg (fun k => k ≫ g)
        (MonoidalCategory.whiskerLeft_comp A
          (stdSimplex.map β.unop) (stdSimplex.map α.unop))).trans
        (Category.assoc _ _ g))))

/-- Precomposition `Fun(B, Q) ⟶ Fun(A, Q)` along a simplicial map `f : A ⟶ B`. -/
def ssetPre {A B : SSet.{0}} (f : A ⟶ B) (Q : SSet.{0}) :
    ssetFun B Q ⟶ ssetFun A Q where
  app n := TypeCat.ofHom (fun g => (f ▷ stdSimplex.obj n.unop) ≫ g)
  naturality {_ _} α := congrArg TypeCat.ofHom (funext (fun g =>
    (Category.assoc (f ▷ _) (B ◁ stdSimplex.map α.unop) g).symm.trans
      ((congrArg (fun k => k ≫ g)
        (MonoidalCategory.whisker_exchange f (stdSimplex.map α.unop))).trans
        (Category.assoc (A ◁ stdSimplex.map α.unop) (f ▷ _) g))))

/-- A morphism `f : A ⟶ B` of simplicial sets is a Joyal categorical equivalence if for
every quasi-category `Q`, precomposition with `f` induces an equivalence of homotopy
categories `h(Fun(B, Q)) ⥤ h(Fun(A, Q))`. -/
def IsCategoricalEquiv {A B : SSet.{0}} (f : A ⟶ B) : Prop :=
  ∀ (Q : SSet.{0}) [Quasicategory Q],
    (hoFunctor.map (ssetPre f Q)).toFunctor.IsEquivalence

/-- Equivalence of quasi-categories in the Joyal homotopy theory of
`(infinity, 1)`-categories: there exists a categorical equivalence `f : A ⟶ B`. -/
def QuasicategoryEquiv (A B : SSet.{0}) : Prop :=
  ∃ f : A ⟶ B, IsCategoricalEquiv f

/-- A simplicial map `f : nerve C ⟶ E` inverts `W` if every morphism in `W` is mapped to an
isomorphism in the homotopy category `hoFunctor.obj E`. -/
def InvertsMorphisms {C : Type} [SmallCategory C] (W : MorphismProperty C)
    (E : SSet.{0}) (f : nerve C ⟶ E) : Prop :=
  ∀ ⦃X Y : C⦄ (w : X ⟶ Y), W w →
    IsIso ((nerveFunctorCompHoFunctorIso.inv.app (Cat.of C) ≫
      hoFunctor.map f).toFunctor.map w)

/-- The underlying simplicial map `A ⟶ E` of a `0`-simplex `A × Δ[0] ⟶ E` of `Fun(A, E)`. -/
noncomputable def homOfZeroSimplex {A E : SSet.{0}}
    (σ : (ssetFun A E).obj (Opposite.op ⦋0⦌)) : A ⟶ E :=
  (ρ_ A).inv ≫ (A ◁ stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{0})) ≫ σ

/-- The full sub-simplicial set `Fun_W(nerve C, E) ⊆ Fun(nerve C, E)` spanned by morphisms
`nerve C ⟶ E` that invert every morphism in `W`. -/
def funInvSubcomplex {C : Type} [SmallCategory C]
    (W : MorphismProperty C) (E : SSet.{0}) : (ssetFun (nerve C) E).Subcomplex where
  obj n := { σ | ∀ v : ⦋0⦌ ⟶ n.unop,
    InvertsMorphisms W E (homOfZeroSimplex ((ssetFun (nerve C) E).map v.op σ)) }
  map {_ _} α σ hσ v :=
    let heq : (ssetFun (nerve C) E).map v.op ((ssetFun (nerve C) E).map α σ) =
        (ssetFun (nerve C) E).map (α ≫ v.op) σ :=
      (Functor.map_comp_apply (ssetFun (nerve C) E) α v.op σ).symm
    heq.symm ▸ hσ (v ≫ α.unop)

/-- The simplicial set `Fun_W(nerve C, E)` of `W`-inverting functors `nerve C ⟶ E`. -/
abbrev funInv {C : Type} [SmallCategory C]
    (W : MorphismProperty C) (E : SSet.{0}) : SSet.{0} :=
  (funInvSubcomplex W E).toSSet

/-- Precomposition along a `W`-inverting map `γ : nerve C ⟶ L` restricts to a map
`Fun(L, E) ⟶ Fun_W(nerve C, E)`. -/
def localizationPrecomp {C : Type} [SmallCategory C]
    {W : MorphismProperty C} {L : SSet.{0}}
    (γ : nerve C ⟶ L) (hγ : InvertsMorphisms W L γ) (E : SSet.{0}) :
    ssetFun L E ⟶ funInv W E :=
  let p : ssetFun L E ⟶ ssetFun (nerve C) E := ssetPre γ E
  let pt : 𝟙_ SSet.{0} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{0})
  Subcomplex.lift p (fun n _ hσ v _ _ w hw =>
    Exists.elim hσ (fun τ hτ =>
      let τ₀ : L ⊗ Δ[0] ⟶ E := (ssetFun L E).map v.op τ
      let hnat : (ssetFun (nerve C) E).map v.op (p.app n τ) = (γ ▷ Δ[0]) ≫ τ₀ :=
        (NatTrans.naturality_apply p v.op τ).symm
      let hru : (ρ_ (nerve C)).inv ≫ (γ ▷ 𝟙_ SSet.{0}) = γ ≫ (ρ_ L).inv :=
        (Iso.inv_comp_eq (ρ_ (nerve C))).mpr
          ((Category.assoc (ρ_ (nerve C)).hom γ (ρ_ L).inv).symm.trans
            ((Iso.eq_comp_inv (ρ_ L)).mpr (MonoidalCategory.rightUnitor_naturality γ)))
      let h₃ : homOfZeroSimplex ((γ ▷ Δ[0]) ≫ τ₀) = γ ≫ homOfZeroSimplex τ₀ :=
        (congrArg (fun k => (ρ_ (nerve C)).inv ≫ k)
          ((Category.assoc (nerve C ◁ pt) (γ ▷ Δ[0]) τ₀).symm.trans
            ((congrArg (fun t => t ≫ τ₀)
              (MonoidalCategory.whisker_exchange γ pt).symm).trans
              (Category.assoc (γ ▷ 𝟙_ SSet.{0}) (L ◁ pt) τ₀)))).trans
          ((Category.assoc (ρ_ (nerve C)).inv (γ ▷ 𝟙_ SSet.{0}) _).symm.trans
            ((congrArg (fun t => t ≫ (L ◁ pt) ≫ τ₀) hru).trans
              (Category.assoc γ (ρ_ L).inv _)))
      let heval : homOfZeroSimplex ((ssetFun (nerve C) E).map v.op (p.app n τ)) =
          γ ≫ homOfZeroSimplex τ₀ :=
        (congrArg homOfZeroSimplex hnat).trans h₃
      let iC := nerveFunctorCompHoFunctorIso.inv.app (Cat.of C)
      let Fγ := (iC ≫ hoFunctor.map γ).toFunctor
      let Fτ := (hoFunctor.map (homOfZeroSimplex τ₀)).toFunctor
      let hiso : IsIso (Fτ.map (Fγ.map w)) :=
        let ⟨inv, hl, hr⟩ := (hγ w hw).out
        ⟨⟨Fτ.map inv, (Fτ.map_comp _ _).symm.trans ((congrArg Fτ.map hl).trans (Fτ.map_id _)),
          (Fτ.map_comp _ _).symm.trans ((congrArg Fτ.map hr).trans (Fτ.map_id _))⟩⟩
      let hcomp : iC ≫ hoFunctor.map (γ ≫ homOfZeroSimplex τ₀) =
          (iC ≫ hoFunctor.map γ) ≫ hoFunctor.map (homOfZeroSimplex τ₀) :=
        (congrArg (fun k => iC ≫ k) (hoFunctor.map_comp γ (homOfZeroSimplex τ₀))).trans
          (Category.assoc iC (hoFunctor.map γ) _).symm
      let hiso' : IsIso ((iC ≫ hoFunctor.map (γ ≫ homOfZeroSimplex τ₀)).toFunctor.map w) :=
        Eq.ndrec (motive := fun (K : Cat.of C ⟶ hoFunctor.obj E) =>
            IsIso (K.toFunctor.map w))
          hiso hcomp.symm
      Eq.ndrec (motive := fun k => IsIso ((iC ≫ hoFunctor.map k).toFunctor.map w))
        hiso'
        ((congrArg (fun s => homOfZeroSimplex ((ssetFun (nerve C) E).map v.op s)) hτ).symm.trans
          heval).symm))

/-- A map `γ : nerve C ⟶ L` into a quasi-category `L` presents the simplicial /
`(infinity, 1)`-categorical localization `L(C, W)` if `γ` inverts `W` and, for every
quasi-category `E`, precomposition with `γ` is a categorical equivalence
`Fun(L, E) ⟶ Fun_W(nerve C, E)`. -/
def IsInftyLocalization {C : Type} [SmallCategory C] (W : MorphismProperty C)
    (L : SSet.{0}) [Quasicategory L] (γ : nerve C ⟶ L) : Prop :=
  ∃ hγ : InvertsMorphisms W L γ,
    ∀ (E : SSet.{0}) [Quasicategory E],
      IsCategoricalEquiv (localizationPrecomp γ hγ E)

/-- Does simplicial localization commute with functor categories for every small category
`(C, W)` with weak equivalences admitting a Dwyer-Hirschhorn-Kan-Smith 3-arrow calculus and
every small indexing category `D`, i.e., must `L(C^D, W^D) ≃ L(C, W)^D`? -/
theorem main :
    ∀ (C : Type) [SmallCategory C] (W : MorphismProperty C),
      W.IsMultiplicative →
      HasTwoOutOfSix W →
      HasThreeArrowCalculus W →
      ∀ (D : Type) [SmallCategory D]
        (LC : SSet.{0}) [Quasicategory LC] (γC : nerve C ⟶ LC),
        IsInftyLocalization W LC γC →
        ∀ (LCD : SSet.{0}) [Quasicategory LCD] (γCD : nerve (D ⥤ C) ⟶ LCD),
          IsInftyLocalization (objectwise W D) LCD γCD →
          QuasicategoryEquiv LCD (ssetFun (nerve D) LC) := by
  sorry

end OMA.S_mo_173540
