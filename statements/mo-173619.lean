import Mathlib

/-!
# Tensor product of pullbacks of abelian categories

Source: https://mathoverflow.net/questions/173619

Let `k` be a field, let `B, A₀, A₁, A₂` be `k`-linear small abelian categories, and let
`F₁ : A₁ ⥤ A₀` and `F₂ : A₂ ⥤ A₀` be exact `k`-linear functors. The 2-pullback (fiber product)
category `A₁ ×_{A₀} A₂` has objects `(a₁, a₂, σ)` with `a₁ : A₁`, `a₂ : A₂`, and an isomorphism
`σ : F₁.obj a₁ ≅ F₂.obj a₂` in `A₀`, and morphisms compatible pairs `(f₁, f₂)`.

Writing `⊠_k` for the Kelly-Lopez Franco tensor product of finitely cocomplete `k`-linear
categories (characterized by the universal property that precomposition induces an equivalence
from right exact `k`-linear functors `C ⊠_k D ⥤ E` to functors `C × D ⥤ E` that are `k`-linear
and right exact in each variable, for every finitely cocomplete `k`-linear small category `E`;
see Lopez Franco, arXiv:1212.1545, Section 2.1), the universal properties induce a canonical
right exact `k`-linear comparison functor
`(A₁ ×_{A₀} A₂) ⊠_k B ⥤ (A₁ ⊠_k B) ×_{(A₀ ⊠_k B)} (A₂ ⊠_k B)`.

Question: Is this comparison functor always an equivalence of categories?
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_173619

universe u

/-- The 2-pullback (fiber product) `C₁ ×_{C₀} C₂` of categories along `F₁ : C₁ ⥤ C₀` and
`F₂ : C₂ ⥤ C₀`, with objects `(a₁, a₂, σ)` where `σ : F₁.obj a₁ ≅ F₂.obj a₂`. -/
structure CatPullback {C₁ C₂ C₀ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory C₀] (F₁ : C₁ ⥤ C₀) (F₂ : C₂ ⥤ C₀) where
  fst : C₁
  snd : C₂
  iso : F₁.obj fst ≅ F₂.obj snd

/-- Morphisms in `CatPullback F₁ F₂`: pairs `(f₁, f₂)` intertwining the gluing isomorphisms. -/
structure CatPullbackHom {C₁ C₂ C₀ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory C₀] {F₁ : C₁ ⥤ C₀} {F₂ : C₂ ⥤ C₀}
    (X Y : CatPullback F₁ F₂) where
  fst : X.fst ⟶ Y.fst
  snd : X.snd ⟶ Y.snd
  w : F₁.map fst ≫ Y.iso.hom = X.iso.hom ≫ F₂.map snd

instance instSmallCategoryCatPullback {C₁ C₂ C₀ : Type u} [SmallCategory C₁]
    [SmallCategory C₂] [SmallCategory C₀] (F₁ : C₁ ⥤ C₀) (F₂ : C₂ ⥤ C₀) :
    SmallCategory (CatPullback F₁ F₂) where
  Hom := CatPullbackHom
  id X :=
    { fst := 𝟙 X.fst
      snd := 𝟙 X.snd
      w :=
        (congrArg (· ≫ X.iso.hom) (F₁.map_id X.fst)).trans
          ((Category.id_comp X.iso.hom).trans
            ((Category.comp_id X.iso.hom).symm.trans
              (congrArg (X.iso.hom ≫ ·) (F₂.map_id X.snd).symm))) }
  comp f g :=
    { fst := f.fst ≫ g.fst
      snd := f.snd ≫ g.snd
      w :=
        (congrArg (· ≫ _) (F₁.map_comp f.fst g.fst)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (F₁.map f.fst ≫ ·) g.w).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ F₂.map g.snd) f.w).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg (_ ≫ ·) (F₂.map_comp f.snd g.snd).symm)))))) }
  id_comp f :=
    (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨Category.id_comp f.fst, Category.id_comp f.snd⟩
  comp_id f :=
    (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨Category.comp_id f.fst, Category.comp_id f.snd⟩
  assoc f g h := (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr
    ⟨Category.assoc f.fst g.fst h.fst, Category.assoc f.snd g.snd h.snd⟩

/-- First projection `C₁ ×_{C₀} C₂ ⥤ C₁`. -/
def CatPullback.fstFunctor {C₁ C₂ C₀ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory C₀] (F₁ : C₁ ⥤ C₀) (F₂ : C₂ ⥤ C₀) : CatPullback F₁ F₂ ⥤ C₁ where
  obj X := X.fst
  map f := f.fst

/-- Second projection `C₁ ×_{C₀} C₂ ⥤ C₂`. -/
def CatPullback.sndFunctor {C₁ C₂ C₀ : Type u} [SmallCategory C₁] [SmallCategory C₂]
    [SmallCategory C₀] (F₁ : C₁ ⥤ C₀) (F₂ : C₂ ⥤ C₀) : CatPullback F₁ F₂ ⥤ C₂ where
  obj X := X.snd
  map f := f.snd

/-- The universal functor `D ⥤ C₁ ×_{C₀} C₂` induced by `P₁ : D ⥤ C₁`, `P₂ : D ⥤ C₂`,
and a natural isomorphism `α : P₁ ⋙ F₁ ≅ P₂ ⋙ F₂`. -/
def CatPullback.lift {D C₁ C₂ C₀ : Type u} [SmallCategory D] [SmallCategory C₁]
    [SmallCategory C₂] [SmallCategory C₀] {F₁ : C₁ ⥤ C₀} {F₂ : C₂ ⥤ C₀}
    (P₁ : D ⥤ C₁) (P₂ : D ⥤ C₂) (α : P₁ ⋙ F₁ ≅ P₂ ⋙ F₂) : D ⥤ CatPullback F₁ F₂ where
  obj d := ⟨P₁.obj d, P₂.obj d, α.app d⟩
  map f := ⟨P₁.map f, P₂.map f, α.hom.naturality f⟩
  map_id d := (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨P₁.map_id d, P₂.map_id d⟩
  map_comp f g := (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨P₁.map_comp f g, P₂.map_comp f g⟩

instance instPreadditiveCatPullback {C₁ C₂ C₀ : Type u} [SmallCategory C₁] [Preadditive C₁]
    [SmallCategory C₂] [Preadditive C₂] [SmallCategory C₀] [Preadditive C₀]
    (F₁ : C₁ ⥤ C₀) [F₁.Additive] (F₂ : C₂ ⥤ C₀) [F₂.Additive] :
    Preadditive (CatPullback F₁ F₂) where
  homGroup X Y :=
    let zeroH : X ⟶ Y :=
      { fst := 0
        snd := 0
        w :=
          (congrArg (· ≫ Y.iso.hom) (F₁.map_zero X.fst Y.fst)).trans
            (Limits.zero_comp.trans
              (Limits.comp_zero.symm.trans
                (congrArg (X.iso.hom ≫ ·) (F₂.map_zero X.snd Y.snd).symm))) }
    let addH : (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y) := fun f g =>
      { fst := f.fst + g.fst
        snd := f.snd + g.snd
        w :=
          (congrArg (· ≫ Y.iso.hom) F₁.map_add).trans
            ((Preadditive.add_comp _ _ _ _ _ _).trans
              ((congrArg₂ (· + ·) f.w g.w).trans
                ((Preadditive.comp_add _ _ _ _ _ _).symm.trans
                  (congrArg (X.iso.hom ≫ ·) F₂.map_add.symm)))) }
    let negH : (X ⟶ Y) → (X ⟶ Y) := fun f =>
      { fst := -f.fst
        snd := -f.snd
        w :=
          (congrArg (· ≫ Y.iso.hom) F₁.map_neg).trans
            ((Preadditive.neg_comp _ _).trans
              ((congrArg Neg.neg f.w).trans
                ((Preadditive.comp_neg _ _).symm.trans
                  (congrArg (X.iso.hom ≫ ·) F₂.map_neg.symm)))) }
    let subH : (X ⟶ Y) → (X ⟶ Y) → (X ⟶ Y) := fun f g => addH f (negH g)
    let nsmulH : ℕ → (X ⟶ Y) → (X ⟶ Y) := fun n f =>
      { fst := n • f.fst
        snd := n • f.snd
        w :=
          (congrArg (· ≫ Y.iso.hom) (map_nsmul F₁.mapAddHom n f.fst)).trans
            ((Preadditive.nsmul_comp _ _ n).trans
              ((congrArg (n • ·) f.w).trans
                ((Preadditive.comp_nsmul _ _ n).symm.trans
                  (congrArg (X.iso.hom ≫ ·) (map_nsmul F₂.mapAddHom n f.snd).symm)))) }
    let zsmulH : ℤ → (X ⟶ Y) → (X ⟶ Y) := fun n f =>
      { fst := n • f.fst
        snd := n • f.snd
        w :=
          (congrArg (· ≫ Y.iso.hom) (map_zsmul F₁.mapAddHom n f.fst)).trans
            ((Preadditive.zsmul_comp _ _ n).trans
              ((congrArg (n • ·) f.w).trans
                ((Preadditive.comp_zsmul _ _ n).symm.trans
                  (congrArg (X.iso.hom ≫ ·) (map_zsmul F₂.mapAddHom n f.snd).symm)))) }
    letI : Zero (X ⟶ Y) := ⟨zeroH⟩
    letI : Add (X ⟶ Y) := ⟨addH⟩
    letI : Neg (X ⟶ Y) := ⟨negH⟩
    letI : Sub (X ⟶ Y) := ⟨subH⟩
    letI : SMul ℕ (X ⟶ Y) := ⟨nsmulH⟩
    letI : SMul ℤ (X ⟶ Y) := ⟨zsmulH⟩
    Function.Injective.addCommGroup (fun f : X ⟶ Y => (f.fst, f.snd))
      (fun _ _ h =>
        (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
      rfl (fun _ _ => rfl) (fun _ => rfl)
      (fun f g => Prod.ext (sub_eq_add_neg f.fst g.fst).symm (sub_eq_add_neg f.snd g.snd).symm)
      (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp _ _ _ f f' g := (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr
    ⟨Preadditive.add_comp _ _ _ f.fst f'.fst g.fst,
     Preadditive.add_comp _ _ _ f.snd f'.snd g.snd⟩
  comp_add _ _ _ f g g' := (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr
    ⟨Preadditive.comp_add _ _ _ f.fst g.fst g'.fst,
     Preadditive.comp_add _ _ _ f.snd g.snd g'.snd⟩

instance instLinearCatPullback (k : Type u) [Field k] {C₁ C₂ C₀ : Type u}
    [SmallCategory C₁] [Preadditive C₁] [Linear k C₁]
    [SmallCategory C₂] [Preadditive C₂] [Linear k C₂]
    [SmallCategory C₀] [Preadditive C₀] [Linear k C₀]
    (F₁ : C₁ ⥤ C₀) [F₁.Additive] [F₁.Linear k]
    (F₂ : C₂ ⥤ C₀) [F₂.Additive] [F₂.Linear k] :
    Linear k (CatPullback F₁ F₂) where
  homModule X Y :=
    let smulH : k → (X ⟶ Y) → (X ⟶ Y) := fun r f =>
      { fst := r • f.fst
        snd := r • f.snd
        w :=
          (congrArg (· ≫ Y.iso.hom) (F₁.map_smul r f.fst)).trans
            ((Linear.smul_comp _ _ _ r _ _).trans
              ((congrArg (r • ·) f.w).trans
                ((Linear.comp_smul _ _ _ _ r _).symm.trans
                  (congrArg (X.iso.hom ≫ ·) (F₂.map_smul r f.snd).symm)))) }
    { smul := smulH
      one_smul := fun f =>
        (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨one_smul k f.fst, one_smul k f.snd⟩
      mul_smul := fun r s f =>
        (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨mul_smul r s f.fst, mul_smul r s f.snd⟩
      smul_zero := fun r =>
        (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨smul_zero r, smul_zero r⟩
      smul_add := fun r f g =>
        (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨smul_add r f.fst g.fst, smul_add r f.snd g.snd⟩
      add_smul := fun r s f =>
        (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨add_smul r s f.fst, add_smul r s f.snd⟩
      zero_smul := fun f =>
        (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr ⟨zero_smul k f.fst, zero_smul k f.snd⟩ }
  smul_comp _ _ _ r f g := (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr
    ⟨Linear.smul_comp _ _ _ r f.fst g.fst, Linear.smul_comp _ _ _ r f.snd g.snd⟩
  comp_smul _ _ _ f r g := (CatPullbackHom.mk.injEq _ _ _ _ _ _).mpr
    ⟨Linear.comp_smul _ _ _ f.fst r g.fst, Linear.comp_smul _ _ _ f.snd r g.snd⟩

/-- Predicate that a functor `G : C ⥤ D` between finitely cocomplete `k`-linear categories is
`k`-linear and right exact (preserves all finite colimits). -/
def IsRexLinear (k : Type u) [Field k] {C D : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D] (G : C ⥤ D) : Prop :=
  ∃ (_ : G.Additive), G.Linear k ∧ PreservesFiniteColimits G

/-- Predicate that a functor `H : C × D ⥤ E` is `k`-linear and right exact in each variable. -/
def IsRexBilinear (k : Type u) [Field k] {C D E : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory E] [Preadditive E] [Linear k E] (H : C × D ⥤ E) : Prop :=
  (∀ c : C, IsRexLinear k (CategoryTheory.Prod.sectR c D ⋙ H)) ∧
    (∀ d : D, IsRexLinear k (CategoryTheory.Prod.sectL C d ⋙ H))

/-- Precomposition with a `k`-bilinear separately right exact functor `H : C × D ⥤ T`, from the
full subcategory of right exact `k`-linear functors `T ⥤ E` to the full subcategory of
`k`-bilinear separately right exact functors `C × D ⥤ E`. -/
def rexPrecomp (k : Type u) [Field k] {C D T : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C]
    [SmallCategory D] [Preadditive D] [Linear k D]
    [SmallCategory T] [Preadditive T] [Linear k T]
    {H : C × D ⥤ T} (hH : IsRexBilinear k H) (E : Type u)
    [SmallCategory E] [Preadditive E] [Linear k E] :
    ObjectProperty.FullSubcategory (IsRexLinear k (C := T) (D := E)) ⥤
      ObjectProperty.FullSubcategory (IsRexBilinear k (C := C) (D := D) (E := E)) where
  obj G :=
    ⟨H ⋙ G.obj,
      let ⟨hGa, hGl, hGr⟩ := G.property
      ⟨fun c =>
        let ⟨hHa, hHl, hHr⟩ := hH.1 c
        letI : (Prod.sectR c D ⋙ H).Additive := hHa
        letI : (Prod.sectR c D ⋙ H).Linear k := hHl
        letI : PreservesFiniteColimits (Prod.sectR c D ⋙ H) := hHr
        letI : G.obj.Additive := hGa
        letI : G.obj.Linear k := hGl
        letI : PreservesFiniteColimits G.obj := hGr
        letI hca : (Prod.sectR c D ⋙ H ⋙ G.obj).Additive :=
          { map_add := (congrArg G.obj.map (Prod.sectR c D ⋙ H).map_add).trans G.obj.map_add }
        ⟨hca,
         { map_smul := fun {_ _} f r =>
             (congrArg G.obj.map ((Prod.sectR c D ⋙ H).map_smul r f)).trans
               (G.obj.map_smul r _) },
         comp_preservesFiniteColimits (Prod.sectR c D ⋙ H) G.obj⟩,
       fun d =>
        let ⟨hHa, hHl, hHr⟩ := hH.2 d
        letI : (Prod.sectL C d ⋙ H).Additive := hHa
        letI : (Prod.sectL C d ⋙ H).Linear k := hHl
        letI : PreservesFiniteColimits (Prod.sectL C d ⋙ H) := hHr
        letI : G.obj.Additive := hGa
        letI : G.obj.Linear k := hGl
        letI : PreservesFiniteColimits G.obj := hGr
        letI hca : (Prod.sectL C d ⋙ H ⋙ G.obj).Additive :=
          { map_add := (congrArg G.obj.map (Prod.sectL C d ⋙ H).map_add).trans G.obj.map_add }
        ⟨hca,
         { map_smul := fun {_ _} f r =>
             (congrArg G.obj.map ((Prod.sectL C d ⋙ H).map_smul r f)).trans
               (G.obj.map_smul r _) },
         comp_preservesFiniteColimits (Prod.sectL C d ⋙ H) G.obj⟩⟩⟩
  map η := ObjectProperty.homMk (Functor.whiskerLeft H η.hom)

/-- `H : C × D ⥤ T` exhibits the finitely cocomplete `k`-linear small category `T` as the
Kelly-Lopez Franco tensor product `C ⊠_k D` of finitely cocomplete `k`-linear categories
(arXiv:1212.1545, Section 2.1). -/
def IsRexTensorProduct (k : Type u) [Field k] {C D T : Type u}
    [SmallCategory C] [Preadditive C] [Linear k C] [HasFiniteColimits C]
    [SmallCategory D] [Preadditive D] [Linear k D] [HasFiniteColimits D]
    [SmallCategory T] [Preadditive T] [Linear k T] [HasFiniteColimits T]
    (H : C × D ⥤ T) : Prop :=
  ∃ hH : IsRexBilinear k H,
    ∀ (E : Type u) [SmallCategory E] [Preadditive E] [Linear k E] [HasFiniteColimits E],
      (rexPrecomp k hH E).IsEquivalence

/-- Whether for every field `k`, `k`-linear small abelian categories `B, A₀, A₁, A₂`, and exact
`k`-linear functors `F₁ : A₁ ⥤ A₀` and `F₂ : A₂ ⥤ A₀`, the canonical right exact `k`-linear
comparison functor `(A₁ ×_{A₀} A₂) ⊠_k B ⥤ (A₁ ⊠_k B) ×_{(A₀ ⊠_k B)} (A₂ ⊠_k B)` induced by
the universal properties of the pullback and of `⊠_k` is an equivalence of categories. -/
theorem main :
    ∀ (k : Type u) [Field k]
      (B A₀ A₁ A₂ : Type u)
      [SmallCategory B] [Abelian B] [Linear k B]
      [SmallCategory A₀] [Abelian A₀] [Linear k A₀]
      [SmallCategory A₁] [Abelian A₁] [Linear k A₁]
      [SmallCategory A₂] [Abelian A₂] [Linear k A₂]
      (F₁ : A₁ ⥤ A₀) [F₁.Additive] [F₁.Linear k]
        [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
      (F₂ : A₂ ⥤ A₀) [F₂.Additive] [F₂.Linear k]
        [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
      [HasFiniteColimits (CatPullback F₁ F₂)]
      (TP T₀ T₁ T₂ : Type u)
      [SmallCategory TP] [Preadditive TP] [Linear k TP] [HasFiniteColimits TP]
      [SmallCategory T₀] [Preadditive T₀] [Linear k T₀] [HasFiniteColimits T₀]
      [SmallCategory T₁] [Preadditive T₁] [Linear k T₁] [HasFiniteColimits T₁]
      [SmallCategory T₂] [Preadditive T₂] [Linear k T₂] [HasFiniteColimits T₂]
      (HP : CatPullback F₁ F₂ × B ⥤ TP)
      (H₀ : A₀ × B ⥤ T₀) (H₁ : A₁ × B ⥤ T₁) (H₂ : A₂ × B ⥤ T₂),
      IsRexTensorProduct k HP →
      IsRexTensorProduct k H₀ →
      IsRexTensorProduct k H₁ →
      IsRexTensorProduct k H₂ →
      ∀ (G₁ : T₁ ⥤ T₀) [G₁.Additive] [G₁.Linear k] [PreservesFiniteColimits G₁]
        (e₁ : F₁.prod (𝟭 B) ⋙ H₀ ≅ H₁ ⋙ G₁)
        (G₂ : T₂ ⥤ T₀) [G₂.Additive] [G₂.Linear k] [PreservesFiniteColimits G₂]
        (e₂ : F₂.prod (𝟭 B) ⋙ H₀ ≅ H₂ ⋙ G₂)
        (P₁ : TP ⥤ T₁) [P₁.Additive] [P₁.Linear k] [PreservesFiniteColimits P₁]
        (d₁ : (CatPullback.fstFunctor F₁ F₂).prod (𝟭 B) ⋙ H₁ ≅ HP ⋙ P₁)
        (P₂ : TP ⥤ T₂) [P₂.Additive] [P₂.Linear k] [PreservesFiniteColimits P₂]
        (d₂ : (CatPullback.sndFunctor F₁ F₂).prod (𝟭 B) ⋙ H₂ ≅ HP ⋙ P₂)
        (α : P₁ ⋙ G₁ ≅ P₂ ⋙ G₂),
        (∀ (X : CatPullback F₁ F₂) (b : B),
          G₁.map (d₁.hom.app (X, b)) ≫ α.hom.app (HP.obj (X, b)) =
            e₁.inv.app (X.fst, b) ≫
              H₀.map ((X.iso.hom, 𝟙 b) : (F₁.obj X.fst, b) ⟶ (F₂.obj X.snd, b)) ≫
              e₂.hom.app (X.snd, b) ≫ G₂.map (d₂.hom.app (X, b))) →
        (CatPullback.lift P₁ P₂ α).IsEquivalence := by
  sorry

end OMA.S_mo_173619
