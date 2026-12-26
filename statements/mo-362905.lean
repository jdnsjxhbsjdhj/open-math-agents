import Mathlib

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace OMA.S_mo_362905

noncomputable abbrev overEtaleTopology (S : Scheme.{u}) : GrothendieckTopology (Over S) :=
  S.overGrothendieckTopology @Etale

def HasSchematicEqualizer {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (T : Over S) (a b : F.obj (op T)),
    ∃ (Z : Over S) (g : Z ⟶ T),
      F.map g.op a = F.map g.op b ∧
      ∀ (W : Over S) (h : W ⟶ T),
        F.map h.op a = F.map h.op b →
        ∃! k : W ⟶ Z, k ≫ g = h

def IsSchematicEtaleSurjAtlas {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
    (U : Over S) (u₀ : F.obj (op U)) : Prop :=
  ∀ (T : Over S) (y : F.obj (op T)),
    ∃ (Z : Over S) (p₁ : Z ⟶ U) (p₂ : Z ⟶ T),
      Etale p₂.left ∧ Function.Surjective p₂.left.base ∧
      F.map p₁.op u₀ = F.map p₂.op y ∧
      ∀ (W : Over S) (q₁ : W ⟶ U) (q₂ : W ⟶ T),
        F.map q₁.op u₀ = F.map q₂.op y →
        ∃! k : W ⟶ Z, k ≫ p₁ = q₁ ∧ k ≫ p₂ = q₂

def IsAlgebraicSpace {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) : Prop :=
  Presieve.IsSheaf (overEtaleTopology S) F ∧
  HasSchematicEqualizer F ∧
  ∃ (U : Over S) (u₀ : F.obj (op U)), IsSchematicEtaleSurjAtlas F U u₀

noncomputable abbrev fibPullbackObj {𝒮 : Type (u + 1)} [Category.{u} 𝒮]
    {𝒳 : Type (u + 1)} [Category.{u} 𝒳] (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {a : 𝒳} {T U : 𝒮} (ha : p.obj a = U) (f : T ⟶ U) : 𝒳 :=
  Functor.IsPreFibered.pullbackObj (p := p) ha f

noncomputable abbrev fibPullbackMap {𝒮 : Type (u + 1)} [Category.{u} 𝒮]
    {𝒳 : Type (u + 1)} [Category.{u} 𝒳] (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {a : 𝒳} {T U : 𝒮} (ha : p.obj a = U) (f : T ⟶ U) :
    fibPullbackObj p ha f ⟶ a :=
  Functor.IsPreFibered.pullbackMap (p := p) ha f

noncomputable def fibRebase {𝒮 : Type (u + 1)} [Category.{u} 𝒮]
    {𝒳 : Type (u + 1)} [Category.{u} 𝒳] (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {a : 𝒳} {T' T U : 𝒮} (ha : p.obj a = U) (f : T ⟶ U) (h : T' ⟶ T) :
    fibPullbackObj p ha (h ≫ f) ⟶ fibPullbackObj p ha f :=
  Functor.IsStronglyCartesian.map p f (fibPullbackMap p ha f)
    (g := h) (f' := h ≫ f) rfl (fibPullbackMap p ha (h ≫ f))

noncomputable def fibPullbackHom {𝒮 : Type (u + 1)} [Category.{u} 𝒮]
    {𝒳 : Type (u + 1)} [Category.{u} 𝒳] (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {a b : 𝒳} {T' T : 𝒮} (ha : p.obj a = T) (hb : p.obj b = T)
    (α : a ⟶ b) (hα : p.IsHomLift (𝟙 T) α) (h : T' ⟶ T) :
    fibPullbackObj p ha h ⟶ fibPullbackObj p hb h :=
  letI : p.IsHomLift (𝟙 T) α := hα
  letI : p.IsHomLift (h ≫ 𝟙 T) (fibPullbackMap p ha h ≫ α) := inferInstance
  Functor.IsStronglyCartesian.map p h (fibPullbackMap p hb h) (g := 𝟙 T')
    ((Category.comp_id h).trans (Category.id_comp h).symm)
    (fibPullbackMap p ha h ≫ α)

structure TwoFiberProdPt {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) [p.IsFibered] (x y : 𝒳) (T : Over S) : Type u where
  fst : T ⟶ p.obj x
  snd : T ⟶ p.obj y
  hom : fibPullbackObj p rfl fst ⟶ fibPullbackObj p rfl snd
  isLift : p.IsHomLift (𝟙 T) hom

noncomputable def TwoFiberProdPt.pullback {S : Scheme.{u}} {𝒳 : Type (u + 1)}
    [Category.{u} 𝒳] (p : 𝒳 ⥤ Over S) [p.IsFibered]
    {x y : 𝒳} {T' T : Over S} (w : TwoFiberProdPt p x y T) (h : T' ⟶ T) :
    TwoFiberProdPt p x y T' where
  fst := h ≫ w.fst
  snd := h ≫ w.snd
  hom :=
    letI : p.IsHomLift h (fibRebase p rfl w.fst h) :=
      Functor.IsStronglyCartesian.map_isHomLift p w.fst (fibPullbackMap p rfl w.fst)
        (g := h) (f' := h ≫ w.fst) rfl (fibPullbackMap p rfl (h ≫ w.fst))
    letI : p.IsHomLift (𝟙 T) w.hom := w.isLift
    letI : p.IsHomLift (h ≫ 𝟙 T) (fibRebase p rfl w.fst h ≫ w.hom) := inferInstance
    letI : p.IsHomLift ((h ≫ 𝟙 T) ≫ w.snd)
        ((fibRebase p rfl w.fst h ≫ w.hom) ≫ fibPullbackMap p rfl w.snd) := inferInstance
    Functor.IsStronglyCartesian.map p (h ≫ w.snd) (fibPullbackMap p rfl (h ≫ w.snd)) (g := 𝟙 T')
      ((congr_arg (· ≫ w.snd) (Category.comp_id h)).trans (Category.id_comp (h ≫ w.snd)).symm)
      ((fibRebase p rfl w.fst h ≫ w.hom) ≫ fibPullbackMap p rfl w.snd)
  isLift :=
    letI : p.IsHomLift h (fibRebase p rfl w.fst h) :=
      Functor.IsStronglyCartesian.map_isHomLift p w.fst (fibPullbackMap p rfl w.fst)
        (g := h) (f' := h ≫ w.fst) rfl (fibPullbackMap p rfl (h ≫ w.fst))
    letI : p.IsHomLift (𝟙 T) w.hom := w.isLift
    letI : p.IsHomLift (h ≫ 𝟙 T) (fibRebase p rfl w.fst h ≫ w.hom) := inferInstance
    letI : p.IsHomLift ((h ≫ 𝟙 T) ≫ w.snd)
        ((fibRebase p rfl w.fst h ≫ w.hom) ≫ fibPullbackMap p rfl w.snd) := inferInstance
    Functor.IsStronglyCartesian.map_isHomLift p (h ≫ w.snd) (fibPullbackMap p rfl (h ≫ w.snd))
      (g := 𝟙 T')
      ((congr_arg (· ≫ w.snd) (Category.comp_id h)).trans (Category.id_comp (h ≫ w.snd)).symm)
      ((fibRebase p rfl w.fst h ≫ w.hom) ≫ fibPullbackMap p rfl w.snd)

def IsTwoFiberRepresentedBy {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) [p.IsFibered] (x y : 𝒳) (F : (Over S)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ e : ∀ T : Over S, F.obj (op T) ≃ TwoFiberProdPt p x y T,
    ∀ ⦃T' T : Over S⦄ (h : T' ⟶ T) (q : F.obj (op T)),
      e T' (F.map h.op q) = (e T q).pullback p h

def IsTwoFiberEtaleSurjAtlas {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) [p.IsFibered] (x y : 𝒳)
    (U : Over S) (u₀ : TwoFiberProdPt p x y U) : Prop :=
  ∀ (T : Over S) (v : TwoFiberProdPt p x y T),
    ∃ (Z : Over S) (p₁ : Z ⟶ U) (p₂ : Z ⟶ T),
      Etale p₂.left ∧ Function.Surjective p₂.left.base ∧
      u₀.pullback p p₁ = v.pullback p p₂ ∧
      ∀ (W : Over S) (q₁ : W ⟶ U) (q₂ : W ⟶ T),
        u₀.pullback p q₁ = v.pullback p q₂ →
        ∃! k : W ⟶ Z, k ≫ p₁ = q₁ ∧ k ≫ p₂ = q₂

def IsSmoothOverStack {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) [p.IsFibered] (x : 𝒳) : Prop :=
  ∀ y : 𝒳, ∃ (U : Over S) (u₀ : TwoFiberProdPt p x y U),
    IsTwoFiberEtaleSurjAtlas p x y U u₀ ∧ Smooth u₀.snd.left

def IsSmoothSurjectiveOverStack {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) [p.IsFibered] (x : 𝒳) : Prop :=
  ∀ y : 𝒳, ∃ (U : Over S) (u₀ : TwoFiberProdPt p x y U),
    IsTwoFiberEtaleSurjAtlas p x y U u₀ ∧
    Smooth u₀.snd.left ∧ Function.Surjective u₀.snd.left.base

def IsOverEtaleCover {S : Scheme.{u}} {U : Over S} {ι : Type u}
    {V : ι → Over S} (g : ∀ i, V i ⟶ U) : Prop :=
  (∀ i, Etale (g i).left) ∧ ⋃ i, Set.range (g i).left.base = Set.univ

def HasIsomDescent {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) [p.IsFibered] : Prop :=
  ∀ (U : Over S) (x y : 𝒳) (hx : p.obj x = U) (hy : p.obj y = U)
    (ι : Type u) (V : ι → Over S) (g : ∀ i, V i ⟶ U),
    IsOverEtaleCover g →
    ∀ (α : ∀ i, fibPullbackObj p hx (g i) ⟶ fibPullbackObj p hy (g i)),
      (∀ i, p.IsHomLift (𝟙 (V i)) (α i)) →
      (∀ (i j : ι) (W : Over S) (q₁ : W ⟶ V i) (q₂ : W ⟶ V j),
        q₁ ≫ g i = q₂ ≫ g j →
        ∀ (z : 𝒳) (φ₁ : z ⟶ fibPullbackObj p hx (g i))
          (φ₂ : z ⟶ fibPullbackObj p hx (g j)),
          p.IsHomLift q₁ φ₁ → p.IsHomLift q₂ φ₂ →
          φ₁ ≫ fibPullbackMap p hx (g i) = φ₂ ≫ fibPullbackMap p hx (g j) →
          (φ₁ ≫ α i) ≫ fibPullbackMap p hy (g i) =
            (φ₂ ≫ α j) ≫ fibPullbackMap p hy (g j)) →
      ∃! β : Σ' f : x ⟶ y, p.IsHomLift (𝟙 U) f,
        ∀ i, fibPullbackHom p hx hy β.1 β.2 (g i) = α i

def HasEffectiveObjectDescent {S : Scheme.{u}} {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
    (p : 𝒳 ⥤ Over S) [p.IsFibered] : Prop :=
  ∀ (U : Over S) (ι : Type u) (V : ι → Over S) (g : ∀ i, V i ⟶ U),
    IsOverEtaleCover g →
    ∀ (x : ι → 𝒳) (hx : ∀ i, p.obj (x i) = V i)
      (θ : ∀ i j,
        fibPullbackObj p (hx i) (pullback.fst (g i) (g j)) ⟶
          fibPullbackObj p (hx j) (pullback.snd (g i) (g j))),
      (∀ i j, p.IsHomLift (𝟙 (pullback (g i) (g j))) (θ i j)) →
      (∀ (i j k : ι) (W : Over S) (q₁ : W ⟶ V i) (q₂ : W ⟶ V j) (q₃ : W ⟶ V k)
        (h₁₂ : q₁ ≫ g i = q₂ ≫ g j) (h₂₃ : q₂ ≫ g j = q₃ ≫ g k)
        (a₁ : 𝒳) (a₂ : 𝒳) (a₃ : 𝒳)
        (ψ₁ : a₁ ⟶ fibPullbackObj p (hx i) (pullback.fst (g i) (g j)))
        (ψ₂ : a₂ ⟶ fibPullbackObj p (hx j) (pullback.snd (g i) (g j)))
        (ψ₂' : a₂ ⟶ fibPullbackObj p (hx j) (pullback.fst (g j) (g k)))
        (ψ₃ : a₃ ⟶ fibPullbackObj p (hx k) (pullback.snd (g j) (g k)))
        (ψ₁' : a₁ ⟶ fibPullbackObj p (hx i) (pullback.fst (g i) (g k)))
        (ψ₃' : a₃ ⟶ fibPullbackObj p (hx k) (pullback.snd (g i) (g k))),
        p.IsHomLift (pullback.lift q₁ q₂ h₁₂) ψ₁ →
        p.IsHomLift (pullback.lift q₁ q₂ h₁₂) ψ₂ →
        p.IsHomLift (pullback.lift q₂ q₃ h₂₃) ψ₂' →
        p.IsHomLift (pullback.lift q₂ q₃ h₂₃) ψ₃ →
        p.IsHomLift (pullback.lift q₁ q₃ (h₁₂.trans h₂₃)) ψ₁' →
        p.IsHomLift (pullback.lift q₁ q₃ (h₁₂.trans h₂₃)) ψ₃' →
        ψ₂ ≫ fibPullbackMap p (hx j) (pullback.snd (g i) (g j)) =
          ψ₂' ≫ fibPullbackMap p (hx j) (pullback.fst (g j) (g k)) →
        ψ₁ ≫ fibPullbackMap p (hx i) (pullback.fst (g i) (g j)) =
          ψ₁' ≫ fibPullbackMap p (hx i) (pullback.fst (g i) (g k)) →
        ψ₃ ≫ fibPullbackMap p (hx k) (pullback.snd (g j) (g k)) =
          ψ₃' ≫ fibPullbackMap p (hx k) (pullback.snd (g i) (g k)) →
        ∀ (u₁₂ : a₁ ⟶ a₂) (u₂₃ : a₂ ⟶ a₃),
          p.IsHomLift (𝟙 W) u₁₂ → p.IsHomLift (𝟙 W) u₂₃ →
          u₁₂ ≫ ψ₂ = ψ₁ ≫ θ i j → u₂₃ ≫ ψ₃ = ψ₂' ≫ θ j k →
          (u₁₂ ≫ u₂₃) ≫ ψ₃' = ψ₁' ≫ θ i k) →
      ∃ (x₀ : 𝒳) (π : ∀ i, x i ⟶ x₀),
        p.obj x₀ = U ∧
        (∀ i, p.IsHomLift (g i) (π i)) ∧
        ∀ i j, (fibPullbackMap p (hx i) (pullback.fst (g i) (g j))) ≫ π i =
          θ i j ≫ fibPullbackMap p (hx j) (pullback.snd (g i) (g j)) ≫ π j

structure AlgebraicStack (S : Scheme.{u}) where
  Cat : Type (u + 1)
  [instCat : Category.{u} Cat]
  proj : Cat ⥤ Over S
  [instFibered : proj.IsFibered]
  isGroupoidFibered :
    ∀ ⦃R T : Over S⦄ ⦃a b : Cat⦄ (g : R ⟶ T) (φ : a ⟶ b),
      proj.IsHomLift g φ → proj.IsStronglyCartesian g φ
  isomDescent : HasIsomDescent proj
  objectDescent : HasEffectiveObjectDescent proj
  diagonalRepresentable :
    ∀ x y : Cat, ∃ F : (Over S)ᵒᵖ ⥤ Type u,
      IsTwoFiberRepresentedBy proj x y F ∧ IsAlgebraicSpace F
  hasSmoothAtlas : ∃ x : Cat, IsSmoothSurjectiveOverStack proj x

instance instCategoryAlgebraicStackCat {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S) :
    Category.{u} 𝒳.Cat :=
  𝒳.instCat

instance instIsFiberedAlgebraicStackProj {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S) :
    𝒳.proj.IsFibered :=
  𝒳.instFibered

structure LisEt {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S) : Type (u + 1) where
  obj : 𝒳.Cat
  smooth : IsSmoothOverStack 𝒳.proj obj

instance instCategoryLisEt {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S) :
    Category.{u} (LisEt 𝒳) where
  Hom x y := x.obj ⟶ y.obj
  id x := 𝟙 x.obj
  comp f g := f ≫ g

noncomputable abbrev LisEt.overObj {S : Scheme.{u}} {𝒳 : AlgebraicStack.{u} S}
    (x : LisEt 𝒳) : Over S :=
  𝒳.proj.obj x.obj

noncomputable abbrev LisEt.scheme {S : Scheme.{u}} {𝒳 : AlgebraicStack.{u} S}
    (x : LisEt 𝒳) : Scheme.{u} :=
  x.overObj.left

noncomputable abbrev LisEt.schemeHom {S : Scheme.{u}} {𝒳 : AlgebraicStack.{u} S}
    {x y : LisEt 𝒳} (φ : x ⟶ y) : x.scheme ⟶ y.scheme :=
  (𝒳.proj.map φ).left

def lisseEtalePrecoverage {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S) :
    Precoverage (LisEt 𝒳) where
  coverings x :=
    { R | (∀ ⦃z : LisEt 𝒳⦄ (g : z ⟶ x), R g → Etale (LisEt.schemeHom g)) ∧
      ∀ p : x.scheme, ∃ (z : LisEt 𝒳) (g : z ⟶ x), R g ∧ p ∈ Set.range (LisEt.schemeHom g).base }

noncomputable def lisseEtaleTopology {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S) :
    GrothendieckTopology (LisEt 𝒳) :=
  (lisseEtalePrecoverage 𝒳).toGrothendieck

noncomputable def etaleOverHom {S : Scheme.{u}} {𝒳 : AlgebraicStack.{u} S}
    (x : LisEt 𝒳) (W : x.scheme.Etale) :
    Over.mk (W.hom ≫ x.overObj.hom) ⟶ x.overObj :=
  Over.homMk W.hom rfl

noncomputable def etaleOverMap {S : Scheme.{u}} {𝒳 : AlgebraicStack.{u} S}
    (x : LisEt 𝒳) {W₁ W₂ : x.scheme.Etale} (g : W₁ ⟶ W₂) :
    Over.mk (W₁.hom ≫ x.overObj.hom) ⟶ Over.mk (W₂.hom ≫ x.overObj.hom) :=
  Over.homMk g.left
    ((Category.assoc g.left W₂.hom x.overObj.hom).symm.trans
      (congr_arg (· ≫ x.overObj.hom) (MorphismProperty.Over.w g)))

structure EtaleChartFunctor {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S) (x : LisEt 𝒳) where
  functor : x.scheme.Etale ⥤ LisEt 𝒳
  lift : ∀ W : x.scheme.Etale, (functor.obj W).obj ⟶ x.obj
  isLift : ∀ W : x.scheme.Etale, 𝒳.proj.IsHomLift (etaleOverHom x W) (lift W)
  map_isLift : ∀ ⦃W₁ W₂ : x.scheme.Etale⦄ (g : W₁ ⟶ W₂),
    𝒳.proj.IsHomLift (etaleOverMap x g)
      (functor.map g : (functor.obj W₁).obj ⟶ (functor.obj W₂).obj)
  natural : ∀ ⦃W₁ W₂ : x.scheme.Etale⦄ (g : W₁ ⟶ W₂),
    (functor.map g : (functor.obj W₁).obj ⟶ (functor.obj W₂).obj) ≫ lift W₂ = lift W₁

noncomputable abbrev etaleBaseChange {U V : Scheme.{u}} (f : U ⟶ V) : V.Etale ⥤ U.Etale :=
  letI : MorphismProperty.HasPullbacksAlong (@Etale) f := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) f :=
    ⟨fun hpb hP => MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hP⟩
  MorphismProperty.Over.pullback (P := @Etale) (Q := ⊤) f

noncomputable def chartBaseChangeLift {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S)
    {x y : LisEt 𝒳} (φ : x ⟶ y)
    (ιx : EtaleChartFunctor 𝒳 x) (ιy : EtaleChartFunctor 𝒳 y)
    (W : y.scheme.Etale) :
    (ιx.functor.obj ((etaleBaseChange (LisEt.schemeHom φ)).obj W)).obj ⟶
      (ιy.functor.obj W).obj :=
  let f : x.scheme ⟶ y.scheme := LisEt.schemeHom φ
  let WU : x.scheme.Etale := (etaleBaseChange f).obj W
  have h1 : (pullback.fst W.hom f ≫ W.hom) ≫ y.overObj.hom =
      (pullback.snd W.hom f ≫ f) ≫ y.overObj.hom :=
    congr_arg (· ≫ y.overObj.hom) pullback.condition
  have h2 : pullback.fst W.hom f ≫ W.hom ≫ y.overObj.hom =
      pullback.snd W.hom f ≫ x.overObj.hom :=
    (Category.assoc (pullback.fst W.hom f) W.hom y.overObj.hom).symm.trans
      (h1.trans ((Category.assoc (pullback.snd W.hom f) f y.overObj.hom).trans
        (congr_arg (pullback.snd W.hom f ≫ ·) (Over.w (𝒳.proj.map φ)))))
  let p₁ : Over.mk (WU.hom ≫ x.overObj.hom) ⟶ Over.mk (W.hom ≫ y.overObj.hom) :=
    Over.homMk (pullback.fst W.hom f) h2
  have hcomm : etaleOverHom x WU ≫ 𝒳.proj.map φ = p₁ ≫ etaleOverHom y W :=
    Over.OverMorphism.ext pullback.condition.symm
  letI : 𝒳.proj.IsHomLift (etaleOverHom x WU) (ιx.lift WU) := ιx.isLift WU
  letI : 𝒳.proj.IsStronglyCartesian (etaleOverHom y W) (ιy.lift W) :=
    𝒳.isGroupoidFibered (etaleOverHom y W) (ιy.lift W) (ιy.isLift W)
  letI : 𝒳.proj.IsHomLift (etaleOverHom x WU ≫ 𝒳.proj.map φ) (ιx.lift WU ≫ φ) :=
    inferInstance
  Functor.IsStronglyCartesian.map 𝒳.proj (etaleOverHom y W) (ιy.lift W) (g := p₁)
    hcomm (ιx.lift WU ≫ φ)

def IsChartTransition {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S)
    (𝒜 : Sheaf (lisseEtaleTopology 𝒳) CommRingCat.{u})
    {x y : LisEt 𝒳} (φ : x ⟶ y)
    (ιx : EtaleChartFunctor 𝒳 x) (ιy : EtaleChartFunctor 𝒳 y)
    (τ : ιy.functor.op ⋙ 𝒜.obj ⟶
      (etaleBaseChange (LisEt.schemeHom φ)).op ⋙ ιx.functor.op ⋙ 𝒜.obj) : Prop :=
  ∀ W : y.scheme.Etale,
    τ.app (op W) = 𝒜.obj.map (op (chartBaseChangeLift 𝒳 φ ιx ιy W))

def IsEtaleInverseImage {U V : Scheme.{u}} (f : U ⟶ V)
    (ℬ : Sheaf V.smallEtaleTopology CommRingCat.{u})
    (ℱ : Sheaf U.smallEtaleTopology CommRingCat.{u})
    (η : ℬ.obj ⟶ (etaleBaseChange f).op ⋙ ℱ.obj) : Prop :=
  ∀ (𝒢 : Sheaf U.smallEtaleTopology CommRingCat.{u})
    (α : ℬ.obj ⟶ (etaleBaseChange f).op ⋙ 𝒢.obj),
    ∃! β : ℱ ⟶ 𝒢, η ≫ Functor.whiskerLeft (etaleBaseChange f).op β.hom = α

noncomputable abbrev etaleStalk {U : Scheme.{u}}
    (ℛ : Sheaf U.smallEtaleTopology CommRingCat.{u})
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) : CommRingCat.{u} :=
  ((Scheme.pointSmallEtale x).sheafFiber (A := CommRingCat.{u})).obj ℛ

noncomputable def etaleStalkRingHom {U : Scheme.{u}}
    {ℛ 𝒮 : Sheaf U.smallEtaleTopology CommRingCat.{u}} (θ : ℛ ⟶ 𝒮)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U) :
    (etaleStalk ℛ x : Type u) →+* (etaleStalk 𝒮 x : Type u) :=
  (((Scheme.pointSmallEtale x).sheafFiber (A := CommRingCat.{u})).map θ).hom

def IsFlatEtaleRingHom {U : Scheme.{u}}
    {ℛ 𝒮 : Sheaf U.smallEtaleTopology CommRingCat.{u}} (θ : ℛ ⟶ 𝒮) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U),
    (etaleStalkRingHom θ x).Flat

def IsFaithfullyFlatEtaleRingHom {U : Scheme.{u}}
    {ℛ 𝒮 : Sheaf U.smallEtaleTopology CommRingCat.{u}} (θ : ℛ ⟶ 𝒮) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U),
    letI : Algebra (etaleStalk ℛ x : Type u) (etaleStalk 𝒮 x : Type u) :=
      (etaleStalkRingHom θ x).toAlgebra
    Module.FaithfullyFlat (etaleStalk ℛ x : Type u) (etaleStalk 𝒮 x : Type u)

def IsFlatSheafOfRingsOlsson {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S)
    (𝒜 : Sheaf (lisseEtaleTopology 𝒳) CommRingCat.{u}) : Prop :=
  ∀ ⦃x y : LisEt 𝒳⦄ (φ : x ⟶ y), Smooth (LisEt.schemeHom φ) →
    ∀ (ιx : EtaleChartFunctor 𝒳 x) (ιy : EtaleChartFunctor 𝒳 y)
      (hV : Presheaf.IsSheaf y.scheme.smallEtaleTopology (ιy.functor.op ⋙ 𝒜.obj))
      (hU : Presheaf.IsSheaf x.scheme.smallEtaleTopology (ιx.functor.op ⋙ 𝒜.obj))
      (τ : ιy.functor.op ⋙ 𝒜.obj ⟶
        (etaleBaseChange (LisEt.schemeHom φ)).op ⋙ ιx.functor.op ⋙ 𝒜.obj)
      (ℱ : Sheaf x.scheme.smallEtaleTopology CommRingCat.{u})
      (η : ιy.functor.op ⋙ 𝒜.obj ⟶ (etaleBaseChange (LisEt.schemeHom φ)).op ⋙ ℱ.obj)
      (θ : ℱ ⟶ ⟨ιx.functor.op ⋙ 𝒜.obj, hU⟩),
      IsChartTransition 𝒳 𝒜 φ ιx ιy τ →
      IsEtaleInverseImage (LisEt.schemeHom φ) ⟨ιy.functor.op ⋙ 𝒜.obj, hV⟩ ℱ η →
      η ≫ Functor.whiskerLeft (etaleBaseChange (LisEt.schemeHom φ)).op θ.hom = τ →
      IsFaithfullyFlatEtaleRingHom θ

def IsFlatSheafOfRingsLMB {S : Scheme.{u}} (𝒳 : AlgebraicStack.{u} S)
    (𝒜 : Sheaf (lisseEtaleTopology 𝒳) CommRingCat.{u}) : Prop :=
  ∀ ⦃x y : LisEt 𝒳⦄ (φ : x ⟶ y), Smooth (LisEt.schemeHom φ) →
    ∀ (ιx : EtaleChartFunctor 𝒳 x) (ιy : EtaleChartFunctor 𝒳 y)
      (hV : Presheaf.IsSheaf y.scheme.smallEtaleTopology (ιy.functor.op ⋙ 𝒜.obj))
      (hU : Presheaf.IsSheaf x.scheme.smallEtaleTopology (ιx.functor.op ⋙ 𝒜.obj))
      (τ : ιy.functor.op ⋙ 𝒜.obj ⟶
        (etaleBaseChange (LisEt.schemeHom φ)).op ⋙ ιx.functor.op ⋙ 𝒜.obj)
      (ℱ : Sheaf x.scheme.smallEtaleTopology CommRingCat.{u})
      (η : ιy.functor.op ⋙ 𝒜.obj ⟶ (etaleBaseChange (LisEt.schemeHom φ)).op ⋙ ℱ.obj)
      (θ : ℱ ⟶ ⟨ιx.functor.op ⋙ 𝒜.obj, hU⟩),
      IsChartTransition 𝒳 𝒜 φ ιx ιy τ →
      IsEtaleInverseImage (LisEt.schemeHom φ) ⟨ιy.functor.op ⋙ 𝒜.obj, hV⟩ ℱ η →
      η ≫ Functor.whiskerLeft (etaleBaseChange (LisEt.schemeHom φ)).op θ.hom = τ →
      IsFlatEtaleRingHom θ

theorem main :
    ∀ (S : Scheme.{u}) (𝒳 : AlgebraicStack.{u} S)
      (𝒜 : Sheaf (lisseEtaleTopology 𝒳) CommRingCat.{u}),
      IsFlatSheafOfRingsOlsson 𝒳 𝒜 ↔ IsFlatSheafOfRingsLMB 𝒳 𝒜 := by
  sorry

end OMA.S_mo_362905
