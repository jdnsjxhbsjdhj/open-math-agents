import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Sites.Coherent.Basic
import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Stack completions in realizability toposes

MathOverflow question 393526 (asked by Mike Shulman):
<https://mathoverflow.net/questions/393526>

A regular category `ℰ` (in particular any elementary topos) satisfies the *axiom of stack
completions* (ASC) if every internal category in `ℰ` admits a weak equivalence to an internal
category whose externalization is a stack for the regular Grothendieck topology of `ℰ` (Bunge and
Hermida, *Pseudomonadicity and 2-stack completions*). This holds in every Grothendieck topos. The
question asks whether realizability toposes also satisfy ASC.

We formalize internal categories, their externalizations as pseudofunctors to `Cat`, internal
functors, internal weak equivalences (internally fully faithful and internally essentially
surjective with respect to `CategoryTheory.regularTopology`), internal stacks via
`CategoryTheory.Pseudofunctor.IsStack`, partial combinatory algebras (PCAs), and the
realizability topos `RealizabilityTopos P` of partial equivalence relations and functional
relations over a PCA `P` (Hyland, *The effective topos*; van Oosten, *Realizability: An
Introduction to its Categorical Side*).
-/

namespace OMA.S_mo_393526

open CategoryTheory

universe u v

/-- An internal category in a category `ℰ`, with composition in diagrammatic order. -/
structure InternalCategory (ℰ : Type u) [Category.{v} ℰ] where
  obj : ℰ
  hom : ℰ
  dom : hom ⟶ obj
  cod : hom ⟶ obj
  idMor : obj ⟶ hom
  compObj : ℰ
  fst : compObj ⟶ hom
  snd : compObj ⟶ hom
  comp : compObj ⟶ hom
  composable : IsPullback fst snd cod dom
  id_dom : idMor ≫ dom = 𝟙 obj
  id_cod : idMor ≫ cod = 𝟙 obj
  comp_dom : comp ≫ dom = fst ≫ dom
  comp_cod : comp ≫ cod = snd ≫ cod
  id_comp : ∀ {T : ℰ} (f : T ⟶ hom) (p : T ⟶ compObj),
    p ≫ fst = f ≫ dom ≫ idMor → p ≫ snd = f → p ≫ comp = f
  comp_id : ∀ {T : ℰ} (f : T ⟶ hom) (p : T ⟶ compObj),
    p ≫ fst = f → p ≫ snd = f ≫ cod ≫ idMor → p ≫ comp = f
  assoc : ∀ {T : ℰ} (f g h : T ⟶ hom) (fg gh fgh₁ fgh₂ : T ⟶ compObj),
    fg ≫ fst = f → fg ≫ snd = g → gh ≫ fst = g → gh ≫ snd = h →
    fgh₁ ≫ fst = fg ≫ comp → fgh₁ ≫ snd = h →
    fgh₂ ≫ fst = f → fgh₂ ≫ snd = gh ≫ comp →
    fgh₁ ≫ comp = fgh₂ ≫ comp

/-- Objects of the fiber over `X` of the externalization of an internal category `C`. -/
structure ExtObj {ℰ : Type u} [Category.{v} ℰ] (C : InternalCategory ℰ) (X : ℰ) : Type v where
  ofHom ::
  hom : X ⟶ C.obj

/-- Morphisms in the fiber over `X` of the externalization of an internal category `C`. -/
structure ExtHom {ℰ : Type u} [Category.{v} ℰ] (C : InternalCategory ℰ) {X : ℰ}
    (x y : ExtObj C X) : Type v where
  mor : X ⟶ C.hom
  mor_dom : mor ≫ C.dom = x.hom
  mor_cod : mor ≫ C.cod = y.hom

/-- The category structure on the fiber `ExtObj C X` of the externalization of `C`. -/
noncomputable instance instCategoryExtObj {ℰ : Type u} [Category.{v} ℰ]
    (C : InternalCategory ℰ) (X : ℰ) : Category.{v} (ExtObj C X) :=
  let homExt : ∀ {x y : ExtObj C X} {f g : ExtHom C x y}, f.mor = g.mor → f = g
    | _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
  { Hom := fun x y => ExtHom C x y
    id := fun x =>
      { mor := x.hom ≫ C.idMor
        mor_dom := (Category.assoc x.hom C.idMor C.dom).trans
          ((congrArg (x.hom ≫ ·) C.id_dom).trans (Category.comp_id x.hom))
        mor_cod := (Category.assoc x.hom C.idMor C.cod).trans
          ((congrArg (x.hom ≫ ·) C.id_cod).trans (Category.comp_id x.hom)) }
    comp := fun f g =>
      let p := C.composable.lift f.mor g.mor (f.mor_cod.trans g.mor_dom.symm)
      { mor := p ≫ C.comp
        mor_dom := (Category.assoc p C.comp C.dom).trans
          ((congrArg (p ≫ ·) C.comp_dom).trans
            ((Category.assoc p C.fst C.dom).symm.trans
              ((congrArg (· ≫ C.dom) (C.composable.lift_fst _ _ _)).trans f.mor_dom)))
        mor_cod := (Category.assoc p C.comp C.cod).trans
          ((congrArg (p ≫ ·) C.comp_cod).trans
            ((Category.assoc p C.snd C.cod).symm.trans
              ((congrArg (· ≫ C.cod) (C.composable.lift_snd _ _ _)).trans g.mor_cod))) }
    id_comp := fun f => homExt (C.id_comp f.mor _
      ((C.composable.lift_fst _ _ _).trans
        ((congrArg (· ≫ C.idMor) f.mor_dom.symm).trans (Category.assoc f.mor C.dom C.idMor)))
      (C.composable.lift_snd _ _ _))
    comp_id := fun f => homExt (C.comp_id f.mor _
      (C.composable.lift_fst _ _ _)
      ((C.composable.lift_snd _ _ _).trans
        ((congrArg (· ≫ C.idMor) f.mor_cod.symm).trans (Category.assoc f.mor C.cod C.idMor))))
    assoc := fun f g h => homExt (C.assoc f.mor g.mor h.mor _ _ _ _
      (C.composable.lift_fst _ _ _) (C.composable.lift_snd _ _ _)
      (C.composable.lift_fst _ _ _) (C.composable.lift_snd _ _ _)
      (C.composable.lift_fst _ _ _) (C.composable.lift_snd _ _ _)
      (C.composable.lift_fst _ _ _) (C.composable.lift_snd _ _ _)) }

/-- Reindexing functor between fibers of the externalization of `C` along `u : Y ⟶ X`. -/
noncomputable def reindex {ℰ : Type u} [Category.{v} ℰ] (C : InternalCategory ℰ)
    {X Y : ℰ} (u : Y ⟶ X) : ExtObj C X ⥤ ExtObj C Y :=
  let homExt : ∀ {x y : ExtObj C Y} {f g : ExtHom C x y}, f.mor = g.mor → f = g
    | _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
  { obj := fun x => ⟨u ≫ x.hom⟩
    map := fun f =>
      { mor := u ≫ f.mor
        mor_dom := (Category.assoc u f.mor C.dom).trans (congrArg (u ≫ ·) f.mor_dom)
        mor_cod := (Category.assoc u f.mor C.cod).trans (congrArg (u ≫ ·) f.mor_cod) }
    map_id := fun x => homExt (Category.assoc u x.hom C.idMor).symm
    map_comp := fun _ _ => homExt
      ((Category.assoc u _ C.comp).symm.trans (congrArg (· ≫ C.comp) (C.composable.hom_ext
        ((Category.assoc u _ C.fst).trans ((congrArg (u ≫ ·) (C.composable.lift_fst _ _ _)).trans
          (C.composable.lift_fst _ _ _).symm))
        ((Category.assoc u _ C.snd).trans ((congrArg (u ≫ ·) (C.composable.lift_snd _ _ _)).trans
          (C.composable.lift_snd _ _ _).symm))))) }

/-- The externalization `ℰᵒᵖ ⥤ Cat` of an internal category `C` in `ℰ`. -/
noncomputable def externalization {ℰ : Type u} [Category.{v} ℰ]
    (C : InternalCategory ℰ) : ℰᵒᵖ ⥤ Cat.{v, v} :=
  let homExt : ∀ {Y : ℰ} {x y : ExtObj C Y} {f g : ExtHom C x y}, f.mor = g.mor → f = g
    | _, _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
  let eqMor : ∀ {Y : ℰ} {x y : ExtObj C Y} (h : x = y), (eqToHom h).mor = x.hom ≫ C.idMor
    | _, _, _, rfl => rfl
  let funExt : ∀ {Y : ℰ} {𝒟 : Type v} [Category.{v} 𝒟] {F G : 𝒟 ⥤ ExtObj C Y}
      (_ : ∀ d : 𝒟, F.obj d = G.obj d)
      (_ : ∀ {d₁ d₂ : 𝒟} (f : d₁ ⟶ d₂), (F.map f).mor = (G.map f).mor), F = G :=
    fun {_ _ _ _ G} hobj hmap => CategoryTheory.Functor.ext hobj (fun {d₁ d₂} f => homExt
      ((hmap f).trans
        ((C.comp_id (G.map f).mor _ (C.composable.lift_fst _ _ _)
          ((C.composable.lift_snd _ _ _).trans
            ((eqMor (hobj d₂).symm).trans
              ((congrArg (· ≫ C.idMor) (G.map f).mor_cod.symm).trans
                (Category.assoc (G.map f).mor C.cod C.idMor))))).symm.trans
          (C.id_comp _ _
            ((C.composable.lift_fst _ _ _).trans
              ((eqMor (hobj d₁)).trans
                ((congrArg (· ≫ C.idMor) (congrArg ExtObj.hom (hobj d₁))).trans
                  ((congrArg (· ≫ C.idMor)
                    ((G.map f ≫ eqToHom (hobj d₂).symm).mor_dom).symm).trans
                    (Category.assoc _ C.dom C.idMor)))))
            (C.composable.lift_snd _ _ _)).symm)))
  { obj := fun X => Cat.of (ExtObj C X.unop)
    map := fun u => (reindex C u.unop).toCatHom
    map_id := fun _ => congrArg Functor.toCatHom (funExt
      (fun x => congrArg ExtObj.ofHom (Category.id_comp x.hom))
      (fun f => Category.id_comp f.mor))
    map_comp := fun u v => congrArg Functor.toCatHom (funExt
      (fun x => congrArg ExtObj.ofHom (Category.assoc v.unop u.unop x.hom))
      (fun f => Category.assoc v.unop u.unop f.mor)) }

/-- An internal functor between internal categories in `ℰ`. -/
structure InternalFunctor {ℰ : Type u} [Category.{v} ℰ]
    (C D : InternalCategory ℰ) where
  onObj : C.obj ⟶ D.obj
  onHom : C.hom ⟶ D.hom
  map_dom : onHom ≫ D.dom = C.dom ≫ onObj
  map_cod : onHom ≫ D.cod = C.cod ≫ onObj
  map_id : C.idMor ≫ onHom = onObj ≫ D.idMor
  map_comp : ∀ {T : ℰ} (p : T ⟶ C.compObj) (q : T ⟶ D.compObj),
    q ≫ D.fst = p ≫ C.fst ≫ onHom → q ≫ D.snd = p ≫ C.snd ≫ onHom →
    p ≫ C.comp ≫ onHom = q ≫ D.comp

/-- Action of an internal functor `F : C → D` on the fiber categories over `X`. -/
noncomputable def mapExt {ℰ : Type u} [Category.{v} ℰ] {C D : InternalCategory ℰ}
    (F : InternalFunctor C D) (X : ℰ) : ExtObj C X ⥤ ExtObj D X :=
  let homExt : ∀ {x y : ExtObj D X} {f g : ExtHom D x y}, f.mor = g.mor → f = g
    | _, _, ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
  { obj := fun x => ⟨x.hom ≫ F.onObj⟩
    map := fun f =>
      { mor := f.mor ≫ F.onHom
        mor_dom := (Category.assoc f.mor F.onHom D.dom).trans
          ((congrArg (f.mor ≫ ·) F.map_dom).trans
            ((Category.assoc f.mor C.dom F.onObj).symm.trans
              (congrArg (· ≫ F.onObj) f.mor_dom)))
        mor_cod := (Category.assoc f.mor F.onHom D.cod).trans
          ((congrArg (f.mor ≫ ·) F.map_cod).trans
            ((Category.assoc f.mor C.cod F.onObj).symm.trans
              (congrArg (· ≫ F.onObj) f.mor_cod))) }
    map_id := fun x => homExt
      ((Category.assoc x.hom C.idMor F.onHom).trans
        ((congrArg (x.hom ≫ ·) F.map_id).trans (Category.assoc x.hom F.onObj D.idMor).symm))
    map_comp := fun f g => homExt
      ((Category.assoc _ C.comp F.onHom).trans (F.map_comp _ _
        ((D.composable.lift_fst _ _ _).trans
          ((congrArg (· ≫ F.onHom) (C.composable.lift_fst f.mor g.mor _).symm).trans
            (Category.assoc _ C.fst F.onHom)))
        ((D.composable.lift_snd _ _ _).trans
          ((congrArg (· ≫ F.onHom) (C.composable.lift_snd f.mor g.mor _).symm).trans
            (Category.assoc _ C.snd F.onHom))))) }

/-- An internal functor `F : C → D` is internally fully faithful if every fiber functor
`mapExt F X` is fully faithful. -/
def IsInternallyFullyFaithful {ℰ : Type u} [Category.{v} ℰ] {C D : InternalCategory ℰ}
    (F : InternalFunctor C D) : Prop :=
  ∀ (X : ℰ) (x y : ExtObj C X), Function.Bijective ((mapExt F X).map (X := x) (Y := y))

/-- An internal functor `F : C → D` is internally essentially surjective if every object in a
fiber of `D` is locally (in the regular topology of `ℰ`) isomorphic to an object in the image
of `F`. -/
def IsInternallyEssSurj {ℰ : Type u} [Category.{v} ℰ] [Preregular ℰ]
    {C D : InternalCategory ℰ} (F : InternalFunctor C D) : Prop :=
  ∀ (X : ℰ) (d : ExtObj D X),
    ({ arrows := fun Y (u : Y ⟶ X) =>
         ∃ c : ExtObj C Y, Nonempty ((mapExt F Y).obj c ≅ (reindex D u).obj d)
       downward_closed := fun {_ _ u} ⟨c, ⟨e⟩⟩ g =>
         ⟨(reindex C g).obj c,
           ⟨eqToIso (congrArg ExtObj.ofHom (Category.assoc g c.hom F.onObj)) ≪≫
             (reindex D g).mapIso e ≪≫
             eqToIso (congrArg ExtObj.ofHom (Category.assoc g u d.hom).symm)⟩⟩ } : Sieve X) ∈
      regularTopology ℰ X

/-- An internal functor is a weak equivalence if it is internally fully faithful and internally
essentially surjective. -/
def IsWeakEquivalence {ℰ : Type u} [Category.{v} ℰ] [Preregular ℰ]
    {C D : InternalCategory ℰ} (F : InternalFunctor C D) : Prop :=
  IsInternallyFullyFaithful F ∧ IsInternallyEssSurj F

/-- An internal category in `ℰ` is a stack if its externalization is a stack for the regular
Grothendieck topology of `ℰ`. -/
def IsInternalStack {ℰ : Type u} [Category.{v} ℰ] [Preregular ℰ]
    (C : InternalCategory ℰ) : Prop :=
  (externalization C).toPseudofunctor'.IsStack (regularTopology ℰ)

/-- A preregular category `ℰ` satisfies the axiom of stack completions (ASC) if every internal
category in `ℰ` admits a weak equivalence to an internal category that is a stack for the regular
topology. -/
def SatisfiesASC (ℰ : Type u) [Category.{v} ℰ] [Preregular ℰ] : Prop :=
  ∀ C : InternalCategory ℰ,
    ∃ (S : InternalCategory ℰ) (F : InternalFunctor C S),
      IsInternalStack S ∧ IsWeakEquivalence F

/-- A partial combinatory algebra (PCA) on a carrier type `A` (with `k ≠ s`, excluding the
degenerate one-element structure). -/
structure PCA (A : Type u) where
  app : A → A → Option A
  k : A
  s : A
  k_ne_s : k ≠ s
  k_app : ∀ a : A, ∃ ka : A, app k a = some ka ∧ ∀ b : A, app ka b = some a
  s_total : ∀ a b : A, ∃ sa sab : A, app s a = some sa ∧ app sa b = some sab
  s_app : ∀ {a b c sa sab r : A},
    app s a = some sa → app sa b = some sab →
    (app sab c = some r ↔
      ∃ ac bc : A, app a c = some ac ∧ app b c = some bc ∧ app ac bc = some r)

/-- Two-argument application `e · a · b ↓ r` in a PCA. -/
def PCA.App₂ {A : Type u} (P : PCA A) (e a b r : A) : Prop :=
  ∃ ea : A, P.app e a = some ea ∧ P.app ea b = some r

/-- Partial application `k · a` in a PCA. -/
noncomputable def PCA.k1 {A : Type u} (P : PCA A) (a : A) :
    {ka : A // P.app P.k a = some ka ∧ ∀ b : A, P.app ka b = some a} :=
  ⟨(P.k_app a).choose, (P.k_app a).choose_spec⟩

/-- Partial applications `s · a` and `s · a · b` in a PCA. -/
noncomputable def PCA.s2 {A : Type u} (P : PCA A) (a b : A) :
    {p : A × A // P.app P.s a = some p.1 ∧ P.app p.1 b = some p.2 ∧
      ∀ {c ac bc r : A}, P.app a c = some ac → P.app b c = some bc →
        P.app ac bc = some r → P.app p.2 c = some r} :=
  let h1 := P.s_total a b
  let sa := h1.choose
  let sab := h1.choose_spec.choose
  let hs := h1.choose_spec.choose_spec
  ⟨(sa, sab), hs.1, hs.2, fun hac hbc hr => (P.s_app hs.1 hs.2).mpr ⟨_, _, hac, hbc, hr⟩⟩

/-- Identity combinator `i = s · k · k` in a PCA. -/
noncomputable def PCA.idC {A : Type u} (P : PCA A) : {i : A // ∀ a : A, P.app i a = some a} :=
  ⟨(P.s2 P.k P.k).1.2,
    fun a => (P.s2 P.k P.k).2.2.2 (P.k1 a).2.1 (P.k1 a).2.1 ((P.k1 a).2.2 (P.k1 a).1)⟩

/-- Unary composition combinator `x ↦ h · (e · x)` in a PCA. -/
noncomputable def PCA.compC {A : Type u} (P : PCA A) (h e : A) :
    {c : A // ∀ {x y r : A}, P.app e x = some y → P.app h y = some r → P.app c x = some r} :=
  ⟨(P.s2 (P.k1 h).1 e).1.2,
    fun {x _ _} he hh => (P.s2 (P.k1 h).1 e).2.2.2 ((P.k1 h).2.2 x) he hh⟩

/-- Pointwise binary application combinator `x ↦ h · (e₁ · x) · (e₂ · x)` in a PCA. -/
noncomputable def PCA.app₂C {A : Type u} (P : PCA A) (h e₁ e₂ : A) :
    {c : A // ∀ {x y₁ y₂ r : A}, P.app e₁ x = some y₁ → P.app e₂ x = some y₂ →
      P.App₂ h y₁ y₂ r → P.app c x = some r} :=
  ⟨(P.s2 (P.compC h e₁).1 e₂).1.2,
    fun he₁ he₂ ⟨_, hhy₁, hr⟩ =>
      (P.s2 (P.compC h e₁).1 e₂).2.2.2 ((P.compC h e₁).2 he₁ hhy₁) he₂ hr⟩

/-- Standard pairing `⟨a, b⟩ = λ* u. u · a · b` in a PCA. -/
noncomputable def PCA.pair {A : Type u} (P : PCA A) (a b : A) : A :=
  (P.s2 (P.s2 P.idC.1 (P.k1 a).1).1.2 (P.k1 b).1).1.2

/-- First projection combinator `p ↦ p · k` in a PCA. -/
noncomputable def PCA.fstC {A : Type u} (P : PCA A) :
    {e : A // ∀ a b : A, P.app e (P.pair a b) = some a} :=
  ⟨(P.s2 P.idC.1 (P.k1 P.k).1).1.2, fun a b =>
    (P.s2 P.idC.1 (P.k1 P.k).1).2.2.2 (P.idC.2 _) ((P.k1 P.k).2.2 _)
      ((P.s2 (P.s2 P.idC.1 (P.k1 a).1).1.2 (P.k1 b).1).2.2.2
        ((P.s2 P.idC.1 (P.k1 a).1).2.2.2 (P.idC.2 P.k) ((P.k1 a).2.2 P.k) (P.k1 a).2.1)
        ((P.k1 b).2.2 P.k) ((P.k1 a).2.2 b))⟩

/-- Second projection combinator `p ↦ p · (k · i)` in a PCA. -/
noncomputable def PCA.sndC {A : Type u} (P : PCA A) :
    {e : A // ∀ a b : A, P.app e (P.pair a b) = some b} :=
  let ki := (P.k1 P.idC.1).1
  ⟨(P.s2 P.idC.1 (P.k1 ki).1).1.2, fun a b =>
    (P.s2 P.idC.1 (P.k1 ki).1).2.2.2 (P.idC.2 _) ((P.k1 ki).2.2 _)
      ((P.s2 (P.s2 P.idC.1 (P.k1 a).1).1.2 (P.k1 b).1).2.2.2
        ((P.s2 P.idC.1 (P.k1 a).1).2.2.2 (P.idC.2 ki) ((P.k1 a).2.2 ki) ((P.k1 P.idC.1).2.2 a))
        ((P.k1 b).2.2 ki) (P.idC.2 b))⟩

/-- Pointwise pairing combinator `x ↦ ⟨f · x, g · x⟩` in a PCA. -/
noncomputable def PCA.mkPairC {A : Type u} (P : PCA A) (f g : A) :
    {e : A // ∀ {x a b : A}, P.app f x = some a → P.app g x = some b →
      P.app e x = some (P.pair a b)} :=
  let si := (P.s2 P.idC.1 P.k).1.1
  let hsi : P.app P.s P.idC.1 = some si := (P.s2 P.idC.1 P.k).2.1
  let e₁ := (P.compC si (P.compC P.k f).1).1
  let e₂ := (P.compC P.k g).1
  ⟨(P.app₂C P.s e₁ e₂).1, fun {_ a b} hf hg =>
    let hu : P.app si (P.k1 a).1 = some (P.s2 P.idC.1 (P.k1 a).1).1.2 :=
      Option.some.inj (hsi.symm.trans (P.s2 P.idC.1 (P.k1 a).1).2.1) ▸
        (P.s2 P.idC.1 (P.k1 a).1).2.2.1
    (P.app₂C P.s e₁ e₂).2
      ((P.compC si (P.compC P.k f).1).2 ((P.compC P.k f).2 hf (P.k1 a).2.1) hu)
      ((P.compC P.k g).2 hg (P.k1 b).2.1)
      ⟨_, (P.s2 (P.s2 P.idC.1 (P.k1 a).1).1.2 (P.k1 b).1).2.1,
        (P.s2 (P.s2 P.idC.1 (P.k1 a).1).1.2 (P.k1 b).1).2.2.1⟩⟩

/-- Currying combinator turning `h : ⟨a, b⟩ ↦ r` into a binary realizer `a ↦ b ↦ r`. -/
noncomputable def PCA.curryC {A : Type u} (P : PCA A) (h : A) :
    {e : A // ∀ {a b r : A}, P.app h (P.pair a b) = some r → P.App₂ e a b r} :=
  let si := (P.s2 P.idC.1 P.k).1.1
  let hsi : P.app P.s P.idC.1 = some si := (P.s2 P.idC.1 P.k).2.1
  let eu := (P.compC P.s (P.compC si P.k).1).1
  let pc := (P.app₂C P.s (P.compC P.k eu).1 (P.k1 P.k).1).1
  ⟨(P.app₂C P.s (P.k1 (P.k1 h).1).1 pc).1, fun {a b _} hh =>
    let u := (P.s2 P.idC.1 (P.k1 a).1).1.2
    let hu : P.app si (P.k1 a).1 = some u :=
      Option.some.inj (hsi.symm.trans (P.s2 P.idC.1 (P.k1 a).1).2.1) ▸
        (P.s2 P.idC.1 (P.k1 a).1).2.2.1
    let su := (P.s2 u (P.k1 b).1).1.1
    let heu : P.app eu a = some su :=
      (P.compC P.s (P.compC si P.k).1).2 ((P.compC si P.k).2 (P.k1 a).2.1 hu)
        (P.s2 u (P.k1 b).1).2.1
    let pca := (P.s2 (P.k1 su).1 P.k).1.2
    let hpca : P.app pc a = some pca :=
      (P.app₂C P.s (P.compC P.k eu).1 (P.k1 P.k).1).2
        ((P.compC P.k eu).2 heu (P.k1 su).2.1) ((P.k1 P.k).2.2 a)
        ⟨_, (P.s2 (P.k1 su).1 P.k).2.1, (P.s2 (P.k1 su).1 P.k).2.2.1⟩
    ⟨(P.s2 (P.k1 h).1 pca).1.2,
      (P.app₂C P.s (P.k1 (P.k1 h).1).1 pc).2 ((P.k1 (P.k1 h).1).2.2 a) hpca
        ⟨_, (P.s2 (P.k1 h).1 pca).2.1, (P.s2 (P.k1 h).1 pca).2.2.1⟩,
      (P.s2 (P.k1 h).1 pca).2.2.2 ((P.k1 h).2.2 b)
        ((P.s2 (P.k1 su).1 P.k).2.2.2 ((P.k1 su).2.2 b) (P.k1 b).2.1 (P.s2 u (P.k1 b).1).2.2.1)
        hh⟩⟩

/-- An object of the realizability topos over a PCA `P`: a type equipped with a `P`-valued
non-standard partial equivalence relation. -/
structure RTObj {A : Type u} (P : PCA A) where
  carrier : Type u
  eqv : carrier → carrier → Set A
  sym : ∃ e : A, ∀ {x y : carrier} {a : A}, a ∈ eqv x y →
    ∃ b : A, P.app e a = some b ∧ b ∈ eqv y x
  trans : ∃ e : A, ∀ {x y z : carrier} {a b : A}, a ∈ eqv x y → b ∈ eqv y z →
    ∃ c : A, P.App₂ e a b c ∧ c ∈ eqv x z

/-- A functional relation between two objects of the realizability topos over `P`. -/
structure FuncRel {A : Type u} {P : PCA A} (X Y : RTObj P) where
  rel : X.carrier → Y.carrier → Set A
  strict_left : ∃ e : A, ∀ {x : X.carrier} {y : Y.carrier} {a : A}, a ∈ rel x y →
    ∃ b : A, P.app e a = some b ∧ b ∈ X.eqv x x
  strict_right : ∃ e : A, ∀ {x : X.carrier} {y : Y.carrier} {a : A}, a ∈ rel x y →
    ∃ b : A, P.app e a = some b ∧ b ∈ Y.eqv y y
  ext_left : ∃ e : A, ∀ {x' x : X.carrier} {y : Y.carrier} {a b : A},
    a ∈ X.eqv x' x → b ∈ rel x y → ∃ c : A, P.App₂ e a b c ∧ c ∈ rel x' y
  ext_right : ∃ e : A, ∀ {x : X.carrier} {y y' : Y.carrier} {a b : A},
    a ∈ rel x y → b ∈ Y.eqv y y' → ∃ c : A, P.App₂ e a b c ∧ c ∈ rel x y'
  single_val : ∃ e : A, ∀ {x : X.carrier} {y y' : Y.carrier} {a b : A},
    a ∈ rel x y → b ∈ rel x y' → ∃ c : A, P.App₂ e a b c ∧ c ∈ Y.eqv y y'
  total : ∃ e : A, ∀ {x : X.carrier} {a : A}, a ∈ X.eqv x x →
    ∃ (y : Y.carrier) (b : A), P.app e a = some b ∧ b ∈ rel x y

/-- Realized entailment between functional relations. -/
def FuncRel.Le {A : Type u} {P : PCA A} {X Y : RTObj P} (F G : FuncRel X Y) : Prop :=
  ∃ e : A, ∀ {x : X.carrier} {y : Y.carrier} {a : A}, a ∈ F.rel x y →
    ∃ b : A, P.app e a = some b ∧ b ∈ G.rel x y

/-- Setoid identifying functional relations that entail each other in the realizability logic. -/
def FuncRel.setoid {A : Type u} {P : PCA A} (X Y : RTObj P) : Setoid (FuncRel X Y) where
  r F G := F.Le G ∧ G.Le F
  iseqv :=
    { refl := fun _ => ⟨⟨P.idC.1, fun ha => ⟨_, P.idC.2 _, ha⟩⟩,
        ⟨P.idC.1, fun ha => ⟨_, P.idC.2 _, ha⟩⟩⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans :=
        let tr : ∀ {F G H : FuncRel X Y}, F.Le G → G.Le H → F.Le H :=
          fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨(P.compC e₂ e₁).1, fun ha =>
            let ⟨_, hb₁, hb₂⟩ := h₁ ha
            let ⟨c, hc₁, hc₂⟩ := h₂ hb₂
            ⟨c, (P.compC e₂ e₁).2 hb₁ hc₁, hc₂⟩⟩
        fun h₁ h₂ => ⟨tr h₁.1 h₂.1, tr h₂.2 h₁.2⟩ }

/-- The identity functional relation on `X : RTObj P`. -/
def FuncRel.id {A : Type u} {P : PCA A} (X : RTObj P) : FuncRel X X where
  rel := X.eqv
  strict_left :=
    let ⟨es, hs⟩ := X.sym; let ⟨et, ht⟩ := X.trans
    ⟨(P.app₂C et P.idC.1 es).1, fun ha =>
      let ⟨_, hb₁, hb₂⟩ := hs ha; let ⟨c, hc₁, hc₂⟩ := ht ha hb₂
      ⟨c, (P.app₂C et P.idC.1 es).2 (P.idC.2 _) hb₁ hc₁, hc₂⟩⟩
  strict_right :=
    let ⟨es, hs⟩ := X.sym; let ⟨et, ht⟩ := X.trans
    ⟨(P.app₂C et es P.idC.1).1, fun ha =>
      let ⟨_, hb₁, hb₂⟩ := hs ha; let ⟨c, hc₁, hc₂⟩ := ht hb₂ ha
      ⟨c, (P.app₂C et es P.idC.1).2 hb₁ (P.idC.2 _) hc₁, hc₂⟩⟩
  ext_left := X.trans
  ext_right := X.trans
  single_val :=
    let ⟨es, hs⟩ := X.sym; let ⟨et, ht⟩ := X.trans
    let h := (P.app₂C et (P.compC es P.fstC.1).1 P.sndC.1).1
    ⟨(P.curryC h).1, fun {_ _ _ a b} ha hb =>
      let ⟨_, ha₁, ha₂⟩ := hs ha; let ⟨c, hc₁, hc₂⟩ := ht ha₂ hb
      ⟨c, (P.curryC h).2 ((P.app₂C et _ P.sndC.1).2
        ((P.compC es P.fstC.1).2 (P.fstC.2 a b) ha₁) (P.sndC.2 a b) hc₁), hc₂⟩⟩
  total := ⟨P.idC.1, fun {x a} ha => ⟨x, a, P.idC.2 a, ha⟩⟩

/-- Relational composition of functional relations `F : FuncRel X Y` and `G : FuncRel Y Z`. -/
def FuncRel.comp {A : Type u} {P : PCA A} {X Y Z : RTObj P}
    (F : FuncRel X Y) (G : FuncRel Y Z) : FuncRel X Z where
  rel x z := {w : A | ∃ (y : Y.carrier) (a b : A),
    a ∈ F.rel x y ∧ b ∈ G.rel y z ∧ w = P.pair a b}
  strict_left :=
    let ⟨e, he⟩ := F.strict_left
    ⟨(P.compC e P.fstC.1).1, fun ⟨_, a, b, ha, _, hw⟩ =>
      let ⟨r, hr₁, hr₂⟩ := he ha
      ⟨r, hw ▸ (P.compC e P.fstC.1).2 (P.fstC.2 a b) hr₁, hr₂⟩⟩
  strict_right :=
    let ⟨e, he⟩ := G.strict_right
    ⟨(P.compC e P.sndC.1).1, fun ⟨_, a, b, _, hb, hw⟩ =>
      let ⟨r, hr₁, hr₂⟩ := he hb
      ⟨r, hw ▸ (P.compC e P.sndC.1).2 (P.sndC.2 a b) hr₁, hr₂⟩⟩
  ext_left :=
    let ⟨e, he⟩ := F.ext_left
    let h := (P.mkPairC (P.app₂C e P.fstC.1 (P.compC P.fstC.1 P.sndC.1).1).1
      (P.compC P.sndC.1 P.sndC.1).1).1
    ⟨(P.curryC h).1, fun {_ _ _ a' _} ha' ⟨y, a, b, ha, hb, hw⟩ =>
      let ⟨a₁, ha₁, ha₂⟩ := he ha' ha
      ⟨P.pair a₁ b, (P.curryC h).2 (hw ▸ (P.mkPairC _ _).2
        ((P.app₂C e _ _).2 (P.fstC.2 a' _)
          ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 a' _) (P.fstC.2 a b)) ha₁)
        ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 a' _) (P.sndC.2 a b))),
        ⟨y, a₁, b, ha₂, hb, rfl⟩⟩⟩
  ext_right :=
    let ⟨e, he⟩ := G.ext_right
    let h := (P.mkPairC (P.compC P.fstC.1 P.fstC.1).1
      (P.app₂C e (P.compC P.sndC.1 P.fstC.1).1 P.sndC.1).1).1
    ⟨(P.curryC h).1, fun {_ _ _ _ b'} ⟨y, a, b, ha, hb, hw⟩ hb' =>
      let ⟨b₁, hb₁, hb₂⟩ := he hb hb'
      ⟨P.pair a b₁, (P.curryC h).2 (hw ▸ (P.mkPairC _ _).2
        ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 _ b') (P.fstC.2 a b))
        ((P.app₂C e _ _).2
          ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 _ b') (P.sndC.2 a b))
          (P.sndC.2 _ b') hb₁)),
        ⟨y, a, b₁, ha, hb₂, rfl⟩⟩⟩
  single_val :=
    let ⟨ef, hef⟩ := F.single_val; let ⟨el, hel⟩ := G.ext_left; let ⟨eg, heg⟩ := G.single_val
    let ff := (P.compC P.fstC.1 P.fstC.1).1
    let sf := (P.compC P.sndC.1 P.fstC.1).1
    let fs := (P.compC P.fstC.1 P.sndC.1).1
    let ss := (P.compC P.sndC.1 P.sndC.1).1
    let h := (P.app₂C eg sf (P.app₂C el (P.app₂C ef ff fs).1 ss).1).1
    ⟨(P.curryC h).1, fun ⟨_, a₁, b₁, ha₁, hb₁, hw₁⟩ ⟨_, a₂, b₂, ha₂, hb₂, hw₂⟩ =>
      let ⟨_, hu₁, hu₂⟩ := hef ha₁ ha₂
      let ⟨_, hv₁, hv₂⟩ := hel hu₂ hb₂
      let ⟨r, hr₁, hr₂⟩ := heg hb₁ hv₂
      let p₁ := P.pair a₁ b₁; let p₂ := P.pair a₂ b₂
      ⟨r, (P.curryC h).2 (hw₁ ▸ hw₂ ▸ (P.app₂C eg sf _).2
        ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 p₁ p₂) (P.sndC.2 a₁ b₁))
        ((P.app₂C el _ ss).2
          ((P.app₂C ef ff fs).2
            ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 p₁ p₂) (P.fstC.2 a₁ b₁))
            ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 p₁ p₂) (P.fstC.2 a₂ b₂)) hu₁)
          ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 p₁ p₂) (P.sndC.2 a₂ b₂)) hv₁) hr₁),
        hr₂⟩⟩
  total :=
    let ⟨tf, htf⟩ := F.total; let ⟨sf, hsf⟩ := F.strict_right; let ⟨tg, htg⟩ := G.total
    ⟨(P.mkPairC tf (P.compC tg (P.compC sf tf).1).1).1, fun ha =>
      let ⟨y, b, hb₁, hb₂⟩ := htf ha
      let ⟨_, hc₁, hc₂⟩ := hsf hb₂
      let ⟨z, d, hd₁, hd₂⟩ := htg hc₂
      ⟨z, P.pair b d, (P.mkPairC tf _).2 hb₁
        ((P.compC tg _).2 ((P.compC sf tf).2 hb₁ hc₁) hd₁), ⟨y, b, d, hb₂, hd₂, rfl⟩⟩⟩

/-- The realizability topos `RT(P)` associated to a partial combinatory algebra `P`. -/
structure RealizabilityTopos {A : Type u} (P : PCA A) : Type (u + 1) where
  ofObj ::
  obj : RTObj P

/-- The category structure on `RealizabilityTopos P`: morphisms are equivalence classes of
functional relations. -/
noncomputable instance instCategoryRealizabilityTopos {A : Type u} (P : PCA A) :
    Category.{u} (RealizabilityTopos P) :=
  let compLe : ∀ {X Y Z : RTObj P} {F F' : FuncRel X Y} {G G' : FuncRel Y Z},
      F.Le F' → G.Le G' → (F.comp G).Le (F'.comp G') :=
    fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ =>
      ⟨(P.mkPairC (P.compC e₁ P.fstC.1).1 (P.compC e₂ P.sndC.1).1).1,
        fun ⟨y, a, b, ha, hb, hw⟩ =>
          let ⟨a', ha₁, ha₂⟩ := he₁ ha
          let ⟨b', hb₁, hb₂⟩ := he₂ hb
          ⟨P.pair a' b', hw ▸ (P.mkPairC _ _).2
            ((P.compC e₁ P.fstC.1).2 (P.fstC.2 a b) ha₁)
            ((P.compC e₂ P.sndC.1).2 (P.sndC.2 a b) hb₁), ⟨y, a', b', ha₂, hb₂, rfl⟩⟩⟩
  { Hom := fun X Y => Quotient (FuncRel.setoid X.obj Y.obj)
    id := fun X => Quotient.mk _ (FuncRel.id X.obj)
    comp := fun f g => @Quotient.map₂ _ _ (FuncRel.setoid _ _) (FuncRel.setoid _ _) _
      (FuncRel.setoid _ _) FuncRel.comp
      (fun _ _ h₁ _ _ h₂ => ⟨compLe h₁.1 h₂.1, compLe h₁.2 h₂.2⟩) f g
    id_comp := Quotient.ind (fun G =>
      let ⟨el, hel⟩ := G.ext_left
      let ⟨sl, hsl⟩ := G.strict_left
      Quotient.sound
        ⟨⟨(P.app₂C el P.fstC.1 P.sndC.1).1, fun ⟨_, a, b, ha, hb, hw⟩ =>
          let ⟨c, hc₁, hc₂⟩ := hel ha hb
          ⟨c, hw ▸ (P.app₂C el P.fstC.1 P.sndC.1).2 (P.fstC.2 a b) (P.sndC.2 a b) hc₁, hc₂⟩⟩,
        ⟨(P.mkPairC sl P.idC.1).1, fun {x _ b} hb =>
          let ⟨a, ha₁, ha₂⟩ := hsl hb
          ⟨P.pair a b, (P.mkPairC sl P.idC.1).2 ha₁ (P.idC.2 b), ⟨x, a, b, ha₂, hb, rfl⟩⟩⟩⟩)
    comp_id := Quotient.ind (fun F =>
      let ⟨er, her⟩ := F.ext_right
      let ⟨sr, hsr⟩ := F.strict_right
      Quotient.sound
        ⟨⟨(P.app₂C er P.fstC.1 P.sndC.1).1, fun ⟨_, a, b, ha, hb, hw⟩ =>
          let ⟨c, hc₁, hc₂⟩ := her ha hb
          ⟨c, hw ▸ (P.app₂C er P.fstC.1 P.sndC.1).2 (P.fstC.2 a b) (P.sndC.2 a b) hc₁, hc₂⟩⟩,
        ⟨(P.mkPairC P.idC.1 sr).1, fun {_ y a} ha =>
          let ⟨b, hb₁, hb₂⟩ := hsr ha
          ⟨P.pair a b, (P.mkPairC P.idC.1 sr).2 (P.idC.2 a) hb₁, ⟨y, a, b, ha, hb₂, rfl⟩⟩⟩⟩)
    assoc := Quotient.ind (fun _ => Quotient.ind (fun _ => Quotient.ind (fun _ =>
      let ff := (P.compC P.fstC.1 P.fstC.1).1
      let sf := (P.compC P.sndC.1 P.fstC.1).1
      let fs := (P.compC P.fstC.1 P.sndC.1).1
      let ss := (P.compC P.sndC.1 P.sndC.1).1
      Quotient.sound
        ⟨⟨(P.mkPairC ff (P.mkPairC sf P.sndC.1).1).1,
          fun ⟨z, _, c, ⟨y, a, b, ha, hb, hw₁⟩, hc, hw₂⟩ =>
            let p := P.pair a b
            ⟨P.pair a (P.pair b c), hw₂ ▸ hw₁ ▸ (P.mkPairC ff _).2
              ((P.compC P.fstC.1 P.fstC.1).2 (P.fstC.2 p c) (P.fstC.2 a b))
              ((P.mkPairC sf P.sndC.1).2
                ((P.compC P.sndC.1 P.fstC.1).2 (P.fstC.2 p c) (P.sndC.2 a b))
                (P.sndC.2 p c)),
              ⟨y, a, P.pair b c, ha, ⟨z, b, c, hb, hc, rfl⟩, rfl⟩⟩⟩,
        ⟨(P.mkPairC (P.mkPairC P.fstC.1 fs).1 ss).1,
          fun ⟨y, a, _, ha, ⟨z, b, c, hb, hc, hw₁⟩, hw₂⟩ =>
            let q := P.pair b c
            ⟨P.pair (P.pair a b) c, hw₂ ▸ hw₁ ▸ (P.mkPairC _ ss).2
              ((P.mkPairC P.fstC.1 fs).2 (P.fstC.2 a q)
                ((P.compC P.fstC.1 P.sndC.1).2 (P.sndC.2 a q) (P.fstC.2 b c)))
              ((P.compC P.sndC.1 P.sndC.1).2 (P.sndC.2 a q) (P.sndC.2 b c)),
              ⟨z, P.pair a b, c, ⟨y, a, b, ha, hb, rfl⟩, hc, rfl⟩⟩⟩⟩))) }

/-- Does every realizability topos satisfy the axiom of stack completions (ASC)? -/
theorem main :
    ∀ (A : Type u) (P : PCA A) [Preregular (RealizabilityTopos P)],
      SatisfiesASC (RealizabilityTopos P) := by
  sorry

end OMA.S_mo_393526
