import OMAStatements.S_mo_323679

open OMA.S_mo_323679
namespace Helpers

lemma nt {C D : SmallCat} {F G : OMA.S_mo_323679.Functor C D}
    {a b : NatTrans F G} (h : a.app = b.app) : a = b := by
  cases a; cases b; cases h; rfl

lemma gp : IsTwoOneCat Gpd2Cat := by
  intro A B f g a
  refine ⟨ULift.up ⟨fun X => B.inv (a.down.app X), ?_⟩,
    congrArg ULift.up (nt (funext fun X => B.inv_comp (a.down.app X))),
    congrArg ULift.up (nt (funext fun X => B.comp_inv (a.down.app X)))⟩
  intro X Y u
  rw [← B.toCat.id_comp (f.down.map u), ← B.inv_comp (a.down.app Y),
    B.toCat.assoc, B.toCat.assoc, ← B.toCat.assoc (a.down.app Y), ← a.down.naturality, B.toCat.assoc,
    B.comp_inv, B.toCat.comp_id]

variable {K : TwoCat.{1}}

lemma reverseCell {X Y : K.Obj} {p q r s : K.Hom X Y} (hp : p = r) (hq : q = s)
    (a : K.TwoCell p q) (b : K.TwoCell q p) (c : K.TwoCell r s) (d : K.TwoCell s r)
    (h : a = cast (by rw [hp,hq]) c) (l : K.vcomp b a = K.id2 p)
    (m : K.vcomp c d = K.id2 s) : b = cast (by rw [hp,hq]) d := by
  subst r; subst s
  change a = c at h
  subst c
  rw [← K.vcomp_id2 b, ← m, ← K.vcomp_assoc, l, K.id2_vcomp]
  rfl

lemma strict (t : IsTwoOneCat K) (T : TwoMonad K) : IsTwoOneCat (EM2Cat T) := by
  intro A B f g a
  obtain ⟨b,l,r⟩ := t a.cell
  refine ⟨⟨b, reverseCell f.comm g.comm _ _ _ _ a.comm2 ?_ ?_⟩, ?_, ?_⟩
  · rw [← K.whiskerR_vcomp, l, K.whiskerR_id2]
  · rw [← K.whiskerL_vcomp, ← T.T.map2_vcomp, r, T.T.map2_id, K.whiskerL_id2]
  · simp only [EM2Cat, l]
  · simp only [EM2Cat, r]

lemma pseudo (t : IsTwoOneCat K) (T : TwoMonad K) (A B : EM2Alg T)
    (f g : EMPsHom A B) (a : EMPsCell f g) :
    ∃ b : EMPsCell g f, K.vcomp b.cell a.cell = K.id2 f.hom ∧
      K.vcomp a.cell b.cell = K.id2 g.hom := by
  obtain ⟨b,l,r⟩ := t a.cell
  refine ⟨⟨b, ?_⟩, l, r⟩
  have e : K.vcomp (K.whiskerL B.act (T.T.map2 a.cell))
      (K.whiskerL B.act (T.T.map2 b)) = K.id2 _ := by
    rw [← K.whiskerL_vcomp, ← T.T.map2_vcomp, r, T.T.map2_id, K.whiskerL_id2]
  rw [← K.vcomp_id2 g.coh, ← e, ← K.vcomp_assoc g.coh, ← a.comm2,
    ← K.vcomp_assoc, ← K.vcomp_assoc, ← K.whiskerR_vcomp, l, K.whiskerR_id2, K.id2_vcomp]

lemma reflect (T : TwoMonad Gpd2Cat) (e : Nonempty (TwoEquiv K (EM2Cat T))) :
    IsTwoOneCat K := by
  obtain ⟨E⟩ := e
  intro X Y f g a
  obtain ⟨b,l,r⟩ := strict gp T (E.toFun.map2 a)
  obtain ⟨c,h⟩ := (E.toFF (f := g) (g := f)).2 b
  refine ⟨c, (E.toFF (f := f) (g := f)).1 _ _ ?_, (E.toFF (f := g) (g := g)).1 _ _ ?_⟩
  · rw [E.toFun.map2_vcomp, h, l, E.toFun.map2_id]
  · rw [E.toFun.map2_vcomp, h, r, E.toFun.map2_id]

def D : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun g f => g && f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  assoc := fun h g f => by cases h <;> rfl

def zeroCell : GeomNatTransP (ToposGeom2Cat.id1 D) (ToposGeom2Cat.id1 D) where
  app X := ⟨fun i x => X.map (X := i) (Y := i) false x, by
    intro i j f x
    change X.map (X := i) (Y := i) false (X.map f x) =
      X.map f (X.map (X := j) (Y := j) false x)
    refine (X.map_comp f (X := i) false x).symm.trans ?_
    refine Eq.trans ?_ (X.map_comp (X := i) (Z := j) false f x)
    cases f <;> rfl⟩
  nat := by
    intro X Y u
    have e : (fun i x => u.app i (X.map (X := i) (Y := i) false x)) =
        (fun i x => Y.map (X := i) (Y := i) false (u.app i x)) :=
      funext fun i => funext fun x => u.nat _ x
    simp only [pshComp, ToposGeom2Cat, e]

lemma bad : ¬ IsTwoOneCat ToposGeom2Cat := by
  intro t
  obtain ⟨b,_,h⟩ := t (f := ToposGeom2Cat.id1 D) (g := ToposGeom2Cat.id1 D) zeroCell
  let X : Presheaf D :=
    ⟨fun _ => Bool, fun f x => f && x, fun _ x => by cases x <;> rfl,
      fun g f x => by cases g <;> cases f <;> rfl⟩
  have e := congrArg (fun a : GeomNatTransP (ToposGeom2Cat.id1 D) (ToposGeom2Cat.id1 D) =>
    (a.app X).app () true) h
  exact Bool.false_ne_true e

def collapse : SmallCat1.Hom D D :=
  ULift.up ⟨id, fun _ => true, fun _ => rfl, fun _ _ => rfl⟩

lemma coreBad : ¬ IsConservative coreFunctor := by
  intro t
  have e : coreFunctor.map collapse = Gpd1.id (coreGpd D) := by
    have m : ∀ {i j : D.Obj} (x : CatIso D i j),
        (coreFunctor.map collapse).down.map x = x := by
      intro i j x
      obtain ⟨a,b,l,r⟩ := x
      cases a <;> cases b <;> first | rfl | cases l
    have h := funext fun i => funext fun j => funext (@m i j)
    simp only [coreFunctor, collapse, Gpd1, coreGpd, id] at h ⊢
    simp only [h]
    rfl
  obtain ⟨g,_,r⟩ := t collapse (by rw [e]; exact ⟨_, Gpd1.id_comp _, Gpd1.id_comp _⟩)
  have h := congrArg (fun F : SmallCat1.Hom D D => F.down.map (X := ()) (Y := ()) false) r
  exact Bool.false_ne_true h.symm

lemma conservative (C : Cat.{1}) (M : Monad1 C) : IsConservative (emForget M) := by
  intro A B f h
  change IsIso f.hom at h
  obtain ⟨g,l,r⟩ := h
  refine ⟨⟨g, ?_⟩, ?_, ?_⟩
  · rw [← C.id_comp (C.comp A.act (M.T.map g)), ← l, C.assoc,
      ← C.assoc f.hom, f.comm, C.assoc B.act, ← M.T.map_comp, r, M.T.map_id, C.comp_id]
  · simp only [EMCat, l]
  · simp only [EMCat, r]

lemma pe {C : SmallCat} {X Y : Presheaf C} {a b : PShHom X Y}
    (h : ∀ i x, a.app i x = b.app i x) : a = b := by
  have e := funext fun i => funext (h i)
  cases a; cases b; cases e; rfl

def ev (C : SmallCat) (p : C.Obj) : PShFunctor C UnitCat where
  obj X := ⟨fun _ => X.obj p, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩
  map u := ⟨fun _ => u.app p, fun _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def coev (C : SmallCat) (p : C.Obj) : PShFunctor UnitCat C where
  obj Y :=
    { obj := fun i => C.Hom p i → Y.obj PUnit.unit
      map := fun f y u => y (C.comp f u)
      map_id := fun _ y => funext fun u => congrArg y (C.id_comp u)
      map_comp := fun g f y => funext fun u => congrArg y (C.assoc g f u) }
  map v := ⟨fun _ y u => v.app PUnit.unit (y u), fun _ _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def point (C : SmallCat) (p : C.Obj) : GeomMorphP UnitCat C where
  invImg := ev C p
  dirImg := coev C p
  homEquivTo := fun {X Y} f =>
    ⟨fun i x u => f.app PUnit.unit (X.map u x), fun g x =>
      funext fun u => congrArg (f.app PUnit.unit) (X.map_comp g u x).symm⟩
  homEquivInv := fun {X Y} g =>
    ⟨fun _ x => g.app p x (C.id p), fun {i j} u x => by
      cases i; cases j; cases u
      exact (Y.map_id _ _).symm⟩
  homEquiv_left := fun {X Y} f => pe fun i x => congrArg (f.app i) (X.map_id p x)
  homEquiv_right := fun {X Y} g => pe fun i x => funext fun u => by
    exact (congrFun (g.nat u x) (C.id p)).trans (congrArg (g.app i x) (C.comp_id u))
  homEquiv_nat := fun u f v => pe fun i x => funext fun w =>
    congrArg (v.app PUnit.unit) (congrArg (f.app PUnit.unit) (u.nat w x))
  presTerm := ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩
  presProd := fun _ _ => ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩
  presEq := fun _ _ => ⟨⟨pshId _, pshId _, rfl, rfl⟩⟩

lemma nontrivial : ∃ G : Groupoid, ¬ IsIso (C := Gpd1) (pointedGpdMonad.eta G) := by
  refine ⟨coreGpd UnitCat, ?_⟩
  rintro ⟨g,_,r⟩
  have h := congrArg (fun F : Gpd1.Hom (optionGpd (coreGpd UnitCat))
    (optionGpd (coreGpd UnitCat)) => F.down.obj none) r
  change some (g.down.obj none) = none at h
  cases h

abbrev Alg := EM2Alg pointedGpdMonad
abbrev E := EM2Cat pointedGpdMonad
abbrev P := PointedGpd2Cat
abbrev G := Gpd2Cat

lemma optExt {A B : G.Obj} (f g : G.Hom (optionGpd A) B)
    (n : f.down.obj none = g.down.obj none)
    (s : G.comp1 f (pointedGpdMonad.eta A) = G.comp1 g (pointedGpdMonad.eta A)) :
    f = g := by
  have ho : f.down.obj = g.down.obj := funext fun x => by
    cases x with
    | none => exact n
    | some i => exact congrArg (fun u : G.Hom A B => u.down.obj i) s
  have hm : ∀ i j (u : OptionGpdHom A i j), HEq (f.down.map u) (g.down.map u) := by
    intro i j u
    cases i <;> cases j
    · cases u
      have h : ∀ x y : B.toCat.Obj, x = y → HEq (B.toCat.id x) (B.toCat.id y) :=
        by intro x y e; cases e; rfl
      exact (heq_of_eq (f.down.map_id none)).trans
        ((h _ _ n).trans (heq_of_eq (g.down.map_id none).symm))
    · exact Empty.elim u
    · exact Empty.elim u
    · rename_i i j
      have h : ∀ v w : G.Hom A B, v = w → HEq (v.down.map (X := i) (Y := j) u)
          (w.down.map (X := i) (Y := j) u) := by intro v w e; cases e; rfl
      exact h _ _ s
  rcases f with ⟨⟨fo,fm,_,_⟩⟩
  rcases g with ⟨⟨go,gm,_,_⟩⟩
  dsimp at ho hm
  subst go
  have h : @fm = @gm := funext fun i => funext fun j => funext fun u => eq_of_heq (hm i j u)
  subst gm
  rfl

def act (X : PointedGpd) : G.Hom (optionGpd X.gpd) X.gpd :=
  ULift.up
    { obj := fun i => match i with | none => X.pt | some x => x
      map := fun {i j} u => match i,j,u with
        | none,none,_ => X.gpd.toCat.id X.pt
        | some _,some _,v => v
        | none,some _,v => Empty.elim v
        | some _,none,v => Empty.elim v
      map_id := fun i => by cases i <;> rfl
      map_comp := fun {i j k} v u => by
        cases i <;> cases j <;> cases k <;>
          first | exact Empty.elim u | exact Empty.elim v | rfl | exact (X.gpd.toCat.id_comp _).symm }

def alg (X : PointedGpd) : Alg where
  carrier := X.gpd
  act := act X
  unit := rfl
  assoc := by
    apply optExt
    · rfl
    · rfl

def pt (A : Alg) : PointedGpd := ⟨A.carrier, A.act.down.obj none⟩

lemma back (A : Alg) : alg (pt A) = A := by
  have h : (alg (pt A)).act = A.act := optExt _ _ rfl A.unit.symm
  cases A
  simp only [alg, pt] at h ⊢
  simp only [h]

def forget {A B : Alg} (f : EM2Hom A B) : P.Hom (pt A) (pt B) :=
  ULift.up ⟨f.hom.down, congrArg (fun u : G.Hom (optionGpd A.carrier) B.carrier =>
    u.down.obj none) f.comm⟩

def liftF {X Y : P.Obj} (f : P.Hom X Y) : EM2Hom (alg X) (alg Y) :=
  ⟨ULift.up f.down.functor, optExt _ _ f.down.map_pt rfl⟩

lemma components {X Y : G.Obj} {f g f' g' : G.Hom X Y}
    (e : f = f') (d : g = g') (a : G.TwoCell f g) (b : G.TwoCell f' g') :
    a = cast (by rw [e,d]) b ↔ ∀ i, HEq (a.down.app i) (b.down.app i) := by
  subst f'; subst g'
  constructor
  · intro h
    change a = b at h
    subst b
    intro i; rfl
  · intro h
    exact congrArg ULift.up (nt (funext fun i => eq_of_heq (h i)))

def forgetC {A B : Alg} {f g : EM2Hom A B} (a : EM2Cell f g) :
    P.TwoCell (forget f) (forget g) := by
  refine ULift.up ⟨a.cell.down, ?_⟩
  have h := (components f.comm g.comm _ _).mp a.comm2 none
  exact eq_of_heq (h.trans ((heq_of_eq (B.act.down.map_id none)).trans (cast_heq _ _).symm))

def liftC {X Y : P.Obj} {f g : P.Hom X Y} (a : P.TwoCell f g) :
    EM2Cell (liftF f) (liftF g) := by
  refine ⟨ULift.up a.down.natTrans, (components (liftF f).comm (liftF g).comm _ _).mpr ?_⟩
  intro i
  cases i
  · exact (heq_of_eq a.down.app_pt).trans (cast_heq _ _)
  · rfl

def forward : TwoFunctor E P where
  obj := pt
  map1 := forget
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2 := forgetC
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_whiskerL := fun {_ _ _} _ {_ _} _ => rfl
  map2_whiskerR _ _ := rfl

def backward : TwoFunctor P E where
  obj := alg
  map1 := liftF
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2 := liftC
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map2_whiskerL := fun {_ _ _} _ {_ _} _ => rfl
  map2_whiskerR _ _ := rfl

lemma iid {X Y : K.Obj} (f : K.Hom X Y) : IsTwoIso (K.id2 f) :=
  ⟨_, K.id2_vcomp _, K.id2_vcomp _⟩

lemma same {X Y : K.Obj} (e : X = Y) : ObjEquiv (K := K) X Y := by
  subst Y
  refine ⟨K.id1 X, K.id1 X, ?_, ?_⟩ <;> rw [K.id1_comp1] <;> exact ⟨_, iid _⟩

lemma ff : IsLocallyFF2 forward := by
  intro X Y
  rw [← back X, ← back Y]
  intro f g
  constructor
  · intro a b h
    have e : a.cell = b.cell := congrArg (fun c : P.TwoCell (forget f) (forget g) =>
      ULift.up c.down.natTrans) h
    cases a; cases b; cases e; rfl
  · intro b
    exact ⟨liftC (f := forget f) (g := forget g) b, rfl⟩

def equiv : TwoEquiv E P where
  toFun := forward
  invFun := backward
  toFF := ff
  invFF := by
    intro X Y f g
    constructor
    · intro a b h
      exact congrArg (fun c : EM2Cell (liftF f) (liftF g) => forgetC c) h
    · intro b
      exact ⟨forgetC b, rfl⟩
  toEssSurj1 := by
    intro X Y
    rw [← back X, ← back Y]
    intro h
    exact ⟨liftF (X := pt X) (Y := pt Y) h, P.id2 h, iid h⟩
  invEssSurj1 := by
    intro X Y h
    exact ⟨forget h, E.id2 h, iid h⟩
  unitObj X := same (back X)
  counitObj _ := same rfl

end Helpers

open Helpers

theorem OMA.solution : type_of% @OMA.S_mo_323679.main :=
  ⟨⟨gp, strict gp, pseudo gp, fun _ T => reflect T⟩,
   ⟨bad, fun T e => bad (reflect T e)⟩,
   ⟨⟨Helpers.equiv⟩, nontrivial, fun X => ⟨point _ X.pt⟩⟩,
   ⟨conservative, coreBad⟩⟩
