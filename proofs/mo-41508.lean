import OMAStatements.S_mo_41508
import Mathlib

-- Problem: mo-41508
-- Upstream: https://mathoverflow.net/questions/41508
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_41508
open OMA.S_mo_41508

theorem pairComp (B : CartCat) {W X Y Z : B.Obj} (f : B.Hom X Y)
    (g : B.Hom X Z) (h : B.Hom W X) :
    B.comp (B.pair f g) h = B.pair (B.comp f h) (B.comp g h) :=
  B.pair_uniq _ _ _ (by rw [B.comp_assoc, B.fst_pair]) (by rw [B.comp_assoc, B.snd_pair])

def comod (B : CartCat) (X Y : B.Obj) (a : B.Hom Y X) : CartLeftComod B X Y :=
  ⟨B.pair a (B.id Y), B.snd_pair _ _, by
    simp only [CartCat.diag, pairComp, ← B.comp_assoc, B.fst_pair, B.snd_pair,
      B.toCat.id_comp, B.toCat.comp_id]⟩

theorem ce {X Y : TopSp} {f g : ContMap X Y} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

theorem ev {X Y : TopSp} {f g : ContMap X Y} (h : f = g) (x : X.Carrier) :
    f.fn x = g.fn x := congrArg (fun k => k.fn x) h

def cp {X Y Z : TopSp} (f : ContMap X Y) (g : ContMap X Z) :
    ContMap X (prodTop Y Z) where
  fn x := (f.fn x, g.fn x)
  continuous U hu := by
    let V := fun x => U (f.fn x, g.fn x)
    have e : V = fun x => ∃ A, (X.IsOpen A ∧ ∀ t, A t → V t) ∧ A x := by
      funext x
      apply propext
      constructor
      · intro hx
        obtain ⟨A,B,ha,hb,h1,h2,h⟩ := hu _ hx
        exact ⟨_, ⟨X.isOpen_inter _ _ (f.continuous _ ha) (g.continuous _ hb),
          fun t ht => h _ ht.1 ht.2⟩, h1,h2⟩
      · rintro ⟨_,⟨_,h⟩,hx⟩
        exact h x hx
    change X.IsOpen V
    rw [e]
    exact X.isOpen_sUnion _ fun _ h => h.1

def tm (R : RingedTopSp) : TotMonoid :=
  ⟨R.space, fun x => (R.ring x).toAbGrp, cp (idCont _) (idCont _),
    ⟨fun _ => PUnit.unit, fun U _ => by
      by_cases h : U PUnit.unit
      · simpa only [h] using R.space.isOpen_univ
      · have e : (fun _ : R.space.Carrier => U PUnit.unit) =
            fun x => ∃ A : R.space.Carrier → Prop, False ∧ A x := by simp [h]
        rw [e]
        exact R.space.isOpen_sUnion (fun _ => False) fun _ h' => h'.elim⟩,
    rfl, rfl, fun x => (R.ring x).mul, fun x => (R.ring x).one,
    fun x a b c _ _ => (R.ring x).mul_assoc a b c,
    fun x a _ _ => (R.ring x).one_mul a, fun x a _ _ => (R.ring x).mul_one a,
    fun x => (R.ring x).mul_add, fun x => (R.ring x).add_mul⟩

def tl {R : RingedTopSp} (M : VarMod R) : TotLeftMod R :=
  ⟨M.space, fun y => (M.mod y).toAbGrp, cp M.baseMap (idCont _), rfl,
    fun y => (M.mod y).smul, fun y m _ => (M.mod y).one_smul m,
    fun y r s m _ => (M.mod y).mul_smul r s m,
    fun y => (M.mod y).smul_add, fun y => (M.mod y).add_smul⟩

def rt (T : TotMonoid) : RingedTopSp := by
  obtain ⟨X,F,d,e,l,r,m,u,ma,om,mo,md,dm⟩ := T
  have hd : d = cp (idCont X) (idCont X) :=
    ce fun x => Prod.ext (ev r x) (ev l x)
  subst d
  exact ⟨X, fun x => ⟨F x,u x,m x,fun a b c => ma x a b c rfl rfl,
    fun a => om x a rfl rfl, fun a => mo x a rfl rfl, md x,dm x⟩⟩

theorem tmrt (T : TotMonoid) : tm (rt T) = T := by
  obtain ⟨X,F,d,e,l,r,m,u,ma,om,mo,md,dm⟩ := T
  have hd : d = cp (idCont X) (idCont X) :=
    ce fun x => Prod.ext (ev r x) (ev l x)
  subst d
  rfl

theorem splitMap {X Y : TopSp} (d : ContMap Y (prodTop X Y))
    (h : compCont (sndTop X Y) d = idCont Y) :
    ∃ a : ContMap Y X, d = cp a (idCont Y) :=
  ⟨compCont (fstTop X Y) d, ce fun y => Prod.ext rfl (ev h y)⟩

def vm {R : RingedTopSp} (T : TotLeftMod R) : VarMod R := by
  obtain ⟨Y,F,d,h,m,u,ma,md,dm⟩ := T
  let a := compCont (fstTop R.space Y) d
  have hd : d = cp a (idCont Y) := ce fun y => Prod.ext rfl (ev h y)
  clear_value a
  subst d
  exact ⟨Y,a,fun y => ⟨F y,m y,fun b => u y b rfl,
    fun r s b => ma y r s b rfl, md y,dm y⟩⟩

theorem tlvm {R : RingedTopSp} (T : TotLeftMod R) : tl (vm T) = T := by
  obtain ⟨Y,F,d,h,m,u,ma,md,dm⟩ := T
  obtain ⟨a, rfl⟩ := splitMap d h
  rfl


def lid {R : AssocRing} (M : LeftMod R) : LeftModHom M M :=
  ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def lc {R : AssocRing} {M N P : LeftMod R} (g : LeftModHom N P) (f : LeftModHom M N) :
    LeftModHom M P :=
  ⟨fun x => g.fn (f.fn x), fun x y => by rw [f.map_add, g.map_add],
    fun r x => by rw [f.map_smul, g.map_smul]⟩

def vc : CatOn (VarMod ptIntRingedSp) VarModHom where
  id _ := ⟨idCont _, rfl, fun _ => lid _⟩
  comp g f := ⟨compCont g.map f.map, rfl, fun y => lc (g.fiberHom (f.map.fn y)) (f.fiberHom y)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

theorem cancel (A : AbGrp) (x y z : A.Carrier) (h : A.add x y = A.add x z) : y = z := by
  have t := congrArg (A.add (A.neg x)) h
  simpa only [← A.add_assoc, A.add_comm (A.neg x) x, A.add_neg, A.zero_add] using t

theorem mz (A B : AbGrp) (f : A.Carrier → B.Carrier)
    (h : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  apply cancel B (f A.zero)
  rw [← h, A.zero_add, B.add_comm, B.zero_add]

theorem mn (A B : AbGrp) (f : A.Carrier → B.Carrier)
    (h : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.Carrier) :
    f (A.neg x) = B.neg (f x) := by
  apply cancel B (f x)
  rw [← h, A.add_neg, B.add_neg, mz A B f h]

theorem swap (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc, A.add_assoc]

variable {K : AssocRing}

def lz (M N : LeftMod K) : LeftModHom M N :=
  ⟨fun _ => N.zero, fun _ _ => (N.zero_add _).symm,
    fun r _ => (mz N.toAbGrp N.toAbGrp (N.smul r) (N.smul_add r)).symm⟩

def la {M N : LeftMod K} (f g : LeftModHom M N) : LeftModHom M N :=
  ⟨fun x => N.add (f.fn x) (g.fn x), fun x y => by
    rw [f.map_add, g.map_add, swap],
    fun r x => by rw [f.map_smul,g.map_smul,N.smul_add]⟩

def ln {M N : LeftMod K} (f : LeftModHom M N) : LeftModHom M N :=
  ⟨fun x => f.fn (M.neg x), fun x y => by
    rw [mn M.toAbGrp N.toAbGrp f.fn f.map_add, f.map_add,
      mn M.toAbGrp N.toAbGrp f.fn f.map_add, mn M.toAbGrp N.toAbGrp f.fn f.map_add]
    apply cancel N.toAbGrp (N.add (f.fn x) (f.fn y))
    rw [N.add_neg, swap, N.add_neg, N.add_neg, N.zero_add],
    fun r x => by rw [← mn M.toAbGrp M.toAbGrp (M.smul r) (M.smul_add r), f.map_smul]⟩

def zm (K : AssocRing) : LeftMod K :=
  ⟨⟨PUnit, PUnit.unit, fun _ _ => PUnit.unit, fun _ => PUnit.unit,
    fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => PUnit.unit, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

variable (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space)

def fc : CatOn (FiberModObj R a) FiberModHom where
  id _ := ⟨fun _ => lid _⟩
  comp g f := ⟨fun y => lc (g.fiberHom y) (f.fiberHom y)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

theorem fe {R : RingedTopSp} {a : ContMap Y R.space} {M N : FiberModObj R a}
    {f g : FiberModHom M N}
    (h : ∀ y x, (f.fiberHom y).fn x = (g.fiberHom y).fn x) : f = g := by
  have e : f.fiberHom = g.fiberHom := by
    funext y
    exact LeftModHom.mk.injEq _ _ _ _ _ _ |>.mpr (funext (h y))
  exact congrArg FiberModHom.mk e

def pa : PreadditiveCat (fc R a) where
  zero _ _ := ⟨fun _ => lz _ _⟩
  add f g := ⟨fun y => la (f.fiberHom y) (g.fiberHom y)⟩
  neg f := ⟨fun y => ln (f.fiberHom y)⟩
  add_assoc {M N} _ _ _ := fe fun y _ => (N.mod y).add_assoc _ _ _
  add_comm {M N} _ _ := fe fun y _ => (N.mod y).add_comm _ _
  zero_add {M N} _ := fe fun y _ => (N.mod y).zero_add _
  add_neg {M N} f := fe fun y x => by
    let g := f.fiberHom y
    exact (congrArg ((N.mod y).add (g.fn x))
      (mn (M.mod y).toAbGrp (N.mod y).toAbGrp g.fn g.map_add x)).trans ((N.mod y).add_neg _)
  comp_zero {M N P} g := fe fun y _ =>
    mz (N.mod y).toAbGrp (P.mod y).toAbGrp (g.fiberHom y).fn (g.fiberHom y).map_add
  zero_comp _ := rfl
  comp_add g _ _ := fe fun y _ => (g.fiberHom y).map_add _ _
  add_comp _ _ _ := rfl

def emptyTop : TopSp :=
  ⟨Empty, fun _ => True, trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

def em : VarMod ptIntRingedSp :=
  ⟨emptyTop, ⟨fun _ => PUnit.unit, fun _ _ => trivial⟩, fun _ => zm _⟩

def pm : VarMod ptIntRingedSp :=
  ⟨ptTop, idCont _, fun _ => zm _⟩

theorem noMap (f : VarModHom pm em) : False := Empty.elim (f.map.fn PUnit.unit)

def pointRing (A : AssocRing) : RingedTopSp := ⟨ptTop, fun _ => A⟩

end OMA.Aux_mo_41508

open OMA.S_mo_41508 OMA.Aux_mo_41508

theorem OMA.solution : type_of% @OMA.S_mo_41508.main := by
  refine ⟨⟨?_, ?_, ⟨rt, tm, tmrt, fun _ => rfl⟩,
    fun _ => ⟨vm, tl, tlvm, fun _ => rfl⟩⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro B X C
    exact ⟨B.pair_uniq _ _ _ C.right_counit C.left_counit, B.term_uniq _⟩
  · intro B X Y
    refine ⟨fun M => B.comp (B.fst X Y) M.coact, comod B X Y, ?_, fun _ => B.fst_pair _ _⟩
    intro M
    have e := B.pair_uniq _ _ M.coact rfl M.counit_act
    cases M
    exact (CartLeftComod.mk.injEq _ _ _ _ _ _).mpr e.symm
  · intro R C M N h
    have k : VarModHom M N → False := fun f => h ⟨f.map,f.overBase⟩
    exact ⟨k, fun p => k (p.zero M N)⟩
  · refine ⟨vc, ⟨pm,em,noMap⟩, fun p => noMap (p.zero pm em), ?_⟩
    rintro ⟨Z,h,k⟩
    exact noMap (vc.comp (h em).choose (k pm).choose)
  · intro R Y a
    let Z : FiberModObj R a := ⟨fun _ => zm _⟩
    refine ⟨fc R a, ⟨pa R a⟩, Z, ?_, ?_⟩
    · intro M
      refine ⟨(pa R a).zero Z M, fun g => fe fun y x => ?_⟩
      exact mz (Z.mod y).toAbGrp (M.mod y).toAbGrp (g.fiberHom y).fn (g.fiberHom y).map_add
    · intro M
      exact ⟨(pa R a).zero M Z, fun _ => fe fun _ _ => rfl⟩
  · refine ⟨fun R => R.val.ring (R.property.symm ▸ (PUnit.unit : ptTop.Carrier)),
      fun A => ⟨pointRing A,rfl⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨X,F⟩,h⟩
    change X = ptTop at h
    subst X
    rfl
  · intro A B
    dsimp only
    refine ⟨fun M => M.val.bimod (M.property.symm ▸ (PUnit.unit : ptTop.Carrier)),
      fun N => ⟨⟨ptTop,idCont _,idCont _,fun _ => N⟩,rfl⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨X,f,g,F⟩,h⟩
    change X = ptTop at h
    subst X
    rfl
  · intro W Z X T a p f g e
    let h : ContMap T (fiberProdTop a p) :=
      ⟨fun t => ⟨(f.fn t,g.fn t), ev e t⟩, by
        rintro U ⟨V,hV,k⟩
        have eq : (fun t => U ⟨(f.fn t,g.fn t), ev e t⟩) =
            fun t => V ((cp f g).fn t) := funext fun _ => propext (k _)
        rw [eq]
        exact (cp f g).continuous V hV⟩
    exact ⟨h,rfl,rfl,fun _ h1 h2 => ce fun t =>
      Subtype.ext (Prod.ext (ev h1 t) (ev h2 t))⟩
  · exact ⟨fiberProdFst _ _, ⟨fun _ => ⟨(PUnit.unit,PUnit.unit),rfl⟩,
      fun _ _ => trivial⟩, rfl,rfl⟩
