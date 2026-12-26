import OMAStatements.S_mo_503378
import Mathlib
open OMA.S_mo_503378
namespace Sol
noncomputable section
variable {A B : Cat} {G : Grp} {D : GCat G}

lemma hc {X Y U V : A.Obj} (p : X = U) (q : Y = V) {f : A.Hom X Y} {k : A.Hom U V} :
    homCast p q f = k ↔ HEq f k := by
  cases p
  cases q
  exact heq_iff_eq.symm

lemma castH {X Y U V : A.Obj} (p : X = U) (q : Y = V) (f : A.Hom X Y) :
    HEq (homCast p q f) f := by cases p; cases q; rfl

lemma injH {C : Cat} {T : C.Obj → C.Obj → Type} (v : ∀ {x y}, C.Hom x y → T x y)
    (inj : ∀ {x y}, Function.Injective (@v x y))
    {x y u w : C.Obj} (p : x = u) (q : y = w)
    {f : C.Hom x y} {k : C.Hom u w} (h : HEq (v f) (v k)) : HEq f k := by
  cases p; cases q; exact heq_of_eq (inj (eq_of_heq h))

lemma fe {F H : OMA.S_mo_503378.Functor A B}
    (p : ∀ x, F.obj x = H.obj x) (q : ∀ {x y} (f : A.Hom x y), HEq (F.map f) (H.map f)) :
    F = H := by
  have e := funext p
  cases F; cases H; dsimp at e; cases e
  congr; funext x y f; exact eq_of_heq (q f)

def ni {F H : OMA.S_mo_503378.Functor A B} (e : F = H) : NatIso F H := by
  subst H
  let t : NatTrans F F := ⟨fun x => B.id _, fun f => by rw [B.comp_id, B.id_comp]⟩
  exact ⟨t,t,fun _ => B.id_comp _,fun _ => B.id_comp _⟩

structure Strict (A B : Cat) where
  f : OMA.S_mo_503378.Functor A B
  r : OMA.S_mo_503378.Functor B A
  l : r.comp f = .id A
  h : f.comp r = .id B

def Strict.eqv (s : Strict A B) : CatEquiv A B :=
  ⟨s.f,s.r,ni s.l.symm,ni s.h⟩

def Strict.chain {E : Cat} (s : Strict A B) (t : Strict B E) : Strict A E :=
  ⟨t.f.comp s.f,s.r.comp t.r,by
    change s.r.comp ((t.r.comp t.f).comp s.f) = _
    rw [t.l]; exact s.l,by
    change t.f.comp ((s.f.comp s.r).comp t.r) = _
    rw [s.h]; exact t.h⟩

lemma actH (g : G.Carrier) {x y u v : D.cat.Obj} (p : x = u) (q : y = v)
    {f : D.cat.Hom x y} {k : D.cat.Hom u v} (h : HEq f k) :
    HEq (D.actHom g f) (D.actHom g k) := by
  cases p; cases q; cases eq_of_heq h; rfl

lemma mulH (g h : G.Carrier) {x y : D.cat.Obj} (f : D.cat.Hom x y) :
    HEq (D.actHom (G.mul g h) f) (D.actHom g (D.actHom h f)) :=
  (hc _ _).mp (D.act_mul_hom g h f)

lemma cp {x y z a b c : A.Obj} (p : x = a) (q : y = b) (r : z = c)
    {f : A.Hom y z} {k : A.Hom b c} {u : A.Hom x y} {v : A.Hom a b}
    (h : HEq f k) (i : HEq u v) : HEq (A.comp f u) (A.comp k v) := by
  cases p; cases q; cases r; cases eq_of_heq h; cases eq_of_heq i; rfl
section

variable (S : FinGSet G) (D : GCat G)
abbrev M := FixedCat (MapCat S D) (allSubgroup G)
abbrev E := EquivMapCat S D
variable {S D}

lemma point {X Y U V : Fin S.n → D.cat.Obj} (p : X = U) (q : Y = V)
    {f : ∀ i, D.cat.Hom (X i) (Y i)} {k : ∀ i, D.cat.Hom (U i) (V i)} :
    HEq f k ↔ ∀ i, HEq (f i) (k i) := by
  cases p; cases q; simp only [heq_iff_eq, funext_iff]

lemma idx {X Y : Fin S.n → D.cat.Obj} (f : ∀ i, D.cat.Hom (X i) (Y i))
    {i j} (e : i = j) : HEq (f i) (f j) := by cases e; rfl

variable (S D)
def mf : OMA.S_mo_503378.Functor (M S D) (E S D) where
  obj X := ⟨X.1,fun g i => by
    have e : S.act (G.inv g) (S.act g i) = i := by rw [← S.act_mul,G.inv_mul,S.act_one]
    exact (congrArg (fun j => D.actObj g (X.1 j)) e.symm).trans
      (congrFun (X.2 g trivial) (S.act g i))⟩
  map {X Y} f := ⟨f.1,fun g i => by
    apply (hc _ _).mpr
    have e : i = S.act (G.inv g) (S.act g i) := by rw [← S.act_mul,G.inv_mul,S.act_one]
    exact (actH g (congrArg X.1 e) (congrArg Y.1 e) (idx (D:=D) (S:=S) f.1 e)).trans
      ((point (D:=D) (S:=S) (X.2 g trivial) (Y.2 g trivial)).mp
        ((hc _ _).mp (f.2 g trivial)) (S.act g i))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def mr : OMA.S_mo_503378.Functor (E S D) (M S D) where
  obj X := ⟨X.1,fun g _ => funext fun i => by
    exact (X.2 g (S.act (G.inv g) i)).trans (congrArg X.1 (by
      rw [← S.act_mul,G.mul_inv,S.act_one]))⟩
  map {X Y} f := ⟨f.1,fun g _ => by
    apply (hc _ _).mpr
    refine (point (D:=D) (S:=S) ?_ ?_).mpr ?_
    · funext i
      exact (X.2 g (S.act (G.inv g) i)).trans (congrArg X.1 (by
        rw [← S.act_mul,G.mul_inv,S.act_one]))
    · funext i
      exact (Y.2 g (S.act (G.inv g) i)).trans (congrArg Y.1 (by
        rw [← S.act_mul,G.mul_inv,S.act_one]))
    · intro i
      exact ((hc _ _).mp (f.2 g (S.act (G.inv g) i))).trans
        (idx (D:=D) (S:=S) f.1 (by rw [← S.act_mul,G.mul_inv,S.act_one]))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def maps : Strict (M S D) (E S D) := ⟨mf S D,mr S D,rfl,rfl⟩

variable (o : Fin S.n) (w : TransitiveWitness S o)
abbrev K := FixedCat D (stabilizer S o)

def ev : OMA.S_mo_503378.Functor (E S D) (K S D o) where
  obj X := ⟨X.1 o,fun g h => (X.2 g o).trans (congrArg X.1 h)⟩
  map f := ⟨f.1 o,fun g h => (hc _ _).mpr (((hc _ _).mp (f.2 g o)).trans
    (idx (D:=D) (S:=S) f.1 h))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {S D o}
lemma orbit (X : (K S D o).Obj) {a b : G.Carrier} (e : S.act a o = S.act b o) :
    D.actObj a X.1 = D.actObj b X.1 := by
  have h : (stabilizer S o).mem (G.mul (G.inv b) a) := by
    change S.act _ o = o
    rw [S.act_mul,e,← S.act_mul,G.inv_mul,S.act_one]
  have k := D.act_mul_obj b _ X.1 |>.trans (congrArg (D.actObj b) (X.2 _ h))
  rwa [← G.mul_assoc,G.mul_inv,G.one_mul] at k

lemma orbitH {X Y : (K S D o).Obj} (f : (K S D o).Hom X Y)
    {a b : G.Carrier} (e : S.act a o = S.act b o) :
    HEq (D.actHom a f.1) (D.actHom b f.1) := by
  have h : (stabilizer S o).mem (G.mul (G.inv b) a) := by
    change S.act _ o = o
    rw [S.act_mul,e,← S.act_mul,G.inv_mul,S.act_one]
  have k := (mulH (D:=D) b _ f.1).trans
    (actH b (X.2 _ h) (Y.2 _ h) ((hc _ _).mp (f.2 _ h)))
  rwa [← G.mul_assoc,G.mul_inv,G.one_mul] at k

variable (D)
def extend (w : TransitiveWitness S o) : OMA.S_mo_503378.Functor (K S D o) (E S D) where
  obj X := ⟨fun i => D.actObj (w.reach i).1 X.1,fun g i =>
    (D.act_mul_obj _ _ _).symm.trans (orbit X (by rw [S.act_mul,(w.reach i).2,(w.reach _).2]))⟩
  map f := ⟨fun i => D.actHom (w.reach i).1 f.1,fun g i =>
    (hc _ _).mpr ((mulH (D:=D) g _ f.1).symm.trans
      (orbitH f (by rw [S.act_mul,(w.reach i).2,(w.reach _).2])))⟩
  map_id X := Subtype.ext (funext fun i => D.act_id _ _)
  map_comp g f := Subtype.ext (funext fun i => D.act_comp _ _ _)

def transitive (w : TransitiveWitness S o) : Strict (E S D) (K S D o) := by
  refine ⟨ev S D o,extend D w,?_,?_⟩
  · have p (X : (E S D).Obj) : (extend D w).obj ((ev S D o).obj X) = X :=
      Subtype.ext (funext fun i => (X.2 _ o).trans (congrArg X.1 (w.reach i).2))
    refine fe p fun {X Y} f => ?_
    exact injH (C:=E S D) (T:=fun x y => ∀ i, D.cat.Hom (x.1 i) (y.1 i))
      (fun a => a.1) (fun h => Subtype.ext h) (p X) (p Y)
      ((point (D:=D) (S:=S) (congrArg Subtype.val (p X)) (congrArg Subtype.val (p Y))).mpr
        fun i => ((hc _ _).mp (f.2 _ o)).trans (idx (S:=S) (D:=D) f.1 (w.reach i).2))
  · have p (X : (K S D o).Obj) : (ev S D o).obj ((extend D w).obj X) = X :=
      Subtype.ext (X.2 _ (w.reach o).2)
    refine fe p fun {X Y} f => ?_
    exact injH (C:=K S D o) (T:=fun x y => D.cat.Hom x.1 y.1)
      (fun a => a.1) (fun h => Subtype.ext h) (p X) (p Y)
      ((hc _ _).mp (f.2 _ (w.reach o).2))
end


abbrev P (D : GCat G) := PseudoFixedCat G D
abbrev L (D : GCat G) := FixedCat (ShimakawaCat G D) (allSubgroup G)
abbrev F (D : GCat G) := OMA.S_mo_503378.Functor (EG G) D.cat

def ar (X : F D) (x y : G.Carrier) := X.map (X:=x) (Y:=y) PUnit.unit

lemma path (X : F D) (x y z : G.Carrier) :
    D.cat.comp (ar X y z) (ar X x y) = ar X x z :=
  (X.map_comp (X:=x) (Y:=y) (Z:=z) PUnit.unit PUnit.unit).symm

lemma shift (X : (L D).Obj) (g x : G.Carrier) :
    D.actObj g (X.1.obj x) = X.1.obj (G.mul g x) := by
  have e : x = G.mul (G.inv g) (G.mul g x) := by rw [← G.mul_assoc,G.inv_mul,G.one_mul]
  exact (congrArg (fun i => D.actObj g (X.1.obj i)) e).trans
    (congrArg (fun Z : F D => Z.obj (G.mul g x)) (X.2 g trivial))

lemma shiftAr (X : (L D).Obj) (g x y : G.Carrier) :
    HEq (D.actHom g (ar X.1 x y)) (ar X.1 (G.mul g x) (G.mul g y)) := by
  have aux (Z : F D) (h : Z = X.1) : HEq (ar Z (G.mul g x) (G.mul g y))
      (ar X.1 (G.mul g x) (G.mul g y)) := by cases h; rfl
  refine HEq.trans ?_ (aux _ (X.2 g trivial))
  change HEq _ (D.actHom g (ar X.1 (G.mul (G.inv g) (G.mul g x)) (G.mul (G.inv g) (G.mul g y))))
  rw [← G.mul_assoc,← G.mul_assoc,G.inv_mul,G.one_mul,G.one_mul]

lemma shiftApp {X Y : (L D).Obj} (f : (L D).Hom X Y) (g x : G.Carrier) :
    HEq (D.actHom g (f.1.app x)) (f.1.app (G.mul g x)) := by
  have aux {U V : F D} (p : U = X.1) (q : V = Y.1) (a : NatTrans U V)
      (h : HEq a f.1) : HEq (a.app (G.mul g x)) (f.1.app (G.mul g x)) := by
    cases p; cases q; cases eq_of_heq h; rfl
  refine HEq.trans ?_ (aux (X.2 g trivial) (Y.2 g trivial) _ ((hc _ _).mp (f.2 g trivial)))
  change HEq _ (D.actHom g (f.1.app (G.mul (G.inv g) (G.mul g x))))
  rw [← G.mul_assoc,G.inv_mul,G.one_mul]

lemma origin (X : (L D).Obj) (g : G.Carrier) :
    D.actObj g (X.1.obj G.one) = X.1.obj g :=
  (shift X g _).trans (congrArg X.1.obj (G.mul_one g))

def back {a b c : A.Obj} (e : c = a) (i : CatIso A a b) : CatIso A c b := e.symm ▸ i

lemma backH {a b c : A.Obj} (e : c = a) (i : CatIso A a b) :
    HEq (back e i).hom i.hom := by cases e; rfl

def phi (X : (L D).Obj) (g : G.Carrier) :=
  back (origin X g) (CatIso.mk (C:=D.cat) (ar X.1 g G.one) (ar X.1 G.one g)
    ((path X.1 _ _ _).trans (X.1.map_id g)) ((path X.1 _ _ _).trans (X.1.map_id G.one)))

lemma ph (X : (L D).Obj) (g : G.Carrier) : HEq (phi X g).hom (ar X.1 g G.one) :=
  backH _ _

lemma dropId {a b c : A.Obj} (e : a = b) (f : A.Hom b c) :
    HEq (A.comp f (homCast e.symm rfl (A.id b))) f := by
  cases e; exact heq_of_eq (A.comp_id f)

def evalObj (X : (L D).Obj) : PseudoFixedObj G D where
  obj := X.1.obj G.one
  iso := phi X
  cocycle_one := eq_of_heq ((ph X _).trans ((heq_of_eq (X.1.map_id G.one)).trans
    (castH _ _ _).symm))
  cocycle_mul g h := by
    have a := (actH g (origin X h) rfl (ph X h)).trans (shiftAr X g h G.one)
    rw [G.mul_one] at a
    exact eq_of_heq ((ph X _).trans ((heq_of_eq (path X.1 (G.mul g h) g G.one).symm).trans
      (cp (origin X _) (origin X g) rfl (ph X g)
        ((dropId (D.act_mul_obj g h _) _).trans a)).symm))

def evalF (D : GCat G) : OMA.S_mo_503378.Functor (L D) (P D) where
  obj := evalObj
  map {X Y} f := ⟨f.1.app G.one,fun g => by
    have h := shiftApp f g G.one
    rw [G.mul_one] at h
    exact eq_of_heq ((cp (origin X g) rfl rfl (HEq.rfl) (ph X g)).trans
      ((heq_of_eq (f.1.natural (X:=g) (Y:=G.one) PUnit.unit).symm).trans
        (cp (origin X g) (origin Y g) rfl (ph Y g) h).symm))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma cancel {a b c d : A.Obj} (e : a = b) (i : CatIso A c d)
    {f : A.Hom a c} {k : A.Hom b c} (h : HEq (A.comp i.hom f) (A.comp i.hom k)) :
    HEq f k := by
  cases e
  have t := congrArg (A.comp i.inv) (eq_of_heq h)
  erw [← A.comp_assoc,← A.comp_assoc,i.inv_hom,A.id_comp,A.id_comp] at t
  exact heq_of_eq t

def frame (X : PseudoFixedObj G D) : F D where
  obj x := D.actObj x X.obj
  map {x y} _ := D.cat.comp (X.iso y).inv (X.iso x).hom
  map_id x := (X.iso x).inv_hom
  map_comp {x y z} _ _ := by
    erw [D.cat.comp_assoc,← D.cat.comp_assoc (X.iso y).hom,(X.iso y).hom_inv,D.cat.id_comp]

lemma law (X : PseudoFixedObj G D) (g x : G.Carrier) :
    HEq (X.iso (G.mul g x)).hom (D.cat.comp (X.iso g).hom (D.actHom g (X.iso x).hom)) :=
  (heq_of_eq (X.cocycle_mul g x)).trans
    (cp (D.act_mul_obj g x _) rfl rfl HEq.rfl (dropId (D.act_mul_obj g x _) _))

lemma triangle (X : PseudoFixedObj G D) (x y : G.Carrier) :
    D.cat.comp (X.iso y).hom (ar (frame X) x y) = (X.iso x).hom := by
  change D.cat.comp _ (D.cat.comp (X.iso y).inv _) = _
  erw [← D.cat.comp_assoc,(X.iso y).hom_inv,D.cat.id_comp]

lemma frameH (X : PseudoFixedObj G D) (g x y : G.Carrier) :
    HEq (ar (frame X) (G.mul g x) (G.mul g y)) (D.actHom g (ar (frame X) x y)) := by
  have h := cp (D.act_mul_obj g x X.obj).symm (D.act_mul_obj g y X.obj).symm rfl
    (law X g y).symm (castH (D.act_mul_obj g x X.obj) (D.act_mul_obj g y X.obj)
      (ar (frame X) (G.mul g x) (G.mul g y)))
  erw [triangle] at h
  have k := h.trans (law X g x)
  erw [D.cat.comp_assoc,← triangle X x y, D.act_comp] at k
  have t := cancel rfl (X.iso g) k
  have u := congrArg (D.cat.comp (D.actHom g (X.iso y).inv)) (eq_of_heq t)
  erw [← D.cat.comp_assoc,← D.cat.comp_assoc,← D.act_comp,(X.iso y).inv_hom,
    D.act_id,D.cat.id_comp,D.cat.id_comp] at u
  exact (castH _ _ _).symm.trans (heq_of_eq u)

lemma undo (G : Grp) (g x : G.Carrier) : G.mul g (G.mul (G.inv g) x) = x := by
  erw [← G.mul_assoc,G.mul_inv,G.one_mul]

def liftObj (X : PseudoFixedObj G D) : (L D).Obj :=
  ⟨frame X, fun g _ => by
    apply fe
    · intro x
      exact (D.act_mul_obj g (G.mul (G.inv g) x) _).symm.trans
        (congrArg (fun z => D.actObj z X.obj) (undo G g x))
    · intro x y u
      cases u
      have h := frameH X g (G.mul (G.inv g) x) (G.mul (G.inv g) y)
      erw [undo,undo] at h
      exact h.symm⟩

lemma ntH {X Y U V : F D} (p : X = U) (q : Y = V)
    {f : NatTrans X Y} {k : NatTrans U V} (h : ∀ i, HEq (f.app i) (k.app i)) :
    HEq f k := by
  cases p; cases q; cases f; cases k
  apply heq_of_eq; congr; funext i; exact eq_of_heq (h i)

def liftF (D : GCat G) : OMA.S_mo_503378.Functor (P D) (L D) where
  obj := liftObj
  map {X Y} f := ⟨⟨fun x => D.actHom x f.1,by
    intro x y u
    apply eq_of_heq
    apply cancel rfl (Y.iso y)
    apply heq_of_eq
    change D.cat.comp _ (D.cat.comp (ar (frame Y) x y) _) =
      D.cat.comp _ (D.cat.comp _ (ar (frame X) x y))
    erw [← D.cat.comp_assoc,triangle,← f.2,← D.cat.comp_assoc (Y.iso y).hom,
      ← f.2,D.cat.comp_assoc,triangle]; rfl⟩,fun g _ => by
        apply (hc _ _).mpr
        apply ntH ((liftObj X).2 g trivial) ((liftObj Y).2 g trivial)
        intro i
        have h := mulH (D:=D) g (G.mul (G.inv g) i) f.1
        erw [undo] at h
        exact h.symm⟩
  map_id X := Subtype.ext (eq_of_heq (ntH rfl rfl fun i => heq_of_eq (D.act_id i X.obj)))
  map_comp g f := Subtype.ext (eq_of_heq (ntH rfl rfl fun i => heq_of_eq (D.act_comp i g.1 f.1)))

lemma isoExt {x y : A.Obj} {i j : CatIso A x y} (h : i.hom = j.hom) : i = j := by
  have k : i.inv = j.inv := by
    calc
      _ = A.comp i.inv (A.comp j.hom j.inv) := by rw [j.hom_inv,A.comp_id]
      _ = _ := by rw [← h,← A.comp_assoc,i.inv_hom,A.id_comp]
  cases i; cases j; dsimp at h k; cases h; cases k; rfl

lemma pe {X Y : PseudoFixedObj G D} (p : X.obj = Y.obj)
    (q : ∀ g, HEq (X.iso g).hom (Y.iso g).hom) : X = Y := by
  cases X; cases Y; dsimp at p; cases p
  congr; funext g; exact isoExt (eq_of_heq (q g))

lemma roundP (X : PseudoFixedObj G D) : evalObj (liftObj X) = X := by
  refine pe (D.act_one_obj _) fun g => (ph (liftObj X) g).trans ?_
  have h := (heq_of_eq X.cocycle_one).trans (castH _ _ _)
  have k := cp rfl (D.act_one_obj _) rfl h (castH rfl (D.act_one_obj X.obj) (ar (frame X) g G.one)).symm
  erw [triangle,D.cat.id_comp] at k
  exact (castH _ _ _).symm.trans k.symm

lemma roundL (X : (L D).Obj) : liftObj (evalObj X) = X := by
  apply Subtype.ext
  refine fe (fun x => origin X x) fun {x y} u => ?_
  cases u
  have k := cp (origin X x) (origin X y) rfl (ph X y)
    (castH (origin X x) (origin X y) (ar (frame (evalObj X)) x y)).symm
  have t := (heq_of_eq (triangle (evalObj X) x y))
  have h := k.symm.trans (t.trans (ph X x))
  have j := cancel rfl (CatIso.mk (C:=D.cat) (ar X.1 y G.one) (ar X.1 G.one y)
    ((path X.1 _ _ _).trans (X.1.map_id y)) ((path X.1 _ _ _).trans (X.1.map_id G.one)))
    (h.trans (heq_of_eq (path X.1 x y G.one).symm))
  exact (hc _ _).mp (eq_of_heq j)

def shim (D : GCat G) : Strict (L D) (P D) := by
  refine ⟨evalF D,liftF D,fe roundL ?_,fe roundP ?_⟩
  · intro X Y f
    refine injH (C:=L D) (T:=fun x y => NatTrans x.1 y.1) (fun a => a.1)
      (fun h => Subtype.ext h) (roundL X) (roundL Y) ?_
    apply ntH (congrArg Subtype.val (roundL X)) (congrArg Subtype.val (roundL Y))
    intro i
    have h := shiftApp f i G.one
    erw [G.mul_one] at h
    exact h
  · intro X Y f
    exact injH (C:=P D) (T:=fun x y => D.cat.Hom x.obj y.obj) (fun a => a.1)
      (fun h => Subtype.ext h) (roundP X) (roundP Y) ((hc _ _).mp (D.act_one_hom f.1))

lemma be {α β : Type} {a b : Bijection α β} (h : ∀ i, a.toFun i = b.toFun i) : a = b := by
  have k : a.invFun = b.invFun := by
    funext j
    exact (b.left_inv _).symm.trans (congrArg b.invFun ((h _).symm.trans (a.right_inv j)))
  have l := funext h
  cases a; cases b; dsimp at k l; cases k; cases l; rfl

abbrev T (G : Grp) := trivialGCat G FinSetIso

def toSet (X : PseudoFixedObj G (T G)) : FinGSet G where
  n := X.obj
  act g := (X.iso g).hom.toFun
  act_one i := congrArg (fun b : Bijection (Fin X.obj) (Fin X.obj) => b.toFun i) X.cocycle_one
  act_mul g h i := congrArg (fun b : Bijection (Fin X.obj) (Fin X.obj) => b.toFun i)
    (X.cocycle_mul g h)

def perm (X : FinGSet G) (g : G.Carrier) : Bijection (Fin X.n) (Fin X.n) :=
  ⟨X.act g,X.act (G.inv g),fun i => by rw [← X.act_mul,G.inv_mul,X.act_one],
    fun i => by rw [← X.act_mul,G.mul_inv,X.act_one]⟩

def ofSet (X : FinGSet G) : PseudoFixedObj G (T G) where
  obj := X.n
  iso g := ⟨perm X g,perm X (G.inv g),be (perm X g).left_inv,be (perm X g).right_inv⟩
  cocycle_one := be X.act_one
  cocycle_mul g h := be (X.act_mul g h)

def sets (G : Grp) : Strict (P (T G)) (FinGSetCat G) := by
  let f : OMA.S_mo_503378.Functor (P (T G)) (FinGSetCat G) :=
    ⟨toSet,fun {X Y} a => ⟨a.1,fun g i =>
      congrArg (fun b : Bijection (Fin X.obj) (Fin Y.obj) => b.toFun i) (a.2 g)⟩,
      fun _ => rfl,fun _ _ => rfl⟩
  let r : OMA.S_mo_503378.Functor (FinGSetCat G) (P (T G)) :=
    ⟨ofSet,fun a => ⟨a.1,fun g => be (a.2 g)⟩,fun _ => rfl,fun _ _ => rfl⟩
  have p (X : (P (T G)).Obj) : r.obj (f.obj X) = X :=
    pe rfl fun g => heq_of_eq (be fun _ => rfl)
  refine ⟨f,r,fe p ?_,rfl⟩
  intro X Y a
  exact injH (C:=P (T G)) (T:=fun x y => FinSetIso.Hom x.obj y.obj) (fun b => b.1)
    (fun h => Subtype.ext h) (p X) (p Y) HEq.rfl

abbrev group (A : AbGrp) : AddCommGroup A.Carrier := by
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  exact {
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  neg_add_cancel := A.neg_add
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec }

section
variable {N : CommMon} {R : AbGrp} (f : MonHom N R.toCommMon)
local instance inst (R : AbGrp) : AddCommGroup R.Carrier := group R
local instance instM (R : AbGrp) : AddCommGroup R.toCommMon.Carrier := group R

lemma fa (x y : N.Carrier) : f.toFun (N.add x y) = f.toFun x + f.toFun y := f.map_add x y
lemma fz : f.toFun N.zero = 0 := f.map_zero

def lift : AbGrpHom (GrothGrp N) R where
  toFun := Quot.lift (fun p => f.toFun p.1 - f.toFun p.2) (by
    rintro ⟨x,y⟩ ⟨u,v⟩ ⟨e,h⟩
    have k := congrArg f.toFun h
    simp only [fa,add_left_inj] at k
    exact sub_eq_sub_iff_add_eq_add.mpr k)
  map_zero := sub_self _
  map_add a b := by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    change f.toFun (N.add p.1 q.1) - f.toFun (N.add p.2 q.2) =
      (f.toFun p.1 - f.toFun p.2) + (f.toFun q.1 - f.toFun q.2)
    rw [fa,fa]; abel

lemma uniqueLift : ∃ g : AbGrpHom (GrothGrp N) R,
    (∀ x, g.toFun ((grothMap N).toFun x) = f.toFun x) ∧
    ∀ k : AbGrpHom (GrothGrp N) R,
      (∀ x, k.toFun ((grothMap N).toFun x) = f.toFun x) → k = g := by
  refine ⟨lift f,fun x => show f.toFun x - f.toFun N.zero = _ by rw [fz,sub_zero],?_⟩
  intro k hk
  suffices k.toFun = (lift f).toFun by
    cases k; unfold lift at this ⊢; dsimp at this; cases this; rfl
  funext a
  induction a using Quot.ind with | _ p =>
  have e : (GrothGrp N).add (Quot.mk (GrothRel N) p) ((grothMap N).toFun p.2) =
      (grothMap N).toFun p.1 := by
    apply Quot.sound
    refine ⟨N.zero,?_⟩
    change N.add (N.add (N.add p.1 p.2) N.zero) N.zero =
      N.add (N.add p.1 (N.add p.2 N.zero)) N.zero
    rw [N.add_assoc p.1 p.2]
  apply eq_sub_iff_add_eq.mpr
  rw [← hk,← hk]
  exact (k.map_add _ _).symm.trans (congrArg k.toFun e)

def complete (inj : Function.Injective f.toFun)
    (sur : ∀ z : R.Carrier, ∃ x y, R.add z (f.toFun y) = f.toFun x) :
    AbGrpIso (GrothGrp N) R := by
  have bi : Function.Bijective (lift f).toFun := by
    constructor
    · intro a b
      induction a using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      intro e
      change f.toFun p.1 - f.toFun p.2 = f.toFun q.1 - f.toFun q.2 at e
      apply Quot.sound
      refine ⟨N.zero,congrArg (fun z => N.add z N.zero) (inj ?_)⟩
      rw [fa,fa,sub_eq_sub_iff_add_eq_add.mp e]
    · intro z
      obtain ⟨x,y,h⟩ := sur z
      exact ⟨Quot.mk (GrothRel N) (x,y),(eq_sub_iff_add_eq.mpr h).symm⟩
  let e := Equiv.ofBijective _ bi
  exact ⟨lift f,⟨e.symm, e.injective ((e.apply_symm_apply _).trans (lift f).map_zero.symm),
    fun a b => e.injective ((e.apply_symm_apply _).trans (((lift f).map_add _ _).trans
      (congrArg₂ R.add (e.apply_symm_apply a) (e.apply_symm_apply b))).symm)⟩,
    e.symm_apply_apply,e.apply_symm_apply⟩
end

abbrev C2 := FinGSet c2Grp
abbrev flip (X : C2) := X.act true
lemma twice (X : C2) (i : Fin X.n) : flip X (flip X i) = i :=
  (X.act_mul true true i).symm.trans (X.act_one i)

abbrev Fix (X : C2) := {i : Fin X.n // flip X i = i}
abbrev Rep (X : C2) := {i : Fin X.n // i < flip X i}
abbrev Model (X : C2) := Fix X ⊕ Rep X × Bool

def decode (X : C2) : Model X → Fin X.n
  | .inl i => i.1
  | .inr (i,false) => i.1
  | .inr (i,true) => flip X i.1

def encode (X : C2) (i : Fin X.n) : Model X :=
  if h : flip X i = i then .inl ⟨i,h⟩
  else if k : i < flip X i then .inr (⟨i,k⟩,false)
  else .inr (⟨flip X i,by rw [twice]; exact lt_of_le_of_ne (le_of_not_gt k) h⟩,true)

def model (X : C2) : Model X ≃ Fin X.n where
  toFun := decode X
  invFun := encode X
  left_inv := by
    rintro (i|⟨i,_|_⟩)
    · simp [decode,encode,i.2]
    · simp [decode,encode,i.2.ne',i.2]
    · simp [decode,encode,twice,i.2.ne,not_lt.mpr i.2.le]
  right_inv i := by
    unfold encode
    split
    · rfl
    split
    · rfl
    exact twice X i

abbrev count (X : C2) := Fintype.card (Fix X)
abbrev pairs (X : C2) := Fintype.card (Rep X)
lemma size (X : C2) : count X + pairs X * 2 = X.n := by
  simpa [Model,count,pairs] using Fintype.card_congr (model X)

def cls (X : C2) : (burnsideMon c2Grp).Carrier := Quot.mk _ X

lemma isoClass (X Y : C2) (e : Fin X.n ≃ Fin Y.n)
    (h : ∀ i, e (flip X i) = flip Y (e i)) : cls X = cls Y := by
  have k (g : c2Grp.Carrier) (i : Fin X.n) : e (X.act g i) = Y.act g (e i) := by
    change Bool at g
    cases g
    · exact (congrArg e (X.act_one i)).trans (Y.act_one _).symm
    exact h i
  apply Quot.sound
  exact ⟨⟨⟨⟨e,e.symm,e.left_inv,e.right_inv⟩,k⟩,
    ⟨⟨e.symm,e,e.right_inv,e.left_inv⟩,fun g i => e.injective (by
      change e (e.symm _) = e (X.act g (e.symm i))
      rw [e.apply_symm_apply,k,e.apply_symm_apply])⟩,
    Subtype.ext (be e.left_inv),Subtype.ext (be e.right_inv)⟩⟩

def toggle {α β : Type} : α ⊕ β × Bool → α ⊕ β × Bool
  | .inl i => .inl i
  | .inr (i,b) => .inr (i,!b)

lemma swap (X : C2) (a : Model X) : flip X (model X a) = model X (toggle a) := by
  rcases a with i|⟨i,_|_⟩
  · exact i.2
  · rfl
  · exact twice X _

lemma classify (X Y : C2) (p : count X = count Y) (q : pairs X = pairs Y) :
    cls X = cls Y := by
  let e : Model X ≃ Model Y := Equiv.sumCongr (Fintype.equivOfCardEq p)
    (Equiv.prodCongr (Fintype.equivOfCardEq q) (Equiv.refl Bool))
  apply isoClass X Y ((model X).symm.trans (e.trans (model Y)))
  intro i
  obtain ⟨a,rfl⟩ := (model X).surjective i
  simp only [Equiv.trans_apply,swap,Equiv.symm_apply_apply]
  rcases a with i|⟨i,b⟩ <;> rfl

lemma invariant {X Y : C2} (e : Fin X.n ≃ Fin Y.n)
    (h : ∀ i, e (flip X i) = flip Y (e i)) : count X = count Y ∧ pairs X = pairs Y := by
  have p : count X = count Y := Fintype.card_congr
    (Equiv.subtypeEquiv e fun i => by rw [← h,e.injective.eq_iff])
  have n : X.n = Y.n := by simpa using Fintype.card_congr e
  exact ⟨p,by have := size X; have := size Y; omega⟩

lemma sumCount (X Y : C2) : count (finGSetSum X Y) = count X + count Y := by
  let e : Fin X.n ⊕ Fin Y.n ≃ Fin (finGSetSum X Y).n := finSumFinEquiv
  let p : Fin X.n ⊕ Fin Y.n → Prop := Sum.elim (fun i => flip X i = i) (fun i => flip Y i = i)
  have he : ∀ i, p i ↔ flip (finGSetSum X Y) (e i) = e i := by
    rintro (i|i)
    · change flip X i = i ↔ flip (finGSetSum X Y) (Fin.castAdd Y.n i) = Fin.castAdd Y.n i
      simp [flip,finGSetSum,i.isLt,Fin.ext_iff]
    · change flip Y i = i ↔ flip (finGSetSum X Y) (Fin.natAdd X.n i) = Fin.natAdd X.n i
      simp [flip,finGSetSum,Fin.ext_iff]
  let a : Fix X ⊕ Fix Y ≃ Fix (finGSetSum X Y) :=
    (Equiv.subtypeSum (p:=p)).symm.trans (Equiv.subtypeEquiv e he)
  exact (Fintype.card_congr a).symm.trans (Fintype.card_sum)

abbrev BMon := burnsideMon c2Grp

def marks : MonHom BMon intProdAbGrp.toCommMon where
  toFun := Quot.lift (fun X : C2 => ((count X : ℤ),(pairs X : ℤ))) (by
    rintro X Y ⟨i⟩
    let b := i.hom.1
    have h := invariant (X:=X) (Y:=Y) ⟨b.toFun,b.invFun,b.left_inv,b.right_inv⟩ (i.hom.2 true)
    exact Prod.ext (congrArg Int.ofNat h.1) (congrArg Int.ofNat h.2))
  map_zero := by
    have h := size (finGSetEmpty c2Grp)
    change _ = 0 at h
    change ((count (finGSetEmpty c2Grp) : ℤ),(pairs (finGSetEmpty c2Grp) : ℤ)) = (0,0)
    apply Prod.ext <;> dsimp <;> omega
  map_add a b := by
    induction a using Quot.ind with | _ X =>
    induction b using Quot.ind with | _ Y =>
    have h := size (finGSetSum X Y)
    change _ = X.n + Y.n at h
    have := size X
    have := size Y
    have := sumCount X Y
    change ((count (finGSetSum X Y) : ℤ),(pairs (finGSetSum X Y) : ℤ)) =
      ((count X : ℤ) + count Y,(pairs X : ℤ) + pairs Y)
    apply Prod.ext <;> dsimp <;> omega

lemma markInj : Function.Injective marks.toFun := by
  intro a b
  induction a using Quot.ind with | _ X =>
  induction b using Quot.ind with | _ Y =>
  intro h
  change ((count X : ℤ),(pairs X : ℤ)) = ((count Y : ℤ),(pairs Y : ℤ)) at h
  simp only [Prod.mk.injEq,Int.ofNat_inj] at h
  exact classify X Y h.1 h.2

def single : C2 := ⟨1,fun _ i => i,fun _ => rfl,fun _ _ _ => rfl⟩
def free : C2 := ⟨2,fun g i => Bool.rec i i.rev g,fun _ => rfl,by
  intro g h i
  change Bool at g h
  cases g <;> cases h <;> first | rfl | exact (Fin.rev_rev i).symm⟩

lemma gen (m n : ℕ) : ∃ a, marks.toFun a = ((m : ℤ),(n : ℤ)) := by
  have one : marks.toFun (cls single) = ((1 : ℤ),(0 : ℤ)) := by
    change ((count single : ℤ),(pairs single : ℤ)) = _
    have h := size single
    change _ = 1 at h
    apply Prod.ext <;> dsimp <;> omega
  have two : marks.toFun (cls free) = ((0 : ℤ),(1 : ℤ)) := by
    change ((count free : ℤ),(pairs free : ℤ)) = _
    have h := size free
    change _ = 2 at h
    have k : 0 < pairs free := Fintype.card_pos_iff.mpr ⟨⟨⟨0,by decide⟩,by decide⟩⟩
    apply Prod.ext <;> dsimp <;> omega
  induction n with
  | zero =>
    induction m with
    | zero => exact ⟨_,marks.map_zero⟩
    | succ m ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨BMon.add a (cls single),(marks.map_add _ _).trans ?_⟩
      rw [ha,one]
      exact Prod.ext (by change (m : ℤ) + 1 = _; omega) rfl
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨BMon.add a (cls free),(marks.map_add _ _).trans ?_⟩
    rw [ha,two]
    exact Prod.ext (Int.add_zero _) (by change (n : ℤ) + 1 = _; omega)

abbrev NM := naiveFinMon c2Grp

def number : MonHom NM intAbGrp.toCommMon where
  toFun := Quot.lift (fun x => Int.ofNat x.1) (by
    rintro x y ⟨i⟩
    let b := i.hom.1
    let n : ℕ := x.1
    let m : ℕ := y.1
    have e : Fin n ≃ Fin m := ⟨b.toFun,b.invFun,b.left_inv,b.right_inv⟩
    have h : n = m := (Fintype.card_fin n).symm.trans ((Fintype.card_congr e).trans (Fintype.card_fin m))
    exact congrArg Int.ofNat h)
  map_zero := rfl
  map_add a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact Int.natCast_add (x.1 : ℕ) y.1

def rankOne : AbGrpIso (GrothGrp NM) intAbGrp := by
  apply complete number
  · intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    intro h
    exact congrArg (Quot.mk _) (Subtype.ext (Int.ofNat_inj.mp h))
  · intro z
    change ℤ at z
    refine ⟨Quot.mk _ ⟨z.toNat,fun _ _ => rfl⟩,Quot.mk _ ⟨(-z).toNat,fun _ _ => rfl⟩,?_⟩
    change z + ((-z).toNat : ℤ) = (z.toNat : ℤ)
    omega

def rankTwo : AbGrpIso (GrothGrp BMon) intProdAbGrp := by
  apply complete marks markInj
  rintro ⟨a,b⟩
  obtain ⟨x,hx⟩ := gen a.toNat b.toNat
  obtain ⟨y,hy⟩ := gen (-a).toNat (-b).toNat
  refine ⟨x,y,?_⟩
  rw [hx,hy]
  change (a + ((-a).toNat : ℤ),b + ((-b).toNat : ℤ)) = ((a.toNat : ℤ),(b.toNat : ℤ))
  apply Prod.ext <;> dsimp <;> omega

lemma distinct : ¬ Nonempty (AbGrpIso (GrothGrp BMon) (GrothGrp NM)) := by
  rintro ⟨e⟩
  let f : ℤ → ℤ × ℤ := fun z => rankTwo.hom.toFun (e.inv.toFun (rankOne.inv.toFun z))
  have add (a b : ℤ) : f (a + b) = ((f a).1 + (f b).1,(f a).2 + (f b).2) := by
    unfold f
    change rankTwo.hom.toFun (e.inv.toFun (rankOne.inv.toFun (intAbGrp.add a b))) = _
    erw [rankOne.inv.map_add,e.inv.map_add,rankTwo.hom.map_add]
    rfl
  have sur (p : ℤ × ℤ) : ∃ z, f z = p := by
    refine ⟨rankOne.hom.toFun (e.hom.toFun (rankTwo.inv.toFun p)),?_⟩
    unfold f
    erw [rankOne.left_inv,e.left_inv,rankTwo.right_inv]
  obtain ⟨a,ha⟩ := sur (1,0)
  obtain ⟨b,hb⟩ := sur (0,1)
  have odd (x : ℤ) (h : (f x).1 = 1 ∨ (f x).2 = 1) : x % 2 = 1 := by
    by_contra hn
    have t : x = x / 2 + x / 2 := by omega
    rw [t,add] at h
    dsimp at h
    omega
  have := odd a (by rw [ha]; exact .inl rfl)
  have := odd b (by rw [hb]; exact .inr rfl)
  have := odd (a+b) (by rw [add,ha,hb]; exact .inl rfl)
  omega

end
end Sol
open Sol

theorem OMA.solution : type_of% @OMA.S_mo_503378.main :=
  ⟨fun _ D => ⟨(shim D).eqv⟩,
   fun _ S D => ⟨(maps S D).eqv⟩,
   fun _ _ _ w D => ⟨(transitive D w).eqv⟩,
   fun G => ⟨((shim (T G)).chain (sets G)).eqv⟩,
   fun _ _ f => uniqueLift f,
   ⟨rankTwo⟩,⟨rankOne⟩,distinct⟩
