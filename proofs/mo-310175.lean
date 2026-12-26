import OMAStatements.S_mo_310175
import Mathlib.Data.Quot

namespace OMA.S_mo_310175.Sol

variable {A : RelCat} {D : SmallCat}

def fw {x y : A.cat.Obj} (f : A.cat.Hom x y) : (HoCat A).Hom x y :=
  Quot.mk (HoRel A) (.fwd f (.nil y))

def bw {x y : A.cat.Obj} (f : A.cat.Hom x y) (hf : A.W f) : (HoCat A).Hom y x :=
  Quot.mk (HoRel A) (.bwd f hf (.nil x))

def paths (F : RelFunctor A A) {x y : A.cat.Obj} :
    ZigZag A x y → ZigZag A (F.toFunctor.obj x) (F.toFunctor.obj y)
  | .nil _ => .nil _
  | .fwd f p => .fwd (F.toFunctor.map f) (paths F p)
  | .bwd f hf p => .bwd (F.toFunctor.map f) (F.map_W hf) (paths F p)

theorem respects (F : RelFunctor A A) {x y : A.cat.Obj} {p q : ZigZag A x y}
    (h : HoRel A p q) : HoRel A (paths F p) (paths F q) := by
  induction h with
  | fwd_id p =>
    rw [paths, F.toFunctor.map_id]
    exact .fwd_id _
  | fwd_comp f g p =>
    rw [paths, paths, paths, F.toFunctor.map_comp]
    exact .fwd_comp _ _ _
  | bwd_fwd w hw p => exact .bwd_fwd _ (F.map_W hw) _
  | fwd_bwd w hw p => exact .fwd_bwd _ (F.map_W hw) _
  | cong_fwd f _ ih => exact .cong_fwd _ ih
  | cong_bwd w hw _ ih => exact .cong_bwd _ (F.map_W hw) ih

theorem paths_append (F : RelFunctor A A) {x y z : A.cat.Obj}
    (p : ZigZag A x y) (q : ZigZag A y z) :
    paths F (p.append q) = (paths F p).append (paths F q) := by
  induction p with
  | nil => rfl
  | fwd f _ ih => exact congrArg (ZigZag.fwd _) (ih q)
  | bwd f hf _ ih => exact congrArg (ZigZag.bwd _ (F.map_W hf)) (ih q)

def liftF (F : RelFunctor A A) : CatFunctor (HoCat A) (HoCat A) where
  obj := F.toFunctor.obj
  map := Quot.lift (fun p => Quot.mk (HoRel A) (paths F p))
    (fun _ _ h => Quot.sound (respects F h))
  map_id := fun _ => rfl
  map_comp := fun g f => by
    induction f using Quot.ind with | _ p =>
    induction g using Quot.ind with | _ q =>
    exact congrArg (Quot.mk (HoRel A)) (paths_append F p q)

theorem natural (F G : CatFunctor (HoCat A) D)
    (t : ∀ a, D.Hom (F.obj a) (G.obj a))
    (h : ∀ {a b : A.cat.Obj} (f : A.cat.Hom a b),
      D.comp (t b) (F.map (fw (A := A) f)) = D.comp (G.map (fw (A := A) f)) (t a))
    {x y} (u : (HoCat A).Hom x y) :
    D.comp (t y) (F.map u) = D.comp (G.map u) (t x) := by
  induction u using Quot.ind with | _ p =>
  induction p with
  | nil a =>
    change D.comp _ (F.map ((HoCat A).id a)) = D.comp (G.map ((HoCat A).id a)) _
    erw [F.map_id, G.map_id, D.comp_id, D.id_comp]
  | fwd f p ih =>
    let v := (HoCat A).comp (Quot.mk (HoRel A) p) (fw (A := A) f)
    change D.comp _ (F.map v) = D.comp (G.map v) _
    unfold v
    erw [F.map_comp, G.map_comp, ← D.assoc, ih, D.assoc, h, D.assoc]
  | @bwd a b c w hw p ih =>
    let i := bw (A := A) w hw
    let j := fw (A := A) w
    have e : D.comp (G.map i) (G.map j) = D.id (G.obj b) := by
      erw [← G.map_comp, show (HoCat A).comp i j = (HoCat A).id b from
        Quot.sound (HoRel.bwd_fwd (R := A) w hw (.nil b)), G.map_id]
    have d : D.comp (F.map j) (F.map i) = D.id (F.obj a) := by
      erw [← F.map_comp, show (HoCat A).comp j i = (HoCat A).id a from
        Quot.sound (HoRel.fwd_bwd (R := A) w hw (.nil a)), F.map_id]
    have hi : D.comp (t b) (F.map i) = D.comp (G.map i) (t a) := by
      erw [← D.id_comp (D.comp (t b) _), ← e, D.assoc, ← D.assoc (G.map j),
        ← h w, D.assoc, d, D.comp_id]
    change D.comp _ (F.map ((HoCat A).comp (Quot.mk (HoRel A) p) i)) =
      D.comp (G.map ((HoCat A).comp (Quot.mk (HoRel A) p) i)) _
    erw [F.map_comp, G.map_comp, ← D.assoc, ih, D.assoc, hi, D.assoc]

theorem square {a b c d : D.Obj} (e : a = b) (k : c = d)
    (f : D.Hom a c) (g : D.Hom b d) :
    homCast e k f = g ↔
      D.comp (homCast rfl k (D.id c)) f = D.comp g (homCast rfl e (D.id a)) := by
  cases e
  cases k
  rw [show homCast (C := D) rfl rfl (D.id c) = D.id c from rfl,
      show homCast (C := D) rfl rfl (D.id a) = D.id a from rfl, D.id_comp, D.comp_id]
  exact Iff.rfl

theorem extend (F G : CatFunctor (HoCat A) D) (e : ∀ x, F.obj x = G.obj x)
    (h : ∀ {x y : A.cat.Obj} (f : A.cat.Hom x y),
      homCast (e x) (e y) (F.map (fw (A := A) f)) = G.map (fw (A := A) f))
    {x y} (u : (HoCat A).Hom x y) :
    homCast (e x) (e y) (F.map u) = G.map u :=
  (square _ _ _ _).mpr (natural F G (fun a => homCast rfl (e a) (D.id _))
    (fun f => (square _ _ _ _).mp (h f)) u)

theorem castFw {a b c d : A.cat.Obj} (e : a = b) (k : c = d)
    (f : A.cat.Hom a c) (g : A.cat.Hom b d) (h : homCast e k f = g) :
    homCast (C := HoCat A) e k (fw (A := A) f) = fw (A := A) g := by
  cases e
  cases k
  exact congrArg (fw (A := A)) h

def chain (F G : CatFunctor D D) : CatFunctor D D where
  obj := fun x => F.obj (G.obj x)
  map := fun f => F.map (G.map f)
  map_id := fun x => by rw [G.map_id, F.map_id]
  map_comp := fun g f => by rw [G.map_comp, F.map_comp]

def ident (C : SmallCat) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem castComp {a b c d e f : D.Obj} (ha : a = b) (hc : c = d) (he : e = f)
    (g : D.Hom c e) (u : D.Hom a c) :
    homCast ha he (D.comp g u) = D.comp (homCast hc he g) (homCast ha hc u) := by
  cases ha
  cases hc
  cases he
  rfl

variable (R : RelMonoidalCat)

abbrev H := HoCat R.toRelCat

def L (a : R.mon.cat.Obj) : CatFunctor (H R) (H R) :=
  liftF (A := R.toRelCat)
    { toFunctor :=
        { obj := R.mon.tensorObj a
          map := fun f => R.mon.tensorHom (R.mon.cat.id a) f
          map_id := R.mon.tensor_id a
          map_comp := fun g f => by erw [← R.mon.tensor_comp, R.mon.cat.id_comp]; rfl }
      map_W := fun h => R.W_tensor (R.W_id a) h }

def P (a : R.mon.cat.Obj) : CatFunctor (H R) (H R) :=
  liftF (A := R.toRelCat)
    { toFunctor :=
        { obj := fun b => R.mon.tensorObj b a
          map := fun f => R.mon.tensorHom f (R.mon.cat.id a)
          map_id := fun x => R.mon.tensor_id x a
          map_comp := fun g f => by erw [← R.mon.tensor_comp, R.mon.cat.id_comp]; rfl }
      map_W := fun h => R.W_tensor h (R.W_id a) }

theorem joinFw {x y z : A.cat.Obj} (g : A.cat.Hom y z) (f : A.cat.Hom x y) :
    (HoCat A).comp (fw (A := A) g) (fw (A := A) f) = fw (A := A) (A.cat.comp g f) :=
  Quot.sound (HoRel.fwd_comp (R := A) f g (.nil z))

theorem interchange {a b c d : R.mon.cat.Obj} (u : (H R).Hom a b) (v : (H R).Hom c d) :
    (H R).comp ((L R b).map v) ((P R c).map u) =
    (H R).comp ((P R d).map u) ((L R a).map v) := by
  refine natural (A := R.toRelCat) (P R c) (P R d) (fun x => (L R x).map v) ?_ u
  intro x y f
  symm
  refine natural (A := R.toRelCat) (L R x) (L R y)
    (fun z => (P R z).map (fw (A := R.toRelCat) f)) ?_ v
  intro s t g
  let j := @fw R.toRelCat
  change (H R).comp (j (R.mon.tensorHom f (R.mon.cat.id t)))
      (j (R.mon.tensorHom (R.mon.cat.id x) g)) =
    (H R).comp (j (R.mon.tensorHom (R.mon.cat.id y) g))
      (j (R.mon.tensorHom f (R.mon.cat.id s)))
  unfold j
  erw [joinFw, joinFw, ← R.mon.tensor_comp, ← R.mon.tensor_comp,
    R.mon.cat.id_comp, R.mon.cat.comp_id, R.mon.cat.comp_id, R.mon.cat.id_comp]

theorem assocP (b c : R.mon.cat.Obj) {x y} (f : (H R).Hom x y) :
    homCast (C := H R) (R.mon.tensor_assoc x b c) (R.mon.tensor_assoc y b c)
      ((P R c).map ((P R b).map f)) = (P R (R.mon.tensorObj b c)).map f := by
  refine extend (A := R.toRelCat) (chain (P R c) (P R b)) (P R (R.mon.tensorObj b c))
    (fun a => R.mon.tensor_assoc a b c) ?_ f
  intro a d u
  have h := R.mon.tensorHom_assoc u (R.mon.cat.id b) (R.mon.cat.id c)
  erw [R.mon.tensor_id] at h
  exact castFw (A := R.toRelCat) _ _ _ _ h

theorem assocMid (a c : R.mon.cat.Obj) {x y} (f : (H R).Hom x y) :
    homCast (C := H R) (R.mon.tensor_assoc a x c) (R.mon.tensor_assoc a y c)
      ((P R c).map ((L R a).map f)) = (L R a).map ((P R c).map f) := by
  refine extend (A := R.toRelCat) (chain (P R c) (L R a)) (chain (L R a) (P R c))
    (fun b => R.mon.tensor_assoc a b c) ?_ f
  intro b d u
  exact castFw (A := R.toRelCat) _ _ _ _
    (R.mon.tensorHom_assoc (R.mon.cat.id a) u (R.mon.cat.id c))

theorem assocL (a b : R.mon.cat.Obj) {x y} (f : (H R).Hom x y) :
    homCast (C := H R) (R.mon.tensor_assoc a b x) (R.mon.tensor_assoc a b y)
      ((L R (R.mon.tensorObj a b)).map f) = (L R a).map ((L R b).map f) := by
  refine extend (A := R.toRelCat) (L R (R.mon.tensorObj a b)) (chain (L R a) (L R b))
    (R.mon.tensor_assoc a b) ?_ f
  intro c d u
  have h := R.mon.tensorHom_assoc (R.mon.cat.id a) (R.mon.cat.id b) u
  erw [R.mon.tensor_id] at h
  exact castFw (A := R.toRelCat) _ _ _ _ h

def tensor {a b c d : R.mon.cat.Obj} (f : (H R).Hom a b) (g : (H R).Hom c d) :
    (H R).Hom (R.mon.tensorObj a c) (R.mon.tensorObj b d) :=
  (H R).comp ((L R b).map g) ((P R c).map f)

def localized : StrictMonCat where
  cat := H R
  unit := R.mon.unit
  tensorObj := R.mon.tensorObj
  tensorHom := tensor R
  tensor_id := fun x y => rfl
  tensor_comp := fun {a b c d e k} g f v u => by
    unfold tensor
    erw [CatFunctor.map_comp, CatFunctor.map_comp, (H R).assoc,
      ← (H R).assoc ((L R c).map u), interchange R g u,
      (H R).assoc ((P R e).map g), (H R).assoc]
    rfl
  tensor_assoc := R.mon.tensor_assoc
  left_unit := R.mon.left_unit
  right_unit := R.mon.right_unit
  tensorHom_assoc := fun {a b c d e k} f g h => by
    unfold tensor
    erw [CatFunctor.map_comp, CatFunctor.map_comp,
      castComp (D := H R) (R.mon.tensor_assoc a c e) (R.mon.tensor_assoc b d e)
        (R.mon.tensor_assoc b d k),
      castComp (D := H R) (R.mon.tensor_assoc a c e) (R.mon.tensor_assoc b c e)
        (R.mon.tensor_assoc b d e),
      assocL, assocMid, assocP, (H R).assoc]
    rfl
  tensorHom_left_unit := fun f => by
    unfold tensor
    erw [CatFunctor.map_id, (H R).comp_id]
    refine extend (A := R.toRelCat) (L R R.mon.unit) (ident (H R)) R.mon.left_unit ?_ f
    intro x y u
    exact castFw (A := R.toRelCat) _ _ _ _ (R.mon.tensorHom_left_unit u)
  tensorHom_right_unit := fun f => by
    unfold tensor
    erw [CatFunctor.map_id, (H R).id_comp]
    refine extend (A := R.toRelCat) (P R R.mon.unit) (ident (H R)) R.mon.right_unit ?_ f
    intro x y u
    exact castFw (A := R.toRelCat) _ _ _ _ (R.mon.tensorHom_right_unit u)

variable (X : SimpMonoidalCat)

theorem edgeId {a b} (f : X.Hom 0 a b) : SimpHomEdge X f f := by
  let s : SimplexMap 1 0 := ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _⟩
  have h (i : SimplexMap 0 1) : SimplexMap.comp s i = SimplexMap.id 0 := by
    change SimplexMap.mk _ _ = SimplexMap.mk _ _
    congr 1
    funext j
    exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)).symm
  refine ⟨X.reindex s f, ?_, ?_⟩ <;> rw [← X.reindex_comp, h, X.reindex_id]

theorem edgeTensor {a b c d} {f f' : X.Hom 0 a b} {g g' : X.Hom 0 c d}
    (h : SimpHomEdge X f f') (k : SimpHomEdge X g g') :
    SimpHomEdge X (X.tensorHom f g) (X.tensorHom f' g') := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := k
  exact ⟨X.tensorHom u v, X.tensor_reindex _ _ _, X.tensor_reindex _ _ _⟩

theorem castPi {a b c d : X.Obj} (e : a = b) (k : c = d)
    (f : X.Hom 0 a c) (g : X.Hom 0 b d) (h : (e ▸ k ▸ f) = g) :
    homCast (C := pi0Cat X) e k (Quot.mk (SimpHomEdge X) f) = Quot.mk (SimpHomEdge X) g := by
  cases e
  cases k
  exact congrArg (Quot.mk (SimpHomEdge X)) h

def components : StrictMonCat where
  cat := pi0Cat X
  unit := X.unit
  tensorObj := X.tensorObj
  tensorHom := Quot.map₂ X.tensorHom
    (fun f _ _ h => edgeTensor X (edgeId X f) h)
    (fun _ _ g h => edgeTensor X h (edgeId X g))
  tensor_id := fun x y => congrArg (Quot.mk (SimpHomEdge X)) (X.tensor_id 0 x y)
  tensor_comp := fun g f v u => by
    induction g using Quot.ind with | _ g =>
    induction f using Quot.ind with | _ f =>
    induction v using Quot.ind with | _ v =>
    induction u using Quot.ind with | _ u =>
    exact congrArg (Quot.mk (SimpHomEdge X)) (X.tensor_comp g f v u)
  tensor_assoc := X.tensor_assoc
  left_unit := X.left_unit
  right_unit := X.right_unit
  tensorHom_assoc := fun f g h => by
    induction f using Quot.ind with | _ f =>
    induction g using Quot.ind with | _ g =>
    induction h using Quot.ind with | _ h =>
    exact castPi X _ _ _ _ (X.tensorHom_assoc f g h)
  tensorHom_left_unit := fun f => by
    induction f using Quot.ind with | _ f =>
    exact castPi X _ _ _ _ (X.tensorHom_left_unit f)
  tensorHom_right_unit := fun f => by
    induction f using Quot.ind with | _ f =>
    exact castPi X _ _ _ _ (X.tensorHom_right_unit f)

def relTensor : RelFunctor (relCatOfSimpProd X) (relCatOfSimpMon X) where
  toFunctor :=
    { obj := fun a => (a.1, X.tensorObj a.2.1 a.2.2)
      map := fun f => (f.1, X.tensorHom f.2.1 f.2.2)
      map_id := fun a => congrArg (Prod.mk (SimplexMap.id a.1)) (X.tensor_id a.1 a.2.1 a.2.2)
      map_comp := fun g f => by
        change (SimplexMap.comp f.1 g.1,
          X.tensorHom (X.comp g.2.1 (X.reindex g.1 f.2.1))
            (X.comp g.2.2 (X.reindex g.1 f.2.2))) =
          (SimplexMap.comp f.1 g.1,
            X.comp (X.tensorHom g.2.1 g.2.2) (X.reindex g.1 (X.tensorHom f.2.1 f.2.2)))
        rw [X.tensor_comp, X.tensor_reindex] }
  map_W := fun hf => by
    cases hf with
    | cart m n x y α =>
      change RelSimpW X (a := (m, X.tensorObj x y)) (b := (n, X.tensorObj x y))
        (α, X.tensorHom (X.id n x) (X.id n y))
      rw [X.tensor_id]
      exact .cart _ _ _ _

theorem thin (M : StrictMonCat)
    (h : ∀ (x y : M.cat.Obj) (f g : M.cat.Hom x y), f = g)
    (β : ∀ x y, M.cat.Hom (M.tensorObj x y) (M.tensorObj y x)) :
    ∃ B : Braiding M, B.beta = β ∧ B.IsSymmetric :=
  ⟨{ beta := β
     betaInv := fun x y => β y x
     left_inv := fun _ _ => h _ _ _ _
     right_inv := fun _ _ => h _ _ _ _
     nat := fun _ _ => h _ _ _ _
     hex1 := fun _ _ _ => h _ _ _ _
     hex2 := fun _ _ _ => h _ _ _ _ },
   rfl, fun _ _ => h _ _ _ _⟩

abbrev W := wordInvRelMon.toRelCat

def sorted (m n : Nat) := List.replicate m false ++ List.replicate n true

theorem sorted_spec (m n : Nat) :
    countFalse (sorted m n) = m ∧ countTrue (sorted m n) = n ∧ invCount (sorted m n) = 0 := by
  induction m with
  | zero =>
    change countFalse (List.replicate n true) = 0 ∧
      countTrue (List.replicate n true) = n ∧ invCount (List.replicate n true) = 0
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      exact ⟨ih.1, congrArg Nat.succ ih.2.1, congrArg₂ Nat.add ih.1 ih.2.2⟩
  | succ m ih => exact ⟨congrArg Nat.succ ih.1, ih.2⟩

def base (u : List Bool) := sorted (countFalse u) (countTrue u)

def start (u : List Bool) : W.cat.Hom (base u) u :=
  let h := sorted_spec (countFalse u) (countTrue u)
  ⟨h.1, h.2.1, Nat.le_trans (Nat.le_of_eq h.2.2) (Nat.zero_le _)⟩

theorem reducePath {u v : W.cat.Obj} (p : ZigZag W u v)
    {w : List Bool} (hw : invCount w = 0) (f : W.cat.Hom w u) :
    ∃ g : W.cat.Hom w v, Quot.mk (HoRel W) (.fwd f p) = fw (A := W) g := by
  induction p with
  | nil => exact ⟨f, rfl⟩
  | fwd e p ih =>
    obtain ⟨g, hg⟩ := ih (W.cat.comp e f)
    exact ⟨g, (Quot.sound (HoRel.fwd_comp (R := W) f e p)).trans hg⟩
  | @bwd a b c e he p ih =>
    let k : W.cat.Hom w b :=
      ⟨f.down.1.trans e.down.1.symm, f.down.2.1.trans e.down.2.1.symm,
        Nat.le_trans (Nat.le_of_eq hw) (Nat.zero_le _)⟩
    obtain ⟨g, hg⟩ := ih k
    refine ⟨g, Eq.trans ?_ hg⟩
    exact (Quot.sound (HoRel.fwd_comp (R := W) k e (.bwd e he p))).symm.trans
      (Quot.sound (HoRel.cong_fwd (R := W) k (HoRel.bwd_fwd e he p)))

theorem wordThin (u v : List Bool) (f g : (HoCat W).Hom u v) : f = g := by
  induction f using Quot.ind with | _ p =>
  induction g using Quot.ind with | _ q =>
  have h : invCount (base u) = 0 := (sorted_spec _ _).2.2
  obtain ⟨a, ha⟩ := reducePath p h (start u)
  obtain ⟨b, hb⟩ := reducePath q h (start u)
  have he : Quot.mk (HoRel W) (.fwd (start u) p) = Quot.mk (HoRel W) (.fwd (start u) q) :=
    ha.trans ((congrArg (fw (A := W)) (show a = b by cases a; cases b; rfl)).trans hb.symm)
  exact (Quot.sound (HoRel.fwd_bwd (R := W) (start u) trivial p)).symm.trans
    ((congrArg (fun t => (HoCat W).comp t (bw (A := W) (start u) trivial)) he).trans
      (Quot.sound (HoRel.fwd_bwd (R := W) (start u) trivial q)))

theorem counts (u v : List Bool) :
    countFalse (u ++ v) = countFalse u + countFalse v ∧
    countTrue (u ++ v) = countTrue u + countTrue v := by
  induction u with
  | nil => exact ⟨(Nat.zero_add _).symm, (Nat.zero_add _).symm⟩
  | cons b u ih =>
    cases b
    · refine ⟨?_, ih.2⟩
      change countFalse (u ++ v) + 1 = countFalse u + 1 + countFalse v
      omega
    · refine ⟨ih.1, ?_⟩
      change countTrue (u ++ v) + 1 = countTrue u + 1 + countTrue v
      omega

def swapWord (u v : List Bool) : (HoCat W).Hom (u ++ v) (v ++ u) := by
  have e : base (v ++ u) = base (u ++ v) := by
    unfold base
    rw [(counts v u).1, (counts v u).2, (counts u v).1, (counts u v).2,
      Nat.add_comm (countFalse v), Nat.add_comm (countTrue v)]
  have g : W.cat.Hom (base (u ++ v)) (v ++ u) := e ▸ start (v ++ u)
  exact Quot.mk (HoRel W) (.bwd (start (u ++ v)) trivial (.fwd g (.nil _)))

theorem intExt {m n : Int} {f g : intBraidMonCat.cat.Hom m n}
    (h : f.2 = g.2) : f = g := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · exact h

theorem intCast {a b c d : Int} (e : a = b) (k : c = d)
    (f : intBraidMonCat.cat.Hom a c) :
    (homCast (C := intBraidMonCat.cat) e k f).2 = f.2 := by
  cases e
  cases k
  rfl

def intB : Braiding intBraidMonCat where
  beta := fun (m n : Int) => (⟨Int.add_comm m n⟩, m * n)
  betaInv := fun (m n : Int) => (⟨Int.add_comm n m⟩, -(m * n))
  left_inv := fun (m n : Int) => by
    apply intExt
    change -(m * n) + m * n = 0
    omega
  right_inv := fun (m n : Int) => by
    apply intExt
    change m * n + -(m * n) = 0
    omega
  nat := fun {a b c d : Int} f g => by
    apply intExt
    change b * d + (f.2 + g.2) = (g.2 + f.2) + a * c
    have e : a = b := f.1.down
    have k : c = d := g.1.down
    subst b
    subst d
    omega
  hex1 := fun (x y z : Int) => by
    apply intExt
    change (0 + x * z) + (homCast (C := intBraidMonCat.cat) _ _ _).2 =
      (homCast (C := intBraidMonCat.cat) _ _ _).2
    erw [intCast, intCast]
    change (0 + x * z) + (x * y + 0) = x * (y + z)
    rw [Int.mul_add]
    omega
  hex2 := fun (x y z : Int) => by
    apply intExt
    change (x * z + 0) + (homCast (C := intBraidMonCat.cat) _ _ _).2 =
      (homCast (C := intBraidMonCat.cat) _ _ _).2
    erw [intCast, intCast]
    change (x * z + 0) + (0 + y * z) = (x + y) * z
    rw [Int.add_mul]
    omega

theorem intNotSym : ¬ intB.IsSymmetric := by
  intro h
  have e : (2 : Int) = 0 := congrArg Prod.snd (h (1 : Int) (1 : Int))
  contradiction

theorem noConst : ¬ ∃ B : Braiding intBraidMonCat,
    B.beta = (fun m n : Int => (⟨Int.add_comm m n⟩, (1 : Int))) := by
  rintro ⟨B, h⟩
  have e := B.hex1 (0 : Int) (0 : Int) (0 : Int)
  rw [h] at e
  have k : (2 : Int) = 1 := congrArg Prod.snd e
  contradiction

def boolB : Braiding bZ2MonCat where
  beta := fun _ _ => false
  betaInv := fun _ _ => false
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  nat := fun f g => by cases f <;> cases g <;> rfl
  hex1 := fun _ _ _ => rfl
  hex2 := fun _ _ _ => rfl

theorem two : ∃ a b : (pi0Cat bZ2SimpMon).Hom () (), a ≠ b := by
  refine ⟨Quot.mk (SimpHomEdge bZ2SimpMon) false, Quot.mk (SimpHomEdge bZ2SimpMon) true, ?_⟩
  intro e
  let val : (pi0Cat bZ2SimpMon).Hom () () → Bool :=
    Quot.lift (fun b => b) (fun _ _ ⟨_, h, k⟩ => h.symm.trans k)
  exact Bool.false_ne_true (congrArg val e)

end OMA.S_mo_310175.Sol

open OMA.S_mo_310175 OMA.S_mo_310175.Sol

theorem OMA.solution : type_of% @OMA.S_mo_310175.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, two, ?_, thin⟩⟩
  · intro R
    exact ⟨localized R, rfl, HEq.rfl, HEq.rfl⟩
  · intro X
    exact ⟨⟨components X, rfl, HEq.rfl, HEq.rfl⟩, ⟨relTensor X, fun _ => rfl⟩⟩
  · obtain ⟨B, _, h⟩ := thin (localized wordInvRelMon) wordThin swapWord
    exact ⟨localized wordInvRelMon, B, rfl, HEq.rfl, HEq.rfl, h⟩
  · rintro ⟨B⟩
    exact Nat.not_succ_le_zero 0 (B.beta [true] [false]).down.2.2
  · exact ⟨intB, intNotSym⟩
  · exact ⟨boolB, fun _ _ => rfl⟩
  · exact ⟨fun m n => ⟨(⟨Int.add_comm n m⟩, -1), intExt rfl, intExt rfl⟩, noConst⟩
