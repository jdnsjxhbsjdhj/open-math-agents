import OMAStatements.S_mo_402048
import Mathlib

open OMA.S_mo_402048

namespace Cubical

variable {A : CRing} {M N P : AMod A} {X Y : Type}

lemma az (M : AMod A) (x : M.Carrier) : M.add x M.zero = x :=
  (M.add_comm _ _).trans (M.zero_add _)

lemma sz (M : AMod A) (a : A.Carrier) : M.smul a M.zero = M.zero := by
  have e := M.smul_add a M.zero M.zero
  rw [M.zero_add] at e
  have h := congrArg (M.add (M.neg (M.smul a M.zero))) e
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h
  exact h.symm

lemma fb (f : X → M.Carrier) (x : X) :
    (freeLift A f).toFun (freeBasis A x) = f x := by
  change M.add (M.smul A.one (f x)) M.zero = _
  rw [az, M.one_smul]

lemma tb (b : ABilin A M N P) (x : M.Carrier) (y : N.Carrier) :
    (tensorLift A b).toFun (pureTensor A x y) = b.toFun x y :=
  az P _

lemma fi {p : (freeMod A X).Carrier → Prop} (x : (freeMod A X).Carrier)
    (z : p (freeMod A X).zero)
    (add : ∀ u v, p u → p v → p ((freeMod A X).add u v))
    (sm : ∀ a u, p u → p ((freeMod A X).smul a u))
    (b : ∀ i, p (freeBasis A i)) : p x := by
  revert x
  refine Quot.ind fun l => ?_
  induction l with
  | nil => exact z
  | cons q l ih =>
    apply add (Quot.mk (FreeRel A X) [q]) (Quot.mk _ l) _ ih
    have e := sm q.1 _ (b q.2)
    change p (Quot.mk (FreeRel A X) [(A.mul q.1 A.one, q.2)]) at e
    rw [A.mul_comm, A.one_mul] at e
    exact e

lemma ti {p : (tensorMod A M N).Carrier → Prop} (x : (tensorMod A M N).Carrier)
    (z : p (tensorMod A M N).zero)
    (add : ∀ u v, p u → p v → p ((tensorMod A M N).add u v))
    (b : ∀ u v, p (pureTensor A u v)) : p x := by
  revert x
  refine Quot.ind fun l => ?_
  induction l with
  | nil => exact z
  | cons q l ih => exact add _ _ (b q.1 q.2) ih

variable {S T U : DgCat A} {G H : SmallCat}

abbrev Hm (T : DgCat A) (x y : T.Obj) := (T.Hom x y).deg 0
abbrev cp (T : DgCat A) {x y z : T.Obj} : ABilin A (Hm T y z) (Hm T x y) (Hm T x z) :=
  T.comp.toFun 0 0
abbrev part (F : DgFun A S T) (x y : S.Obj) : ALin A (Hm S x y) (Hm T (F.obj x) (F.obj y)) :=
  F.map.toFun 0

def Flat (S : DgCat A) := ∀ (x y : S.Obj) (n : ℕ) (u : ((S.Hom x y).deg (n+1)).Carrier),
  u = ((S.Hom x y).deg (n+1)).zero

lemma linFlat (A : CRing) (G : SmallCat) : Flat (linDgCat A G) := fun _ _ _ _ => rfl
lemma unitFlat (A : CRing) : Flat (dgUnit A) := fun _ _ _ _ => rfl
lemma tenFlat (S T : DgCat A) : Flat (dgTensorZero A S T) := fun _ _ _ _ => rfl

def zeroL (M N : AMod A) : ALin A M N :=
  ⟨fun _ => N.zero, rfl, fun _ _ => (N.zero_add _).symm, fun a _ => (sz N a).symm⟩

def extend (h : Flat S) {x y : S.Obj} {D : Ch A}
    (f : ALin A (Hm S x y) (D.deg 0)) : ChMap A (S.Hom x y) D where
  toFun
    | 0 => f
    | _+1 => zeroL _ _
  comm_d n u := by
    rw [h x y n u, ALin.map_zero, ALin.map_zero, ALin.map_zero, ALin.map_zero]

def build (h : Flat S) (o : S.Obj → T.Obj)
    (f : ∀ x y, ALin A (Hm S x y) (Hm T (o x) (o y)))
    (e : ∀ x, (f x x).toFun (S.id x) = T.id (o x))
    (c : ∀ x y z (g : (Hm S y z).Carrier) (a : (Hm S x y).Carrier),
      (f x z).toFun ((cp S).toFun g a) = (cp T).toFun ((f y z).toFun g) ((f x y).toFun a)) :
    DgFun A S T where
  obj := o
  map := extend h (f _ _)
  map_id := e
  map_comp := fun {x y z p q} g a => by
    cases p with
    | succ p => rw [h y z p g, ABilin.map_zero_left, ALin.map_zero, ALin.map_zero, ABilin.map_zero_left]
    | zero =>
      cases q with
      | zero => exact c x y z g a
      | succ q => rw [h x y q a, ABilin.map_zero_right, ALin.map_zero, ALin.map_zero, ABilin.map_zero_right]

lemma lext {f g : ALin A M N} (e : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext e

lemma dext (h : Flat S) {F K : DgFun A S T} (o : F.obj = K.obj)
    (m : HEq (part F) (part K)) : F = K := by
  cases F with
  | mk a f i c =>
    cases K with
    | mk b g j d =>
      change a = b at o
      subst b
      have e := eq_of_heq m
      have fg : @f = @g := by
        funext x y
        suffices w : (f (X := x) (Y := y)).toFun = (g (X := x) (Y := y)).toFun by
          generalize @f x y = u, @g x y = v at w ⊢
          cases u; cases v; congr
        funext n
        cases n with
        | zero => exact congrFun (congrFun e x) y
        | succ n =>
          apply lext
          intro u
          rw [h x y n u, ALin.map_zero, ALin.map_zero]
      subst g
      rfl

lemma lc {x y z : G.Obj} (g : G.Hom y z) (a : G.Hom x y) :
    (cp (linDgCat A G)).toFun (freeBasis A g) (freeBasis A a) = freeBasis A (G.comp g a) := by
  change (freeLift A (fun k => (freeLift A (fun l => freeBasis A (G.comp k l))).toFun
    (freeBasis A a))).toFun (freeBasis A g) = _
  rw [fb, fb]

def restrict (F : DgFun A (linDgCat A G) T) : CatFun G (dgZeroCat A T) where
  obj := F.obj
  map g := (part F _ _).toFun (freeBasis A g)
  map_id x := F.map_id x
  map_comp g a := by
    erw [← lc (A := A) g a]
    exact F.map_comp (p := 0) (q := 0) _ _

def lift (F : CatFun G (dgZeroCat A T)) : DgFun A (linDgCat A G) T :=
  build (linFlat A G) F.obj (fun x y => freeLift A (@F.map x y))
    (fun x => (fb (@F.map x x) (G.id x)).trans (F.map_id x)) (by
      intro x y z g a
      induction g using fi with
      | z => erw [ABilin.map_zero_left, ALin.map_zero, ALin.map_zero, ABilin.map_zero_left]
      | add u v hu hv => erw [ABilin.map_add_left, ALin.map_add, ALin.map_add, ABilin.map_add_left, hu, hv]
      | sm r u hu => erw [ABilin.map_smul_left, ALin.map_smul, ALin.map_smul, ABilin.map_smul_left, hu]
      | b g =>
        induction a using fi with
        | z => erw [ABilin.map_zero_right, ALin.map_zero, ALin.map_zero, ABilin.map_zero_right]
        | add u v hu hv => erw [ABilin.map_add_right, ALin.map_add, hu, hv, ALin.map_add _ u v, ABilin.map_add_right]
        | sm r u hu => erw [ABilin.map_smul_right, ALin.map_smul, ALin.map_smul, ABilin.map_smul_right, hu]
        | b a => erw [lc, fb, fb, fb]; exact F.map_comp g a)

lemma lift_restrict (F : DgFun A (linDgCat A G) T) : lift (restrict F) = F := by
  refine dext (linFlat A G) rfl ?_
  apply heq_of_eq
  funext x y
  apply lext
  intro u
  induction u using fi with
  | z => erw [ALin.map_zero, ALin.map_zero]
  | add v w hv hw => erw [ALin.map_add, ALin.map_add, hv, hw]
  | sm a v hv => erw [ALin.map_smul, ALin.map_smul, hv]
  | b i => exact fb (@(restrict F).map x y) i

lemma restrict_lift (F : CatFun G (dgZeroCat A T)) : restrict (lift F) = F := by
  cases F with
  | mk o f e c =>
    suffices h : (fun {x y} (i : G.Hom x y) => (freeLift A (@f x y)).toFun (freeBasis A i)) = @f by
      unfold restrict
      congr
    funext x y i
    exact fb (@f x y) i

def forwardUnit (A : CRing) : DgFun A (linDgCat A catUnit) (dgUnit A) :=
  lift ⟨fun _ => (), fun _ => A.one, fun _ => rfl, fun _ _ => (A.one_mul _).symm⟩

def backUnit (A : CRing) : DgFun A (dgUnit A) (linDgCat A catUnit) :=
  let M := freeMod A Unit
  let v := freeBasis A ()
  build (unitFlat A) (fun _ => ())
    (fun _ _ => ⟨fun a => M.smul a v, by
      change Quot.mk (FreeRel A Unit) [(A.mul A.zero A.one, ())] = M.zero
      erw [A.mul_comm, A.one_mul]
      exact Quot.sound (.zero_coeff () []),
      fun a b => M.add_smul a b v, fun a b => M.mul_smul a b v⟩)
    (fun _ => M.one_smul v) (by
      intro x y z g a
      change M.smul (A.mul g a) v =
        (cp (linDgCat A catUnit) (x := ()) (y := ()) (z := ())).toFun (M.smul g v) (M.smul a v)
      erw [ABilin.map_smul_left, ABilin.map_smul_right, M.mul_smul]
      exact congrArg (M.smul g) (congrArg (M.smul a) ((linDgCat A catUnit).comp_id (p := 0) v).symm))

lemma isoUnit (A : CRing) : DgIso A (linDgCat A catUnit) (dgUnit A) := by
  refine ⟨forwardUnit A, backUnit A, ?_, ?_⟩
  · refine dext (linFlat A catUnit) rfl ?_
    apply heq_of_eq
    funext x y
    apply lext
    intro u
    induction u using fi with
    | z => erw [ALin.map_zero, ALin.map_zero]
    | add v w hv hw => erw [ALin.map_add, ALin.map_add, hv, hw]
    | sm a v hv => erw [ALin.map_smul, ALin.map_smul, hv]
    | b i => exact (dgFunComp A (backUnit A) (forwardUnit A)).map_id ()
  · refine dext (unitFlat A) rfl ?_
    apply heq_of_eq
    funext x y
    apply lext
    intro a
    change (freeLift A (M := selfMod A) (fun _ : Unit => A.one)).toFun
      ((freeMod A Unit).smul a (freeBasis A ())) = a
    erw [ALin.map_smul, fb]
    exact (A.mul_comm a A.one).trans (A.one_mul a)

def pairB (A : CRing) (X Y : Type) :
    ABilin A (freeMod A X) (freeMod A Y) (freeMod A (X × Y)) :=
  let f (x : X) := freeLift A (fun y : Y => freeBasis A (x,y))
  let g (v : (freeMod A Y).Carrier) := freeLift A (fun x => (f x).toFun v)
  let R := freeMod A (X × Y)
  { toFun := fun u v => (g v).toFun u
    map_zero_left := fun v => (g v).map_zero
    map_add_left := fun u w v => (g v).map_add u w
    map_smul_left := fun r u v => (g v).map_smul r u
    map_zero_right := by
      intro u
      induction u using fi with
      | z => exact ALin.map_zero _
      | add u w hu hw => rw [ALin.map_add, hu, hw, R.zero_add]
      | sm r u hu => rw [ALin.map_smul, hu, sz]
      | b x => unfold g; rw [fb, ALin.map_zero]
    map_add_right := by
      intro u v w
      induction u using fi with
      | z => rw [ALin.map_zero, ALin.map_zero, ALin.map_zero, R.zero_add]
      | add u t hu ht =>
        rw [ALin.map_add, ALin.map_add, ALin.map_add, hu, ht]
        rw [R.add_assoc, R.add_assoc, ← R.add_assoc _ _ ((g w).toFun t),
          R.add_comm ((g w).toFun u) ((g v).toFun t), R.add_assoc]
      | sm r u hu => rw [ALin.map_smul, ALin.map_smul, ALin.map_smul, hu, R.smul_add]
      | b x => unfold g; rw [fb, fb, fb, ALin.map_add]
    map_smul_right := by
      intro a u v
      induction u using fi with
      | z => rw [ALin.map_zero, ALin.map_zero, sz]
      | add u t hu ht => rw [ALin.map_add, ALin.map_add, hu, ht, R.smul_add]
      | sm r u hu => rw [ALin.map_smul, ALin.map_smul, hu, ← R.mul_smul, A.mul_comm, R.mul_smul]
      | b x => unfold g; rw [fb, fb, ALin.map_smul] }

def pureB (M N : AMod A) : ABilin A M N (tensorMod A M N) where
  toFun := pureTensor A
  map_zero_left _ := Quot.sound (.zero_left _ [])
  map_zero_right _ := Quot.sound (.zero_right _ [])
  map_add_left _ _ _ := Quot.sound (.add_left _ _ _ [])
  map_add_right _ _ _ := Quot.sound (.add_right _ _ _ [])
  map_smul_left _ _ _ := rfl
  map_smul_right a _ _ := (Quot.sound (TensorRel.smul_mid a _ _ [])).symm

def outL (A : CRing) (X Y : Type) :=
  freeLift A (fun i : X × Y => pureTensor A (freeBasis A i.1) (freeBasis A i.2))

def inL (A : CRing) (X Y : Type) := tensorLift A (pairB A X Y)

lemma pair_basis (x : X) (y : Y) :
    (pairB A X Y).toFun (freeBasis A x) (freeBasis A y) = freeBasis A (x,y) := by
  dsimp only [pairB]
  rw [fb, fb]

lemma in_out (u : (freeMod A (X × Y)).Carrier) :
    (inL A X Y).toFun ((outL A X Y).toFun u) = u := by
  induction u using fi with
  | z => rw [ALin.map_zero, ALin.map_zero]
  | add v w hv hw => rw [ALin.map_add, ALin.map_add, hv, hw]
  | sm a v hv => rw [ALin.map_smul, ALin.map_smul, hv]
  | b i => unfold outL inL; rw [fb, tb, pair_basis]

lemma out_in (u : (tensorMod A (freeMod A X) (freeMod A Y)).Carrier) :
    (outL A X Y).toFun ((inL A X Y).toFun u) = u := by
  induction u using ti with
  | z => rw [ALin.map_zero, ALin.map_zero]
  | add v w hv hw => rw [ALin.map_add, ALin.map_add, hv, hw]
  | b v w =>
    unfold inL
    rw [tb]
    change _ = (pureB (freeMod A X) (freeMod A Y)).toFun v w
    induction v using fi with
    | z => rw [ABilin.map_zero_left, ALin.map_zero, ABilin.map_zero_left]
    | add a b ha hb => rw [ABilin.map_add_left, ALin.map_add, ha, hb, ABilin.map_add_left]
    | sm r a ha => rw [ABilin.map_smul_left, ALin.map_smul, ha, ABilin.map_smul_left]
    | b x =>
      induction w using fi with
      | z => rw [ABilin.map_zero_right, ALin.map_zero, ABilin.map_zero_right]
      | add a b ha hb => rw [ABilin.map_add_right, ALin.map_add, ha, hb, ABilin.map_add_right]
      | sm r a ha => rw [ABilin.map_smul_right, ALin.map_smul, ha, ABilin.map_smul_right]
      | b y => rw [pair_basis]; unfold outL; rw [fb]; rfl

lemma tc {x y z : S.Obj} {a b c : T.Obj} (g : (Hm S y z).Carrier)
    (h : (Hm T b c).Carrier) (u : (Hm S x y).Carrier) (v : (Hm T a b).Carrier) :
    (dgTensorZeroBilin A S T).toFun (pureTensor A g h) (pureTensor A u v) =
      pureTensor A ((cp S).toFun g u) ((cp T).toFun h v) := rfl

abbrev LT (A : CRing) (G H : SmallCat) := dgTensorZero A (linDgCat A G) (linDgCat A H)

def prodF (A : CRing) (G H : SmallCat) :
    DgFun A (linDgCat A (catProd G H)) (LT A G H) :=
  lift (G := catProd G H) (T := LT A G H)
    { obj := fun x => x
      map := fun f => pureTensor A (freeBasis A f.1) (freeBasis A f.2)
      map_id := fun _ => rfl
      map_comp := by
        intro x y z g f
        exact ((tc (S := linDgCat A G) (T := linDgCat A H)
          (x := x.1) (y := y.1) (z := z.1) (a := x.2) (b := y.2) (c := z.2)
          (freeBasis A g.1) (freeBasis A g.2) (freeBasis A f.1) (freeBasis A f.2)).trans
            (congrArg₂ (pureTensor A) (lc g.1 f.1) (lc g.2 f.2))).symm }

def prodG (A : CRing) (G H : SmallCat) :
    DgFun A (LT A G H) (linDgCat A (catProd G H)) :=
  build (tenFlat _ _) (fun x => x)
    (fun x y => inL A (G.Hom x.1 y.1) (H.Hom x.2 y.2))
    (fun x => (tb (pairB A _ _) (freeBasis A (G.id x.1)) (freeBasis A (H.id x.2))).trans
      (pair_basis _ _)) (by
      intro x y z g f
      have inj := Function.LeftInverse.injective
        (show Function.LeftInverse (inL A (G.Hom x.1 z.1) (H.Hom x.2 z.2)).toFun
          (outL A _ _).toFun from in_out)
      apply inj
      let F := prodF A G H
      let u := (inL A (G.Hom y.1 z.1) (H.Hom y.2 z.2)).toFun g
      let v := (inL A (G.Hom x.1 y.1) (H.Hom x.2 y.2)).toFun f
      refine (out_in (X := G.Hom x.1 z.1) (Y := H.Hom x.2 z.2) _).trans ?_
      refine Eq.trans ?_ (F.map_comp (X := x) (Y := y) (Z := z) (p := 0) (q := 0) u v).symm
      exact congrArg₂ (cp (LT A G H) (x := x) (y := y) (z := z)).toFun
        (out_in (X := G.Hom y.1 z.1) (Y := H.Hom y.2 z.2) g).symm
        (out_in (X := G.Hom x.1 y.1) (Y := H.Hom x.2 y.2) f).symm)

lemma prodIso (A : CRing) (G H : SmallCat) :
    DgIso A (linDgCat A (catProd G H)) (LT A G H) := by
  refine ⟨prodF A G H, prodG A G H, ?_, ?_⟩
  · refine dext (linFlat A _) rfl ?_
    apply heq_of_eq
    funext x y
    exact lext (in_out (X := G.Hom x.1 y.1) (Y := H.Hom x.2 y.2))
  · refine dext (tenFlat _ _) rfl ?_
    apply heq_of_eq
    funext x y
    exact lext (out_in (X := G.Hom x.1 y.1) (Y := H.Hom x.2 y.2))

def linMap (A : CRing) (F : CatFun G H) : DgFun A (linDgCat A G) (linDgCat A H) :=
  lift (G := G) (T := linDgCat A H)
    { obj := F.obj
      map := fun f => freeBasis A (F.map f)
      map_id := fun x => congrArg (freeBasis A) (F.map_id x)
      map_comp := fun g f => (congrArg (freeBasis A) (F.map_comp g f)).trans
        (lc (F.map g) (F.map f)).symm }

def oper (A : CRing) (O : CatOperad) : DgOperad A where
  arity k := linDgCat A (O.arity k)
  unit := O.unit
  act σ := linMap A (O.act σ)
  act_id x := O.act_id x
  comp_i i := dgFunComp A (linMap A (O.comp_i i)) (prodG A _ _)

def aug (A : CRing) (G : SmallCat) : DgFun A (linDgCat A G) (dgUnit A) :=
  lift (G := G) (T := dgUnit A)
    ⟨fun _ => (), fun _ => A.one, fun _ => rfl, fun _ _ => (A.one_mul _).symm⟩

def mulB (f : ALin A M (selfMod A)) (g : ALin A N (selfMod A)) : ABilin A M N (selfMod A) :=
  let b := cp (dgUnit A) (x := ()) (y := ()) (z := ())
  { toFun := fun u v => b.toFun (f.toFun u) (g.toFun v)
    map_zero_left := fun _ => by rw [f.map_zero]; exact b.map_zero_left _
    map_zero_right := fun _ => by rw [g.map_zero]; exact b.map_zero_right _
    map_add_left := fun _ _ _ => by rw [f.map_add]; exact b.map_add_left _ _ _
    map_add_right := fun _ _ _ => by rw [g.map_add]; exact b.map_add_right _ _ _
    map_smul_left := fun _ _ _ => by rw [f.map_smul]; exact b.map_smul_left _ _ _
    map_smul_right := fun _ _ _ => by rw [g.map_smul]; exact b.map_smul_right _ _ _ }

lemma mult4 (a b c d : A.Carrier) :
    A.mul (A.mul a b) (A.mul c d) = A.mul (A.mul a c) (A.mul b d) := by
  rw [A.mul_assoc, ← A.mul_assoc b, A.mul_comm b c, A.mul_assoc c, A.mul_assoc]

def augT (F : DgFun A S (dgUnit A)) (K : DgFun A T (dgUnit A)) :
    DgFun A (dgTensorZero A S T) (dgUnit A) :=
  build (tenFlat S T) (fun _ => ())
    (fun x y => tensorLift A (mulB (part F x.1 y.1) (part K x.2 y.2)))
    (fun x => (tb (mulB (part F x.1 x.1) (part K x.2 x.2)) (S.id x.1) (T.id x.2)).trans
      ((congrArg₂ A.mul (F.map_id x.1) (K.map_id x.2)).trans (A.one_mul _))) (by
      intro x y z u v
      change (tensorLift A _).toFun ((dgTensorZeroBilin A S T).toFun u v) =
        (cp (dgUnit A) (x := ()) (y := ()) (z := ())).toFun _ _
      induction u using ti with
      | z => erw [ABilin.map_zero_left]; repeat first | erw [ALin.map_zero] | erw [ABilin.map_zero_left]
      | add a b ha hb =>
        erw [ABilin.map_add_left, ALin.map_add, ha, hb, ALin.map_add _ a b]
        exact (ABilin.map_add_left _ _ _ _).symm
      | b a b =>
        induction v using ti with
        | z => erw [ABilin.map_zero_right]; repeat first | erw [ALin.map_zero] | erw [ABilin.map_zero_right]
        | add i j hi hj =>
          erw [ABilin.map_add_right, ALin.map_add, hi, hj, ALin.map_add _ i j]
          exact (ABilin.map_add_right _ _ _ _).symm
        | b i j =>
          erw [tc, tb, tb, tb]
          exact (congrArg₂ A.mul (F.map_comp (p := 0) (q := 0) a i)
            (K.map_comp (p := 0) (q := 0) b j)).trans (mult4 _ _ _ _))

def augPow (A : CRing) : ∀ k, DgFun A (dgPow A (dgUnit A) k) (dgUnit A)
  | 0 => dgFunId A _
  | k+1 => augT (augPow A k) (dgFunId A _)

def algebra (A : CRing) (O : CatOperad) : DgOperadAlg A (oper A O) (dgUnit A) where
  act k := augT (aug A (O.arity k)) (augPow A k)
  unit_obj _ := rfl

variable {n k m : ℕ}

lemma flipD {B C : Box n} (h : DisjointBox n B C) : DisjointBox n C B := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,h.symm⟩

lemma subD {B C : Box n} (h : DisjointBox n B C) (D : Box n) :
    DisjointBox n B (rescaleBox C D) := by
  obtain ⟨d,h⟩ := h
  have p := sub_nonneg.mpr (C.lo_lt_hi d).le
  refine ⟨d, ?_⟩
  rcases h with h | h
  · exact Or.inl (h.trans (le_add_of_nonneg_right (mul_nonneg p (D.lo_nonneg d))))
  · right
    change C.lo d + (C.hi d - C.lo d) * D.hi d ≤ _
    have e := mul_le_mul_of_nonneg_left (D.hi_le_one d) p
    rw [mul_one] at e
    exact (add_le_add_right e (C.lo d) |>.trans_eq (by ring : _ = C.hi d)).trans h

lemma scaleD (B : Box n) {C D : Box n} (h : DisjointBox n C D) :
    DisjointBox n (rescaleBox B C) (rescaleBox B D) := by
  obtain ⟨d,h⟩ := h
  have p := sub_nonneg.mpr (B.lo_lt_hi d).le
  refine ⟨d, ?_⟩
  exact h.imp (fun e => add_le_add le_rfl (mul_le_mul_of_nonneg_left e p))
    (fun e => add_le_add le_rfl (mul_le_mul_of_nonneg_left e p))

abbrev Slot (i : Fin k) (m : ℕ) := Sum {j : Fin k // j ≠ i} (Fin m)

def slot (i : Fin k) (m : ℕ) (x : Fin (k+m-1)) : Slot i m :=
  if h : x.val < i.val then .inl ⟨⟨x.val, by omega⟩, by intro e; have := congrArg Fin.val e; dsimp at this; omega⟩
  else if h' : x.val < i.val + m then .inr ⟨x.val-i.val, by omega⟩
  else .inl ⟨⟨x.val+1-m, by omega⟩, by intro e; have := congrArg Fin.val e; dsimp at this; omega⟩

lemma slot_inj (i : Fin k) (m : ℕ) : Function.Injective (slot i m) := by
  let val : Slot i m → ℕ
    | .inl j => if j.val.val < i.val then j.val.val else j.val.val + m - 1
    | .inr j => i.val + j.val
  have e (x : Fin (k+m-1)) : val (slot i m x) = x.val := by
    unfold slot
    split_ifs <;> simp only [val] <;> (try split_ifs) <;> omega
  intro x y h
  exact Fin.ext ((e x).symm.trans ((congrArg val h).trans (e y)))

def insertBox (i : Fin k) (c : LittleCubes n k) (d : LittleCubes n m) : Slot i m → Box n
  | .inl j => c.boxes j.val
  | .inr j => rescaleBox (c.boxes i) (d.boxes j)

lemma insertD (i : Fin k) (c : LittleCubes n k) (d : LittleCubes n m)
    (x y : Slot i m) (h : x ≠ y) : DisjointBox n (insertBox i c d x) (insertBox i c d y) := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact c.pairwise_disjoint _ _ (fun e => h (congrArg Sum.inl (Subtype.ext e)))
    | inr b => exact subD (c.pairwise_disjoint _ _ a.property) _
  | inr a =>
    cases y with
    | inl b => exact flipD (subD (c.pairwise_disjoint _ _ b.property) _)
    | inr b => exact scaleD _ (d.pairwise_disjoint _ _ (fun e => h (congrArg Sum.inr e)))

lemma insertC (n k m : ℕ) (i : Fin k) (c : LittleCubes n k) (d : LittleCubes n m) :
    ∃ r : LittleCubes n (k+m-1),
      (∀ j : Fin m, r.boxes ⟨i.val+j.val, by omega⟩ = rescaleBox (c.boxes i) (d.boxes j)) ∧
      (∀ (j : Fin k) (h : j.val < i.val), r.boxes ⟨j.val, by omega⟩ = c.boxes j) := by
  refine ⟨⟨fun x => insertBox i c d (slot i m x),
    fun x y h => insertD i c d _ _ (fun e => h (slot_inj i m e))⟩, ?_, ?_⟩
  · intro j
    have e : slot i m ⟨i.val+j.val, by omega⟩ = Sum.inr j := by
      unfold slot
      rw [dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
    exact congrArg (insertBox i c d) e
  · intro j h
    have e : slot i m ⟨j.val, by omega⟩ = Sum.inl ⟨j, by omega⟩ := by
      unfold slot
      rw [dif_pos h]
    exact congrArg (insertBox i c d) e

lemma boxUnit (n : ℕ) (c : LittleCubes n 1) :
    rescaleBox ((cubesUnit n).boxes 0) (c.boxes 0) = c.boxes 0 := by
  generalize c.boxes 0 = b
  cases b
  simp [cubesUnit, rescaleBox]

def Ordered (σ : Perm k) (B : Fin k → Box 1) :=
  ∀ i j : Fin k, i.val < j.val → (B (σ.toFun i)).hi 0 ≤ (B (σ.toFun j)).lo 0

lemma orderedC (σ : Perm k) (B : Fin k → Box 1) (h : Ordered σ B) :
    ∃ c : LittleCubes 1 k, RealizesOrder c σ ∧ c.boxes = B := by
  refine ⟨⟨B, ?_⟩, h, rfl⟩
  intro i j e
  have ne : σ.invFun i ≠ σ.invFun j := fun eq =>
    e ((σ.right_inv i).symm.trans ((congrArg σ.toFun eq).trans (σ.right_inv j)))
  refine ⟨0, ?_⟩
  rcases lt_or_gt_of_ne ne with l | l
  · left
    simpa only [σ.right_inv] using h _ _ l
  · right
    simpa only [σ.right_inv] using h _ _ l

def interval (j : Fin k) : Box 1 where
  lo _ := (j.val : ℚ) / k
  hi _ := ((j.val : ℚ) + 1) / k
  lo_nonneg _ := by positivity
  lo_lt_hi _ := by
    have p : 0 < k := Nat.zero_lt_of_lt j.isLt
    exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)
  hi_le_one _ := by
    have p : 0 < k := Nat.zero_lt_of_lt j.isLt
    apply (div_le_one (by positivity : (0 : ℚ) < k)).mpr
    exact_mod_cast (show j.val + 1 ≤ k from j.isLt)

lemma realize (k : ℕ) (σ : Perm k) : ∃ c : LittleCubes 1 k, RealizesOrder c σ := by
  have e : Ordered σ (fun j => interval (σ.invFun j)) := by
    intro i j h
    simp only [σ.left_inv, interval]
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℚ) ≤ k)
    exact_mod_cast (show i.val + 1 ≤ j.val from h)
  obtain ⟨c,hc,_⟩ := orderedC _ _ e
  exact ⟨c,hc⟩

def mix (t : ℚ) (a b : ℚ) := (1-t)*a + t*b

lemma monoMix {t a b c d : ℚ} (p : 0 ≤ t) (q : t ≤ 1) (h : a ≤ c) (e : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr q)) (mul_le_mul_of_nonneg_left e p)

def mixBox (t : ℚ) (p : 0 ≤ t) (q : t ≤ 1) (B C : Box 1) : Box 1 where
  lo d := mix t (B.lo d) (C.lo d)
  hi d := mix t (B.hi d) (C.hi d)
  lo_nonneg d := by
    simpa [mix] using monoMix p q (B.lo_nonneg d) (C.lo_nonneg d)
  hi_le_one d := by
    simpa [mix] using monoMix p q (B.hi_le_one d) (C.hi_le_one d)
  lo_lt_hi d := by
    rcases p.eq_or_lt with rfl | l
    · simpa [mix] using B.lo_lt_hi d
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (B.lo_lt_hi d).le (sub_nonneg.mpr q))
        (mul_lt_mul_of_pos_left (C.lo_lt_hi d) l)

lemma interpolate (σ : Perm k) (c d : LittleCubes 1 k)
    (h : RealizesOrder c σ) (e : RealizesOrder d σ) (t : ℚ) (p : 0 ≤ t) (q : t ≤ 1) :
    ∃ r : LittleCubes 1 k, RealizesOrder r σ ∧ ∀ j,
      (r.boxes j).lo 0 = mix t ((c.boxes j).lo 0) ((d.boxes j).lo 0) ∧
      (r.boxes j).hi 0 = mix t ((c.boxes j).hi 0) ((d.boxes j).hi 0) := by
  obtain ⟨r, hr, w⟩ := orderedC σ (fun j => mixBox t p q (c.boxes j) (d.boxes j))
    (fun i j l => monoMix p q (h i j l) (e i j l))
  exact ⟨r, hr, fun j => by rw [w]; exact ⟨rfl,rfl⟩⟩

def swapTwo : Perm 2 where
  toFun i := ⟨1-i.val, by omega⟩
  invFun i := ⟨1-i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

lemma discrete (A : CRing) :
    ∃ x y : (linDgCat A (discCat (Perm 2))).Obj, x ≠ y ∧
      ∀ f : (Hm (linDgCat A (discCat (Perm 2))) x y).Carrier,
        f = (Hm (linDgCat A (discCat (Perm 2))) x y).zero := by
  have ne : permId 2 ≠ swapTwo := by
    intro e
    have h := congrArg (fun s : Perm 2 => s.toFun 0) e
    exact (by decide : (0 : Fin 2) ≠ 1) h
  refine ⟨permId 2, swapTwo, ne, ?_⟩
  refine Quot.ind fun l => ?_
  cases l with
  | nil => rfl
  | cons a _ => exact (ne a.2.down).elim

lemma faithful (F : DgFun A S T) (K : DgFun A T S) (e : dgFunComp A K F = dgFunId A S)
    (x : S.Obj) (n : ℕ) :
    Function.Injective (F.map (X := x) (Y := x) |>.toFun n).toFun := by
  intro u v h
  have w : ((dgFunComp A K F).map (X := x) (Y := x) |>.toFun n).toFun u =
      ((dgFunComp A K F).map (X := x) (Y := x) |>.toFun n).toFun v :=
    congrArg (K.map (X := F.obj x) (Y := F.obj x) |>.toFun n).toFun h
  rw [e] at w
  exact w

lemma scalar (A : CRing) (ne : A.one ≠ A.zero) (a : A.Carrier) :
    freeBasis A (1 : ℤ) ≠ (freeMod A ℤ).smul a (freeBasis A (0 : ℤ)) := by
  let f : ℤ → (selfMod A).Carrier := fun n => if n = 1 then A.one else A.zero
  intro h
  have e := congrArg (freeLift A f).toFun h
  rw [ALin.map_smul, fb, fb] at e
  change A.one = (selfMod A).smul a (selfMod A).zero at e
  rw [sz] at e
  exact ne e

lemma braid (A : CRing) (ne : A.one ≠ A.zero) :
    ∃ t s : (Hm (linDgCat A BZCat) () ()).Carrier,
      (cp (linDgCat A BZCat) (x := ()) (y := ()) (z := ())).toFun t s = (linDgCat A BZCat).id () ∧
      (cp (linDgCat A BZCat) (x := ()) (y := ()) (z := ())).toFun s t = (linDgCat A BZCat).id () ∧
      (∀ a, t ≠ (Hm (linDgCat A BZCat) () ()).smul a ((linDgCat A BZCat).id ())) ∧
      ¬ DgIso A (linDgCat A BZCat) (dgUnit A) := by
  refine ⟨freeBasis A (1 : ℤ), freeBasis A (-1 : ℤ), ?_, ?_, scalar A ne, ?_⟩
  · exact lc (G := BZCat) (x := ()) (y := ()) (z := ()) (1 : ℤ) (-1 : ℤ)
  · exact lc (G := BZCat) (x := ()) (y := ()) (z := ()) (-1 : ℤ) (1 : ℤ)
  · rintro ⟨F,K,e,_⟩
    let a := (part F () ()).toFun (freeBasis A (1 : ℤ))
    apply scalar A ne a
    apply faithful F K e () 0
    change a = (part F () ()).toFun
      ((Hm (linDgCat A BZCat) () ()).smul a ((linDgCat A BZCat).id ()))
    erw [ALin.map_smul]
    unfold part
    erw [F.map_id]
    exact ((A.mul_comm a A.one).trans (A.one_mul a)).symm

lemma noFlat (h : Flat T) (x : S.Obj) (n : ℕ) (p : 0 < n)
    (u : ((S.Hom x x).deg n).Carrier) (e : u ≠ ((S.Hom x x).deg n).zero) : ¬ DgIso A S T := by
  rintro ⟨F,K,l,_⟩
  apply e
  apply faithful F K l x n
  rw [ALin.map_zero]
  cases n with
  | zero => omega
  | succ n => exact h _ _ n _

lemma higher (A : CRing) (ne : A.one ≠ A.zero) (d : ℕ) (p : 1 ≤ d) :
    (∃ u : (((loopSphereDgCat A d p).Hom () ()).deg d).Carrier,
      u ≠ (((loopSphereDgCat A d p).Hom () ()).deg d).zero) ∧
    ¬ DgIso A (loopSphereDgCat A d p) (linDgCat A BZCat) ∧
    ¬ DgIso A (loopSphereDgCat A d p) (dgUnit A) := by
  let u : (((loopSphereDgCat A d p).Hom () ()).deg d).Carrier := ⟨A.one, Or.inl (Nat.mod_self d)⟩
  have e : u ≠ (((loopSphereDgCat A d p).Hom () ()).deg d).zero :=
    fun h => ne (congrArg Subtype.val h)
  exact ⟨⟨u,e⟩, noFlat (S := loopSphereDgCat A d p) (linFlat A BZCat) () d p u e, noFlat (S := loopSphereDgCat A d p) (unitFlat A) () d p u e⟩

end Cubical

open Cubical

theorem OMA.solution : type_of% @OMA.S_mo_402048.main := by
  refine ⟨fun A => ⟨?_, isoUnit A, prodIso A⟩, ?_, ?_, ?_⟩
  · intro G D
    exact ⟨restrict, lift, lift_restrict, restrict_lift⟩
  · intro A O
    exact ⟨oper A O, fun _ => rfl, ⟨algebra A O⟩⟩
  · exact ⟨insertC, boxUnit, fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩,
      fun k σ => ⟨realize k σ, interpolate σ⟩⟩
  · intro A ne
    exact ⟨discrete A, braid A ne, fun n hn => higher A ne (n-2) (by omega)⟩
