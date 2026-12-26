import OMAStatements.S_mo_467866

open OMA.S_mo_467866

namespace Rectification

variable {X Y Z : ChComplex} {n : Int}

lemma az (x : X.C n) : X.add x (X.zero n) = x := by rw [X.add_comm, X.zero_add]

lemma cancel {a b c : X.C n} (h : X.add a b = X.add a c) : b = c := by
  have e := congrArg (X.add (X.neg a)) h
  rw [← X.add_assoc, ← X.add_assoc, X.add_comm (X.neg a), X.add_neg,
    X.zero_add, X.zero_add] at e
  exact e

lemma nz : X.neg (X.zero n) = X.zero n :=
  (X.zero_add _).symm.trans (X.add_neg _)

lemma dz : X.d n (X.zero n) = X.zero (n - 1) := by
  apply cancel (a := X.d n (X.zero n))
  rw [← X.d_add, X.zero_add, az]

lemma mz (f : ChMap X Y) : f.toFun n (X.zero n) = Y.zero n := by
  apply cancel (a := f.toFun n (X.zero n))
  rw [← f.map_add, X.zero_add, az]

lemma mn (f : ChMap X Y) (x : X.C n) :
    f.toFun n (X.neg x) = Y.neg (f.toFun n x) := by
  apply cancel (a := f.toFun n x)
  rw [← f.map_add, X.add_neg, mz, Y.add_neg]

lemma cz {a b : Int} (h : a = b) : castCh (X := X) h (X.zero a) = X.zero b := by
  cases h
  rfl

lemma ca {a b : Int} (h : a = b) (x y : X.C a) :
    castCh h (X.add x y) = X.add (castCh h x) (castCh h y) := by cases h; rfl

lemma cm (f : ChMap X Y) {a b : Int} (h : a = b) (x : X.C a) :
    f.toFun b (castCh h x) = castCh h (f.toFun a x) := by cases h; rfl

lemma bz : IsBoundary X n (X.zero n) := by
  refine ⟨X.zero _, ?_⟩
  change castCh (Int.add_sub_cancel n 1) (X.d _ (X.zero _)) = _
  rw [dz, cz]

lemma ba {x y : X.C n} (h : IsBoundary X n x) (k : IsBoundary X n y) :
    IsBoundary X n (X.add x y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  refine ⟨X.add a b, ?_⟩
  change castCh (Int.add_sub_cancel n 1) (X.d _ (X.add a b)) = _
  rw [X.d_add, ca]
  rfl

lemma bm (f : ChMap X Y) {x : X.C n} (h : IsBoundary X n x) :
    IsBoundary Y n (f.toFun n x) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨f.toFun _ a, ?_⟩
  change castCh (Int.add_sub_cancel n 1) (Y.d _ (f.toFun _ a)) = _
  rw [← f.map_d, ← cm]
  rfl

def mc (f : ChMap X Y) (c : Cycle X n) : Cycle Y n :=
  ⟨f.toFun n c.val, by rw [← f.map_d, c.property, mz]⟩

def diff (a b : Cycle X n) : Cycle X n :=
  ⟨X.add a.val (X.neg b.val), by
    rw [X.d_add, a.property, X.zero_add]
    have h := X.d_add b.val (X.neg b.val)
    rw [X.add_neg, dz, b.property, X.zero_add] at h
    exact h.symm⟩

lemma bt {x y z : X.C n} (h : IsBoundary X n (X.add x (X.neg y)))
    (k : IsBoundary X n (X.add y (X.neg z))) : IsBoundary X n (X.add x (X.neg z)) := by
  have e := ba h k
  rw [X.add_assoc, ← X.add_assoc (X.neg y), X.add_comm (X.neg y) y,
    X.add_neg, X.zero_add] at e
  exact e

lemma transfer {x y : X.C n} (h : IsBoundary X n (X.add x (X.neg y))) :
    IsBoundary X n x ↔ IsBoundary X n y := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := hx
    refine ⟨X.add (X.neg a) b, ?_⟩
    let D := fun u : X.C (n + 1) => castCh (Int.add_sub_cancel n 1) (X.d _ u)
    have plus (u v) : D (X.add u v) = X.add (D u) (D v) := by
      unfold D
      rw [X.d_add, ca]
    change D a = _ at ha
    change D b = _ at hb
    change D _ = _
    apply cancel (a := D a)
    rw [← plus, ← X.add_assoc, X.add_neg, X.zero_add, hb, ha,
      X.add_assoc, X.add_comm (X.neg y), X.add_neg, az]
  · intro hy
    have e := ba h hy
    rw [X.add_assoc, X.add_comm (X.neg y), X.add_neg, az] at e
    exact e

lemma qi (X : ChComplex) : IsQuasiIso (chMapId X) := by
  intro n
  refine ⟨fun _ h => h, fun c => ⟨c, ?_⟩⟩
  change IsBoundary X n (X.add c.val (X.neg c.val))
  rw [X.add_neg]
  exact bz

lemma qc (g : ChMap Y Z) (f : ChMap X Y)
    (hg : IsQuasiIso g) (hf : IsQuasiIso f) : IsQuasiIso (chMapComp g f) := by
  intro n
  refine ⟨fun c h => (hf n).1 c ((hg n).1 (mc f c) h), ?_⟩
  intro e
  obtain ⟨d, hd⟩ := (hg n).2 e
  obtain ⟨c, hc⟩ := (hf n).2 d
  have h := bm g hc
  rw [g.map_add, mn] at h
  exact ⟨c, bt h hd⟩

lemma ql (g : ChMap Y Z) (f : ChMap X Y)
    (hg : IsQuasiIso g) (h : IsQuasiIso (chMapComp g f)) : IsQuasiIso f := by
  intro n
  refine ⟨fun c hc => (h n).1 c (bm g hc), ?_⟩
  intro d
  obtain ⟨c, hc⟩ := (h n).2 (mc g d)
  refine ⟨c, (hg n).1 (diff (mc f c) d) ?_⟩
  change IsBoundary Z n (g.toFun n (Y.add _ (Y.neg _)))
  rw [g.map_add, mn]
  exact hc

lemma qr (g : ChMap Y Z) (f : ChMap X Y)
    (hf : IsQuasiIso f) (h : IsQuasiIso (chMapComp g f)) : IsQuasiIso g := by
  intro n
  constructor
  · intro d hd
    obtain ⟨c, hc⟩ := (hf n).2 d
    have e := bm g hc
    rw [g.map_add, mn] at e
    exact (transfer hc).mp (bm f ((h n).1 c ((transfer e).mpr hd)))
  · intro e
    obtain ⟨c, hc⟩ := (h n).2 e
    exact ⟨mc f c, hc⟩

lemma equalOnCycles (f g : ChMap X Y) (hg : IsQuasiIso g)
    (h : ∀ n (c : Cycle X n), IsBoundary Y n (Y.add (f.toFun n c.val)
      (Y.neg (g.toFun n c.val)))) : IsQuasiIso f := by
  intro n
  refine ⟨fun c hc => (hg n).1 c ((transfer (h n c)).mp hc), ?_⟩
  intro d
  obtain ⟨c, hc⟩ := (hg n).2 d
  exact ⟨c, bt (h n c) hc⟩

def comp {P : DgOperad} {A B D : DgPAlg P} (g : DgPAlgMor B D)
    (f : DgPAlgMor A B) : DgPAlgMor A D where
  toChMap := chMapComp g.toChMap f.toChMap
  map_act n {p} μ ds xs := by
    dsimp only [chMapComp]
    rw [f.map_act, g.map_act]

lemma span {P : DgOperad} (J : BarCobarAdjunction P) (A B : DgPAlg P)
    (f : J.CoalgMor (J.B A) (J.B B)) (hf : IsQuasiIso (J.linPart f)) :
    ∃ (R : DgPAlg P) (l : DgPAlgMor R A) (r : DgPAlgMor R B),
      IsQuasiIso l.toChMap ∧ IsQuasiIso r.toChMap ∧ StrictZigZag P A B := by
  let r := comp (J.counit B) (J.Ω_map f)
  have hl := J.counit_qiso A
  have hr : IsQuasiIso r.toChMap :=
    equalOnCycles _ _ (qc _ _ hf hl) (J.counit_nat_hom f)
  exact ⟨_, J.counit A, r, hl, hr, .bwd _ hl (.fwd r hr (.refl B))⟩

lemma zig {P : DgOperad} (J : BarCobarAdjunction P)
    (inv : ∀ (A B : DgPAlg P) (f : J.CoalgMor (J.B A) (J.B B)),
      IsQuasiIso (J.linPart f) →
      ∃ g : J.CoalgMor (J.B B) (J.B A), IsQuasiIso (J.linPart g))
    (A B : DgPAlg P) : StrictZigZag P A B ↔
      ∃ f : J.CoalgMor (J.B A) (J.B B), IsQuasiIso (J.linPart f) := by
  constructor
  · intro h
    induction h with
    | refl A =>
      refine ⟨J.coalgId _, ?_⟩
      rw [J.linPart_id]
      exact qi _
    | fwd f hf _ ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨J.coalgComp g (J.B_map f), ?_⟩
      rw [J.linPart_comp, J.linPart_B_map]
      exact qc _ _ hg hf
    | bwd f hf _ ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨i, hi⟩ := inv _ _ (J.B_map f) (by rw [J.linPart_B_map]; exact hf)
      refine ⟨J.coalgComp g i, ?_⟩
      rw [J.linPart_comp]
      exact qc _ _ hg hi
  · rintro ⟨f, hf⟩
    obtain ⟨_, _, _, _, _, h⟩ := span J A B f hf
    exact h

lemma sumZero (k : Nat) (f : Fin k → X.C n) (h : ∀ i, f i = X.zero n) :
    chFinSum k f = X.zero n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chFinSum, ih _ (fun i => h _), h, X.zero_add]

abbrev Pair := Bool × Bool

def plus (x y : Pair) : Pair := (xor x.1 y.1, xor x.2 y.2)

def prod (x y : Pair) : Pair :=
  (x.1 && y.1, xor (x.1 && y.2) (x.2 && y.1))

def delta (x : Pair) : Pair := (x.2, false)

abbrev dual : ChComplex where
  C _ := Pair
  zero _ := (false, false)
  add := plus
  neg x := x
  add_assoc x y z := by simp [plus]
  zero_add x := by simp [plus]
  add_comm x y := by simp [plus, Bool.xor_comm]
  add_neg x := by simp [plus]
  d _ := delta
  d_add _ _ := rfl
  d_sq _ := rfl

lemma cd {a b : Int} (h : a = b) (x : Pair) : castCh (X := dual) h x = x := by
  cases h
  rfl

lemma sd (a b : Int) (x : Pair) : signAct (X := dual) (n := a) b x = x := by
  unfold signAct
  split <;> rfl

lemma dist (x y z : Pair) : prod (plus x y) z = plus (prod x z) (prod y z) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

lemma comm (x y : Pair) : prod x y = prod y x := by
  simp [prod, Bool.and_comm, Bool.xor_comm]

lemma assoc (x y z : Pair) : prod (prod x y) z = prod x (prod y z) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

lemma deriv (x y : Pair) :
    delta (prod x y) = plus (prod (delta x) y) (prod x (delta y)) := by
  simp [delta, plus, prod, Bool.xor_comm]

abbrev oper : DgOperad where
  arity _ := dual
  unit := (true, false)
  d_unit := rfl
  pcomp {m n} i {p q} x y := prod x y
  pcomp_add_left {m n} i {p q} _ _ _ := dist _ _ _
  pcomp_add_right {m n} i {p q} x y z := by
    change prod x (plus y z) = plus (prod x y) (prod x z)
    rw [comm, dist, comm y, comm z]
  pcomp_leibniz {m n} i {p q} x y := by
    simp only [cd, sd]
    exact deriv x y
  pcomp_unit_left x := by
    apply heq_of_eq
    simp [prod]
  pcomp_unit_right {m} i {p} x := by
    apply heq_of_eq
    simp [prod]
  pcomp_seq_assoc {m n r} i j {p q s} x y z := heq_of_eq (assoc x y z)
  pcomp_par_assoc {m n r} i j h {p q s} x y z := by
    simp only [sd]
    apply heq_of_eq
    rw [assoc, assoc, comm y z]

abbrev moduleD : DgPAlg oper where
  ch := dual
  act n {_} μ _ xs := if n = 0 then prod μ (xs ⟨0, Nat.zero_lt_succ n⟩)
    else (false, false)
  act_add_op n {p} x y ds xs := by
    split
    · exact dist _ _ _
    · rfl
  act_unit d x := by
    apply heq_of_eq
    simp [prod]
  d_act n {p} x ds xs := by
    cases n with
    | zero =>
      simp only [chFinSum, cd, sd, ↓reduceIte, ↓reduceDIte]
      have e (u : Pair) : plus (false, false) u = u := dual.zero_add (n := 0) u
      rw [e]
      exact deriv x (xs ⟨0, by decide⟩)
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, cd, sd]
      rw [sumZero _ _ (by intro i; rfl)]
      rfl

lemma sz (k : Int) : signAct (X := X) k (X.zero n) = X.zero n := by
  unfold signAct
  split
  · rfl
  · exact nz

lemma cc {a b c : Int} (h : b = c) (k : a = b) (x : X.C a) :
    castCh h (castCh k x) = castCh (k.trans h) x := by cases h; cases k; rfl

lemma cdif {a b : Int} (h : a = b) (x : X.C a) :
    X.d b (castCh h x) = castCh (congrArg (fun t => t - 1) h) (X.d a x) := by
  cases h
  rfl

variable {A B : DgAssocAlg}

lemma leftZero {p q : Int} (x : B.ch.C q) :
    B.mul (B.ch.zero p) x = B.ch.zero _ := by
  apply cancel (a := B.mul (B.ch.zero p) x)
  rw [← B.mul_add_left, B.ch.zero_add, az]

lemma rightZero {p q : Int} (x : B.ch.C p) :
    B.mul x (B.ch.zero q) = B.ch.zero _ := by
  apply cancel (a := B.mul x (B.ch.zero q))
  rw [← B.mul_add_right, B.ch.zero_add, az]

lemma castMul {a b c d : Int} (h : a = b) (k : c = d) (x : B.ch.C a) (y : B.ch.C c) :
    B.mul (castCh h x) (castCh k y) = castCh (show a + c = b + d by rw [h,k]) (B.mul x y) := by
  cases h
  cases k
  rfl

def liftF (g : DgAssocMor A B) : ∀ (k : Nat) (ds : Fin (k+1) → Int),
    (∀ i, A.ch.C (ds i)) → B.ch.C (sumDeg ds + (k : Int))
  | 0, ds, xs => castCh (by dsimp only [sumDeg]; omega) (g.toChMap.toFun (ds ⟨0, by decide⟩) (xs ⟨0, by decide⟩))
  | _ + 1, _, _ => B.ch.zero _

set_option maxHeartbeats 1000000 in
def liftMor (g : DgAssocMor A B) : AInfMor A B where
  f := liftF g
  f_add_0 d x y := by simp only [liftF, g.toChMap.map_add, ca]
  stasheff_zero d x := by
    simp only [liftF, cdif, ← g.toChMap.map_d, cc]
  stasheff_succ n ds xs := by
    cases n with
    | zero =>
      simp only [liftF, chFinSum, sz, cz, dz, nz, B.ch.zero_add, prefixDeg,
        Nat.sub_zero, Int.sub_self, Int.zero_mul, ↓reduceDIte,
        Nat.lt_irrefl, cm, g.map_mul, castMul, cc]
      have s {i : Int} (x : B.ch.C i) : signAct 0 x = x := rfl
      rw [show (0 : Int) + ((0 : Nat) : Int) = 0 from rfl, s, s, cc, cc]
      exact (B.ch.add_neg _).symm
    | succ m =>
      simp only [liftF, sz, cz, dz]
      rw [sumZero _ _ (by intro i; rfl), sumZero _ _ (by intro i; rfl),
        sumZero _ _ (by
          rintro ⟨p,hp⟩
          cases p <;> simp only [Nat.sub_zero, leftZero, rightZero, sz, cz])]

lemma liftEq (g : DgAssocMor A B) : ainfLinPart (liftMor g) = g.toChMap := by
  have ext (u v : ChMap A.ch B.ch) (h : u.toFun = v.toFun) : u = v := by
    cases u
    cases v
    congr 1
  apply ext
  funext n x
  simp only [ainfLinPart, liftMor, liftF, cc]
  rfl

abbrev Triple := Bool × Bool × Bool

abbrev big : ChComplex where
  C _ := Triple
  zero _ := (false,false,false)
  add x y := (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)
  neg x := x
  add_assoc x y z := by simp
  zero_add x := by simp
  add_comm x y := by simp [Bool.xor_comm]
  add_neg x := by simp
  d _ x := (false,false,x.2.1)
  d_add _ _ := rfl
  d_sq _ := rfl

abbrev small : ChComplex where
  C _ := Bool
  zero _ := false
  add := xor
  neg x := x
  add_assoc := Bool.xor_assoc
  zero_add := Bool.false_xor
  add_comm := Bool.xor_comm
  add_neg := Bool.xor_self
  d _ _ := false
  d_add _ _ := rfl
  d_sq _ := rfl

lemma cb {a b : Int} (h : a = b) (x : Triple) : castCh (X := big) h x = x := by
  cases h
  rfl

lemma cs {a b : Int} (h : a = b) (x : Bool) : castCh (X := small) h x = x := by
  cases h
  rfl

lemma sb (a b : Int) (x : Triple) : signAct (X := big) (n := a) b x = x := by
  unfold signAct
  split <;> rfl

abbrev largeAlg : DgAssocAlg where
  ch := big
  mul x y := (false, false, x.1 && y.1)
  mul_add_left x y z := by
    dsimp only [big]
    cases x.1 <;> cases y.1 <;> cases z.1 <;> rfl
  mul_add_right x y z := by
    dsimp only [big]
    cases x.1 <;> cases y.1 <;> cases z.1 <;> rfl
  mul_assoc x y z := by
    apply heq_of_eq
    simp
  d_mul x y := by
    simp only [cb, sb]
    simp

abbrev smallAlg : DgAssocAlg where
  ch := small
  mul _ _ := false
  mul_add_left _ _ _ := rfl
  mul_add_right _ _ _ := rfl
  mul_assoc _ _ _ := HEq.rfl
  d_mul x y := by
    simp only [cs, signAct, small, ite_self]
    rfl

def proj : DgAssocMor largeAlg smallAlg where
  toChMap := {
    toFun := fun _ x => x.1
    map_add := fun _ _ => rfl
    map_d := fun _ => rfl
  }
  map_mul _ _ := rfl

lemma projectQI : IsQuasiIso proj.toChMap := by
  intro n
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    change castCh (X := small) (Int.add_sub_cancel n 1) false = x.1 at hy
    rw [cs] at hy
    have e : x.2.1 = false := congrArg (fun u : Triple => u.2.2) hx
    refine ⟨(false, x.2.2, false), ?_⟩
    change castCh (X := big) (Int.add_sub_cancel n 1) (false,false,x.2.2) = x
    rw [cb]
    exact Prod.ext hy (Prod.ext e.symm rfl)
  · intro d
    refine ⟨⟨(d.val,false,false), rfl⟩, ?_⟩
    change IsBoundary small n (xor d.val d.val)
    rw [Bool.xor_self]
    exact bz (X := small)

lemma impossible (g : DgAssocMor smallAlg largeAlg) : ¬ IsQuasiIso g.toChMap := by
  intro h
  let x := g.toChMap.toFun 0 true
  have e := g.map_mul (p := 0) (q := 0) true true
  have ez : (false,false,false) = (false,false,x.1 && x.1) :=
    (mz (n := 0 + 0) g.toChMap).symm.trans e
  have he : false = x.1 := by simpa using congrArg (fun u : Triple => u.2.2) ez
  have hx : x.2.1 = false :=
    congrArg (fun u : Triple => u.2.2)
      ((g.toChMap.map_d (n := 0) true).symm.trans (mz g.toChMap))
  have b : IsBoundary largeAlg.ch 0 x := by
    refine ⟨(false,x.2.2,false), ?_⟩
    change (false,false,x.2.2) = x
    exact Prod.ext he (Prod.ext hx.symm rfl)
  obtain ⟨u, hu⟩ := (h 0).1 ⟨true,rfl⟩ b
  exact Bool.false_ne_true hu

def phiF : ∀ (k : Nat), (Fin (k+1) → Bool) → Triple
  | 0, xs => (xs 0, false, false)
  | 1, xs => (false, xs 0 && xs 1, false)
  | _ + 2, _ => (false,false,false)

lemma fstPhi (k : Nat) (xs : Fin (k+2) → Bool) :
    (phiF (k+1) xs).1 = false := by cases k <;> rfl

set_option maxHeartbeats 1000000 in
def phi : AInfMor smallAlg largeAlg where
  f k _ xs := phiF k xs
  f_add_0 _ _ _ := rfl
  stasheff_zero d x := by
    simp only [cb]
    rfl
  stasheff_succ n ds xs := by
    cases n with
    | zero =>
      simp only [chFinSum, cb, sb, phiF, cs, Nat.sub_zero]
      simp
    | succ m =>
      have high (k : Nat) (u : Fin (k+3) → Bool) : phiF (k+2) u = (false,false,false) := rfl
      simp only [cb, sb, high]
      rw [sumZero _ _ (by intro i; rfl), sumZero _ _ (by
        intro j
        cases m with
        | zero =>
          obtain ⟨j,h⟩ := j
          have hj : j = 0 ∨ j = 1 := by omega
          rcases hj with rfl | rfl <;> simp [phiF, cs]
        | succ k => rfl), sumZero _ _ (by
        rintro ⟨p,h⟩
        cases p <;> simp only [Nat.sub_zero, fstPhi, Bool.false_and, Bool.and_false])]

lemma phiQI : IsQuasiIso (ainfLinPart phi) := by
  apply ql proj.toChMap _ projectQI
  apply equalOnCycles _ _ (qi smallAlg.ch)
  intro n c
  simp only [chMapComp, proj, ainfLinPart, phi, cb, phiF, chMapId]
  change IsBoundary small n (xor c.val c.val)
  rw [Bool.xor_self]
  exact bz (X := small)

end Rectification

open Rectification

theorem OMA.solution : type_of% @OMA.S_mo_467866.main := by
  refine ⟨⟨qi, @qc, @ql, @qr⟩, fun _ J => ⟨span J, zig J⟩,
    ⟨oper, moduleD, ⟨0, 0, (false,true), by decide⟩, ⟨0, (false,true), by decide⟩⟩,
    ⟨fun _ _ g => ⟨liftMor g, liftEq g⟩,
      ⟨largeAlg, smallAlg, proj, phi, projectQI, phiQI, impossible⟩⟩⟩
