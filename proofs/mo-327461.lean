import OMAStatements.S_mo_327461

-- Problem: Direct comparison zig-zag between cochain theories
-- Upstream: formal-conjectures statements/mo-327461.lean:0 (declaration OMA.S_mo_327461.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/327461 (David Roberts)
-- The single-theory criterion and cobar indexing are from Mandell,
-- Cochain Multiplications, §2, as specified in the statement.
-- Crux: on the simplex values pair the two good truncations over the
-- common H^0. In the two cones lift a column at a time. Each output
-- coordinate stabilizes after finitely many lifts, even in negative degrees.

open CategoryTheory OMA.S_mo_327461
noncomputable section
namespace PairedEnds

universe u v
variable {k : Type v} [CommRing k] {T U : System.{u,v} k} {t : Gen T} {u : Gen U}
variable {X Y : TopCat.{u}} {p : ℕ} {n q : ℤ} {c : Δ}

section Local
variable {a a' : T.V (sp c)} {b b' : U.V (sp c)} {r s : k}

lemma reprZero (t : Gen T) (c : Δ) : Represents T t c 0 0 :=
  ⟨0, Submodule.zero_mem _, by simp⟩

lemma reprAdd (ha : Represents T t c a r) (ha' : Represents T t c a' s) :
    Represents T t c (a+a') (r+s) := by
  obtain ⟨w, hw, rfl⟩ := ha
  obtain ⟨z, hz, rfl⟩ := ha'
  exact ⟨w+z, Submodule.add_mem _ hw hz, by rw [map_add, add_smul, add_add_add_comm]⟩

lemma reprSmul (s : k) (h : Represents T t c a r) :
    Represents T t c (s • a) (s*r) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨s • w, Submodule.smul_mem _ _ hw, by rw [map_smul, smul_add, mul_smul]⟩

lemma reprClosed (hT : Dimension T t) (h : Represents T t c a r) : T.d (sp c) a = 0 := by
  obtain ⟨w, _, rfl⟩ := h
  simp only [map_add, map_smul, hT.closed, T.sq, smul_zero, add_zero]

lemma reprPull (hT : Dimension T t) {e : Δ} (f : e ⟶ c)
    (h : Represents T t c a r) :
    Represents T t e (T.pull (SimplexCategory.toTop.map f) a) r := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, T.deg (SimplexCategory.toTop.map f) _ w hw,
    by rw [map_add, map_smul, hT.constant, T.chain]⟩

lemma mZero : Match T U t u q c 0 0 :=
  ⟨fun _ => ⟨rfl,rfl⟩, fun _ => ⟨0, reprZero t c, reprZero u c⟩⟩

lemma mAdd (h : Match T U t u q c a b) (h' : Match T U t u q c a' b') :
    Match T U t u q c (a+a') (b+b') := by
  constructor
  · intro j
    simp only [(h.1 j).1, (h.1 j).2, (h'.1 j).1, (h'.1 j).2, zero_add, and_self]
  · intro j
    obtain ⟨r, hr, kr⟩ := h.2 j
    obtain ⟨s, hs, ks⟩ := h'.2 j
    exact ⟨r+s, reprAdd hr hs, reprAdd kr ks⟩

lemma mScale (s : k) (h : Match T U t u q c a b) :
    Match T U t u q c (s • a) (s • b) := by
  constructor
  · intro j
    simp only [(h.1 j).1, (h.1 j).2, smul_zero, and_self]
  · intro j
    obtain ⟨r, hr, kr⟩ := h.2 j
    exact ⟨s*r, reprSmul _ hr, reprSmul _ kr⟩

lemma mPull (hT : Dimension T t) (hU : Dimension U u) {e : Δ} (f : e ⟶ c)
    (h : Match T U t u q c a b) :
    Match T U t u q e (T.pull (SimplexCategory.toTop.map f) a)
      (U.pull (SimplexCategory.toTop.map f) b) := by
  constructor
  · intro j
    simp only [(h.1 j).1, (h.1 j).2, map_zero, and_self]
  · intro j
    obtain ⟨r, hr, kr⟩ := h.2 j
    exact ⟨r, reprPull hT _ hr, reprPull hU _ kr⟩

lemma mSum {ι : Type*} (s : Finset ι) (x : ι → T.V (sp c)) (y : ι → U.V (sp c))
    (h : ∀ i, Match T U t u q c (x i) (y i)) :
    Match T U t u q c (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (mZero (T := T) (U := U) (t := t) (u := u) (q := q) (c := c))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact mAdd (h i) ih

lemma mVert (hT : Dimension T t) (hU : Dimension U u)
    (ha : a ∈ T.gr (sp c) q) (hb : b ∈ U.gr (sp c) q)
    (h : Match T U t u q c a b) :
    Match T U t u (q+1) c (T.d (sp c) a) (U.d (sp c) b) := by
  constructor
  · intro j
    by_cases hq : q = 0
    · obtain ⟨r, hr, kr⟩ := h.2 hq
      exact ⟨reprClosed hT hr, reprClosed hU kr⟩
    obtain ⟨rfl, rfl⟩ := h.1 (by omega)
    exact ⟨map_zero _, map_zero _⟩
  · intro j
    have hq : q = -1 := by omega
    subst q
    exact ⟨0, ⟨a, ha, by simp⟩, ⟨b, hb, by simp⟩⟩
end Local

lemma mHor (hT : Dimension T t) (hU : Dimension U u)
    {x : Col T X p} {y : Col U X p}
    (h : ∀ c w, Match T U t u q c (x c w) (y c w)) (c) (w : Flag X (p+1) c) :
    Match T U t u q c (horiz T x c w) (horiz U y c w) := by
  cases w with
  | add v f =>
    rw [horiz, horiz]
    exact mAdd (mSum _ _ _ (fun i => mScale _ (h _ _))) (mScale _ (mPull hT hU f (h _ _)))

lemma bridge (hT : Dimension T t) (hU : Dimension U u) (eT : Descent T) (eU : Descent U) :
    Bridge T U t u where
  zero _ _ := ⟨fun _ _ _ => Submodule.zero_mem _, fun _ _ _ => Submodule.zero_mem _,
    fun _ _ _ => mZero⟩
  add h j := ⟨fun p c w => Submodule.add_mem _ (h.1 p c w) (j.1 p c w),
    fun p c w => Submodule.add_mem _ (h.2.1 p c w) (j.2.1 p c w),
    fun p c w => mAdd (h.2.2 p c w) (j.2.2 p c w)⟩
  scale {X n} r {x y} h := ⟨fun p c w => Submodule.smul_mem _ r (h.1 p c w),
    fun p c w => Submodule.smul_mem _ r (h.2.1 p c w),
    fun p c w => mScale r (h.2.2 p c w)⟩
  inc {X n x y} h := by
    refine ⟨eT.inc _ _ h.1, eU.inc _ _ h.2.1, ?_⟩
    intro p c w
    have v := mVert hT hU (h.1 p c w) (h.2.1 p c w) (h.2.2 p c w)
    rw [show n - (p : ℤ) + 1 = n + 1 - p by omega] at v
    cases p with
    | zero => exact v
    | succ p =>
      rw [D, D]
      refine mAdd v (mScale _ ?_)
      rw [show n+1-((p+1 : ℕ) : ℤ) = n-p by omega]
      exact mHor hT hU (h.2.2 p) c w
  pull {X Y n} f {x y} h := ⟨fun p c w => h.1 p c (w.push f),
    fun p c w => h.2.1 p c (w.push f), fun p c w => h.2.2 p c (w.push f)⟩

/-- The cone equation in internal degree q on one simplex. -/
lemma localLift (hT : Dimension T t) (hU : Dimension U u)
    (b : U.V (sp c)) (x : T.V (sp c))
    (hb : b ∈ U.gr (sp c) (q+1)) (hx : x ∈ T.gr (sp c) q)
    (hxB : Match T U t u (q+1) c (T.d (sp c) x) b) (db : U.d (sp c) b = 0) :
    ∃ y ∈ T.gr (sp c) q, ∃ z ∈ U.gr (sp c) q, ∃ w ∈ T.gr (sp c) (q-1),
      Match T U t u q c y z ∧ T.d (sp c) y = T.d (sp c) x ∧
        U.d (sp c) z = b ∧ y + T.d (sp c) w = x := by
  by_cases hp : 0 < q
  · obtain ⟨eq, eb⟩ := hxB.1 (by omega)
    obtain ⟨w, hw, he⟩ := hT.exactAway c q hp.ne' _ hx eq
    exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, w, hw, mZero,
      (map_zero _).trans eq.symm, (map_zero _).trans eb.symm, by rw [he, zero_add]⟩
  have trivialW : (0 : T.V (sp c)) ∈ T.gr (sp c) (q-1) := Submodule.zero_mem _
  by_cases hq : q = 0
  · subst q
    obtain ⟨eq, eb⟩ := hxB.1 (by decide)
    obtain ⟨r, hr, _⟩ := hT.cohom c x hx eq
    refine ⟨x, hx, r • u c, Submodule.smul_mem _ r (hU.degree c), 0, trivialW,
      ⟨by intros; omega, fun _ => ⟨r, hr, 0, Submodule.zero_mem _, by simp⟩⟩,
      rfl, ?_, by simp⟩
    rw [map_smul, hU.closed, smul_zero, eb]
  have lift : ∃ z ∈ U.gr (sp c) q, U.d (sp c) z = b := by
    by_cases hj : q+1 = 0
    · have hq' : q = -1 := by omega
      subst q
      obtain ⟨r, hr, kr⟩ := hxB.2 hj
      have m := T.inc _ _ x hx
      have er := (hT.cohom c _ m (T.sq _ x)).unique hr
        (show Represents T t c (T.d (sp c) x) 0 from ⟨x,hx,by simp⟩)
      subst r
      obtain ⟨z,hz,he⟩ := kr
      exact ⟨z,hz,by simpa using he.symm⟩
    simpa using hU.exactAway c (q+1) hj b hb db
  obtain ⟨z,hz,he⟩ := lift
  exact ⟨x, hx, z, hz, 0, trivialW, ⟨fun h => (hp h).elim, fun h => (hq h).elim⟩,
    rfl, he, by simp⟩

lemma horAdd (x y : Col T X p) : horiz T (x+y) = horiz T x + horiz T y := by
  funext c w
  cases w with
  | add v f =>
    simp only [horiz, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]

lemma dAdd (n : ℤ) (x y : EndC T X) : D T n (x+y) = D T n x + D T n y := by
  funext p c w
  cases p with
  | zero => simp [D]
  | succ p =>
    simp only [D, Pi.add_apply, map_add, horAdd, smul_add]
    rw [add_add_add_comm]

lemma dZero (T : System.{u,v} k) (X : TopCat.{u}) (n : ℤ) :
    D T n (0 : EndC T X) = 0 := by
  simpa using (add_right_cancel
    (show D T n 0 + D T n 0 = 0 + D T n (0 : EndC T X) by rw [← dAdd, zero_add, zero_add]))

lemma dSub (n : ℤ) (x y : EndC T X) : D T n (x-y) = D T n x - D T n y := by
  rw [eq_sub_iff_add_eq, ← dAdd, sub_add_cancel]

def Below (p : ℕ) (x : EndC T X) : Prop := ∀ j, j < p → x j = 0

lemma lead {x : EndC T X} (h : Below p x) (n : ℤ)
    (c) (w : Flag X p c) : D T n x p c w = T.d (sp c) (x p c w) := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [D, h p (by omega)]
    cases w
    simp [horiz]

lemma belowD {x : EndC T X} (h : Below p x) (n : ℤ) : Below p (D T n x) := by
  intro i hi
  funext c w
  rw [lead (fun j hj => h j (by omega)) n c w, h i hi]
  exact map_zero _

lemma pairSub (B : Bridge T U t u)
    {x x' : EndC T X} {y y' : EndC U X} (h : Paired T U t u n x y)
    (h' : Paired T U t u n x' y') : Paired T U t u n (x-x') (y-y') := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using B.add h (B.scale (-1 : k) h')

/-- Cone cycles vanishing below column p. -/
structure Task (T U : System.{u,v} k) (t : Gen T) (u : Gen U)
    (X : TopCat.{u}) (n : ℤ) (p : ℕ) where
  a : EndC T X
  b : EndC U X
  x : EndC T X
  ab : Paired T U t u (n+1) a b
  gx : Good T n x
  db : D U (n+1) b = 0
  dx : D T n x = a
  va : Below p a
  vb : Below p b
  vx : Below p x

/-- A homogeneous prospective primitive, zero below p. -/
structure Piece (T U : System.{u,v} k) (t : Gen T) (u : Gen U)
    (X : TopCat.{u}) (n : ℤ) (p : ℕ) where
  y : EndC T X
  z : EndC U X
  w : EndC T X
  pair : Paired T U t u n y z
  good : Good T (n-1) w
  vy : Below p y
  vz : Below p z
  vw : Below p w

def oneCol {p} (f : Col T X p) : EndC T X :=
  fun i => if h : p = i then h ▸ f else 0

lemma oneAt (f : Col T X p) : oneCol f p = f := by simp [oneCol]
lemma oneAway (f : Col T X p) {i} (h : p ≠ i) : oneCol f i = 0 := by simp [oneCol,h]

lemma oneGood {f : Col T X p}
    (h : ∀ c v, f c v ∈ T.gr (sp c) (n-p)) : Good T n (oneCol f) := by
  intro i c v
  by_cases e : p = i
  · subst i; rw [oneAt]; exact h c v
  rw [oneAway f e]; exact Submodule.zero_mem _

lemma oneBelow (f : Col T X p) : Below p (oneCol f) :=
  fun _ hi => oneAway f hi.ne'

lemma firstPiece (hT : Dimension T t) (hU : Dimension U u)
    (L : Task T U t u X n p) :
    ∃ P : Piece T U t u X n p, D T n P.y p = L.a p ∧ D U n P.z p = L.b p ∧
      (P.y + D T (n-1) P.w) p = L.x p := by
  have ea (c : Δ) (v : Flag X p c) : T.d (sp c) (L.x p c v) = L.a p c v := by
    rw [← lead L.vx n, L.dx]
  have lift (c : Δ) (v : Flag X p c) := localLift hT hU (L.b p c v) (L.x p c v)
    (q := n-p) (by rw [show n - (p : ℤ) + 1 = n+1-p by omega]; exact L.ab.2.1 p c v)
    (L.gx p c v) (by rw [ea, show n - (p : ℤ) + 1 = n+1-p by omega]; exact L.ab.2.2 p c v)
    (by rw [← lead L.vb (n+1), L.db]; rfl)
  choose y hy z hz w hw h using lift
  have hh : Paired T U t u n (oneCol y) (oneCol z) := by
    refine ⟨oneGood hy, oneGood hz, ?_⟩
    intro i c v
    by_cases e : p = i
    · subst i; rw [oneAt, oneAt]; exact (h c v).1
    rw [oneAway y e, oneAway z e]; exact mZero
  have hw' : Good T (n-1) (oneCol w) := by
    apply oneGood
    rw [show n-1-(p : ℤ) = n-p-1 by omega]
    exact hw
  refine ⟨⟨oneCol y, oneCol z, oneCol w, hh, hw', oneBelow y, oneBelow z, oneBelow w⟩, ?_, ?_, ?_⟩
  · funext c v
    change D T n (oneCol y) p c v = _
    rw [lead (oneBelow y), oneAt, (h c v).2.1, ea]
  · funext c v
    change D U n (oneCol z) p c v = _
    rw [lead (oneBelow z), oneAt, (h c v).2.2.1]
  · funext c v
    change oneCol y p c v + D T (n-1) (oneCol w) p c v = _
    rw [lead (oneBelow w), oneAt, oneAt, (h c v).2.2.2]

structure Stage (L : Task T U t u X n 0) (p : ℕ) where
  y : EndC T X
  z : EndC U X
  w : EndC T X
  pair : Paired T U t u n y z
  good : Good T (n-1) w
  ay : Below p (L.a - D T n y)
  bz : Below p (L.b - D U n z)
  xw : Below p (L.x - (y + D T (n-1) w))

variable {L : Task T U t u X n 0}

lemma belowNext {a f : EndC T X} (ha : Below p a) (hf : Below p f)
    (e : f p = a p) : Below (p+1) (a-f) := by
  intro i hi
  rw [Pi.sub_apply]
  by_cases h : i = p
  · subst i; rw [e, sub_self]
  rw [ha i (by omega), hf i (by omega), sub_self]

def preserves (s : Stage L p) (s' : Stage L (p+1)) : Prop :=
  ∀ i, i < p → s'.y i = s.y i ∧ s'.z i = s.z i ∧ s'.w i = s.w i

lemma advance (hT : Dimension T t) (hU : Dimension U u) (eT : Descent T)
    (eU : Descent U) (s : Stage L p) : ∃ s' : Stage L (p+1), preserves s s' := by
  let B := bridge hT hU eT eU
  have g : Good T n (D T (n-1) s.w) := by
    simpa using eT.inc _ _ s.good
  have rx : Good T n (L.x - (s.y + D T (n-1) s.w)) :=
    fun i c v => Submodule.sub_mem _ (L.gx i c v)
      (Submodule.add_mem _ (s.pair.1 i c v) (g i c v))
  have rr : D T n (L.x - (s.y + D T (n-1) s.w)) = L.a - D T n s.y := by
    have hw : D T n (D T (n-1) s.w) = 0 := by simpa using eT.sq (n-1) s.w
    rw [dSub, dAdd, hw, add_zero, L.dx]
  let R : Task T U t u X n p :=
    ⟨_,_,_, pairSub B L.ab (B.inc s.pair), rx,
      by rw [dSub, L.db, eU.sq, sub_self], rr, s.ay, s.bz, s.xw⟩
  obtain ⟨P, hy, hz, hw⟩ := firstPiece hT hU R
  have py := belowNext s.ay (belowD P.vy n) hy
  have pz := belowNext s.bz (belowD P.vz n) hz
  have pw := belowNext s.xw (show Below p (P.y + D T (n-1) P.w) from
    fun i hi => by rw [Pi.add_apply, P.vy i hi, belowD P.vw (n-1) i hi, add_zero]) hw
  refine ⟨⟨s.y + P.y, s.z + P.z, s.w + P.w, B.add s.pair P.pair,
    fun i c v => Submodule.add_mem _ (s.good i c v) (P.good i c v), ?_, ?_, ?_⟩, ?_⟩
  · rw [dAdd, ← sub_sub]; exact py
  · rw [dAdd, ← sub_sub]; exact pz
  · rw [dAdd, add_add_add_comm s.y P.y, ← sub_sub]; exact pw
  · intro i hi
    change (s.y + P.y) i = _ ∧ (s.z + P.z) i = _ ∧ (s.w + P.w) i = _
    simp only [Pi.add_apply, P.vy i hi, P.vz i hi, P.vw i hi, add_zero, and_self]

lemma sameD (n : ℤ) {x y : EndC T X} (i : ℕ) (h : x i = y i)
    (prev : ∀ j, i = j+1 → x j = y j) : D T n x i = D T n y i := by
  funext c v
  cases i with
  | zero => rw [D, D, h]
  | succ j => rw [D, D, h, prev j rfl]

/-- At stage p+1 the equation at p holds permanently. Only the two
adjacent columns enter that equation, so no convergence assumption is needed. -/
lemma complete (L : Task T U t u X n 0)
    (s : ∀ i, Stage L i) (hs : ∀ i, preserves (s i) (s (i+1))) :
    ∃ y : EndC T X, ∃ z : EndC U X, ∃ w : EndC T X,
      Paired T U t u n y z ∧ Good T (n-1) w ∧
      D T n y = L.a ∧ D U n z = L.b ∧ y + D T (n-1) w = L.x := by
  let y : EndC T X := fun i => (s (i+1)).y i
  let z : EndC U X := fun i => (s (i+1)).z i
  let w : EndC T X := fun i => (s (i+1)).w i
  refine ⟨y,z,w, ⟨fun i => (s (i+1)).pair.1 i, fun i => (s (i+1)).pair.2.1 i,
    fun i => (s (i+1)).pair.2.2 i⟩, fun i => (s (i+1)).good i, ?_, ?_, ?_⟩
  · funext i
    rw [sameD n (x := y) (y := (s (i+1)).y) i rfl
      (by rintro j rfl; exact (hs (j+1) j (by omega)).1.symm)]
    exact (sub_eq_zero.mp ((s (i+1)).ay i (by omega))).symm
  · funext i
    rw [sameD n (x := z) (y := (s (i+1)).z) i rfl
      (by rintro j rfl; exact (hs (j+1) j (by omega)).2.1.symm)]
    exact (sub_eq_zero.mp ((s (i+1)).bz i (by omega))).symm
  · funext i
    rw [Pi.add_apply, sameD (n-1) (x := w) (y := (s (i+1)).w) i rfl
      (by rintro j rfl; exact (hs (j+1) j (by omega)).2.2.symm)]
    exact (sub_eq_zero.mp ((s (i+1)).xw i (by omega))).symm

lemma projection (hT : Dimension T t) (hU : Dimension U u)
    (eT : Descent T) (eU : Descent U) : ProjectionQI T U t u := by
  intro X n a b x hp hx _ hb he
  let L : Task T U t u X n 0 :=
    ⟨a,b,x,hp,hx,hb,he,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  let s0 : Stage L 0 :=
    ⟨0,0,0,(bridge hT hU eT eU).zero _ _,fun _ _ _ => Submodule.zero_mem _,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  let step : ∀ i, Stage L i → Stage L (i+1) :=
    fun _ s => Classical.choose (advance hT hU eT eU s)
  let s : ∀ i, Stage L i := Nat.rec s0 step
  exact complete L s (fun i => Classical.choose_spec (advance hT hU eT eU (s i)))

end PairedEnds

theorem OMA.solution : type_of% @OMA.S_mo_327461.main := by
  intro k _ T U t u hT hU eT eU
  exact ⟨PairedEnds.bridge hT hU eT eU, PairedEnds.projection hT hU eT eU,
    PairedEnds.projection hU hT eU eT⟩

