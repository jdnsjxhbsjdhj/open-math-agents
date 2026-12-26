import OMAReductions.R_mo_432963_R1_H2_R1
import Mathlib.Tactic

-- Step mo-432963.R1.H2.R1.H2
-- Credit: @SirMacke

/-!
# Segment-circle implies circle-circle in every Tarski plane

The proof works in the plane, for all nine axioms at once, and does not use the hypothesis that excludes the real plane.
1. The first part (down to `assoc`) is copied from proofs/mo-438613.lean on main: basic neutral geometry, reflections,
   and associativity of the hypotenuse operation H on lengths.
2. `dichotomy`, `exclusive`, `ray_side`: the two sides of an axis, from inner Pasch and half-turns.
3. `leg_core`, `Len.leg`, `Len.tri`: a leg is at most the hypotenuse; the triangle inequality.
4. The segment-circle axiom gives missing legs, so H is monotone and cancellative (`Len.mono`, `Len.cancel`).
5. `Len.circle`: with R = ap, s = cr and s <= R, write H s k = R and put e at height k over c. A point f of the line
   ac between the feet of p and q has fe = fa, and the common point of the circles lies over f. The case R <= s is symmetric.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-438613.lean (credit @uwe-schwarz;
-- sections NeutralCore, RightAngleCalculus and PerpAndMidpoint by @07RUST, partly from proofs/mo-437949.lean, yuka30240)

namespace OMA.CC432963

universe u

/-- Tarski's seven neutral axioms with the lower and upper plane-dimension axioms. -/
structure TarskiPlane (Point : Type u) where
  bet : Point → Point → Point → Prop
  congruent : Point → Point → Point → Point → Prop
  congruenceReversal : ∀ a b, congruent a b b a
  congruenceTransitivity : ∀ a b c d e f,
    congruent a b c d → congruent a b e f → congruent c d e f
  congruenceIdentity : ∀ a b c, congruent a b c c → a = b
  segmentConstruction : ∀ a b c d,
    ∃ e, bet a b e ∧ congruent b e c d
  fiveSegments : ∀ a a' b b' c c' d d',
    congruent a b a' b' → congruent b c b' c' →
    congruent a d a' d' → congruent b d b' d' →
    bet a b c → bet a' b' c' → a ≠ b → congruent c d c' d'
  betweennessIdentity : ∀ a b, bet a b a → a = b
  innerPasch : ∀ a b c p q,
    bet a p c → bet b q c → ∃ x, bet p x b ∧ bet q x a
  lowerDimension : ∃ a b c, ¬ (bet a b c ∨ bet b c a ∨ bet c a b)
  upperDimension : ∀ a b c p q,
    p ≠ q → congruent a p a q → congruent b p b q → congruent c p c q →
    bet a b c ∨ bet b c a ∨ bet c a b

abbrev Segment (Point : Type u) := Point × Point

def CongruentSegments {Point : Type u} (plane : TarskiPlane Point)
    (s t : Segment Point) : Prop :=
  plane.congruent s.1 s.2 t.1 t.2

/-- Reflect the third point through the vertex. The first point is
equidistant from the third point and its reflection. -/
def RightAngle {Point : Type u} (plane : TarskiPlane Point)
    (a vertex c : Point) : Prop :=
  ∃ reflected : Point,
    plane.bet c vertex reflected ∧
    plane.congruent c vertex vertex reflected ∧
    plane.congruent a c a reflected

/-- The graph of the hypotenuse operation, expressed with segment representatives. -/
def Hypotenuse {Point : Type u} (plane : TarskiPlane Point)
    (leg1 leg2 diagonal : Segment Point) : Prop :=
  ∃ a vertex c : Point,
    RightAngle plane a vertex c ∧
    CongruentSegments plane leg1 (a, vertex) ∧
    CongruentSegments plane leg2 (vertex, c) ∧
    CongruentSegments plane diagonal (a, c)




section NeutralCore

theorem cong_refl {X : Type u} (T : TarskiPlane X) (a b : X) :
    T.congruent a b a b :=
  T.congruenceTransitivity b a a b a b (T.congruenceReversal b a) (T.congruenceReversal b a)

theorem cong_symm {X : Type u} (T : TarskiPlane X) {a b c d : X}
    (h : T.congruent a b c d) : T.congruent c d a b :=
  T.congruenceTransitivity a b c d a b h (cong_refl T a b)

theorem cong_trans {X : Type u} (T : TarskiPlane X) {a b c d e f : X}
    (h1 : T.congruent a b c d) (h2 : T.congruent c d e f) : T.congruent a b e f :=
  T.congruenceTransitivity c d a b e f (cong_symm T h1) h2

theorem cong_left_comm {X : Type u} (T : TarskiPlane X) {a b c d : X}
    (h : T.congruent a b c d) : T.congruent b a c d :=
  cong_trans T (T.congruenceReversal b a) h

theorem cong_right_comm {X : Type u} (T : TarskiPlane X) {a b c d : X}
    (h : T.congruent a b c d) : T.congruent a b d c :=
  cong_trans T h (T.congruenceReversal c d)

theorem cong_comm {X : Type u} (T : TarskiPlane X) {a b c d : X}
    (h : T.congruent a b c d) : T.congruent b a d c :=
  cong_right_comm T (cong_left_comm T h)

theorem cong_trivial {X : Type u} (T : TarskiPlane X) (a b : X) :
    T.congruent a a b b := by
  obtain ⟨v, _, hv⟩ := T.segmentConstruction a a b b
  obtain rfl := T.congruenceIdentity _ _ _ hv
  exact hv

theorem segment_quotient {X : Type u} (T : TarskiPlane X) :
    ∃ (L : Type u) (d : X → X → L),
      (∀ a b c e : X, T.congruent a b c e ↔ d a b = d c e) ∧
      (∀ a b : X, d a b = d b a) ∧
      (∀ a b : X, d a a = d b b) ∧
      (∀ t : L, ∃ a b : X, d a b = t) := by
  let s : Setoid (X × X) :=
    ⟨fun p q => T.congruent p.1 p.2 q.1 q.2,
      ⟨fun p => cong_refl T p.1 p.2,
       fun h => cong_symm T h,
       fun h k => cong_trans T h k⟩⟩
  refine ⟨Quotient s, fun a b => Quotient.mk s (a, b),
    fun a b c e => ⟨@Quotient.sound _ s (a, b) (c, e), @Quotient.exact _ s (a, b) (c, e)⟩,
    fun a b => @Quotient.sound _ s (a, b) (b, a) (T.congruenceReversal a b),
    fun a b => @Quotient.sound _ s (a, a) (b, b) (cong_trivial T a b),
    fun t => Quotient.inductionOn t (fun p => ⟨p.1, p.2, rfl⟩)⟩

theorem bet_refl_right {X : Type u} (T : TarskiPlane X) (a b : X) :
    T.bet a b b := by
  obtain ⟨x, h, k⟩ := T.segmentConstruction a b b b
  obtain rfl := T.congruenceIdentity _ _ _ k
  exact h

theorem bet_symm {X : Type u} (T : TarskiPlane X) {a b c : X}
    (h : T.bet a b c) : T.bet c b a := by
  obtain ⟨x, hx, k⟩ := T.innerPasch a b c b c h (bet_refl_right T b c)
  rwa [← T.betweennessIdentity _ _ hx] at k

theorem bet_refl_left {X : Type u} (T : TarskiPlane X) (a b : X) :
    T.bet a a b :=
  bet_symm T (bet_refl_right T b a)

theorem ne_grow {X : Type u} (T : TarskiPlane X) (a b : X) :
    ∃ x : X, T.bet a b x ∧ b ≠ x := by
  obtain ⟨i, j, k, h⟩ := T.lowerDimension
  obtain ⟨x, hx, kx⟩ := T.segmentConstruction a b i j
  refine ⟨x, hx, ?_⟩
  intro e
  subst x
  have ij : i = j := T.congruenceIdentity i j b (cong_symm T kx)
  subst j
  exact h (Or.inl (bet_refl_left T i k))

theorem end_unique {X : Type u} (T : TarskiPlane X) {a b p q : X}
    (hne : a ≠ b) (hp : T.bet a b p) (hq : T.bet a b q)
    (heq : T.congruent b p b q) : p = q := by
  have h := T.fiveSegments a a b b p q q q
    (cong_refl T a b) heq (cong_refl T a q) (cong_refl T b q) hp hq hne
  exact T.congruenceIdentity p q q h

theorem bet_backwards {X : Type u} (T : TarskiPlane X) {a b c e : X}
    (h : T.bet a b c) (k : T.bet a c e) : T.bet b c e := by
  obtain ⟨x, hx, kx⟩ := T.innerPasch c e a b c (bet_symm T h) (bet_symm T k)
  rwa [← T.betweennessIdentity _ _ kx] at hx

theorem bet_inner {X : Type u} (T : TarskiPlane X) {a b c e : X}
    (h : T.bet a b e) (k : T.bet b c e) : T.bet a b c := by
  obtain ⟨x, hx, kx⟩ := T.innerPasch a b e b c h k
  rw [← T.betweennessIdentity _ _ hx] at kx
  exact bet_symm T kx

theorem bet_extend {X : Type u} (T : TarskiPlane X) {a b c e : X}
    (h : T.bet a b c) (k : T.bet b c e) (hne : b ≠ c) : T.bet a c e := by
  obtain ⟨x, hx, kx⟩ := T.segmentConstruction a c c e
  have eq := end_unique T hne (bet_backwards T h hx) k kx
  rwa [eq] at hx

theorem bet_outer {X : Type u} (T : TarskiPlane X) {a b c e : X}
    (h : T.bet a b c) (k : T.bet b c e) (hne : b ≠ c) : T.bet a b e :=
  bet_symm T (bet_extend T (bet_symm T k) (bet_symm T h) hne.symm)

theorem bet_through {X : Type u} (T : TarskiPlane X) {a b c e : X}
    (h : T.bet a b c) (k : T.bet a c e) : T.bet a b e := by
  by_cases hne : b = c
  · simpa only [hne] using k
  exact bet_outer T h (bet_backwards T h k) hne

theorem bet_inside {X : Type u} (T : TarskiPlane X) {a b c e : X}
    (h : T.bet a b e) (k : T.bet b c e) : T.bet a c e :=
  bet_symm T (bet_through T (bet_symm T k) (bet_symm T h))

theorem segment_add {X : Type u} (T : TarskiPlane X) {a b c A E F : X}
    (h : T.bet a b c) (k : T.bet A E F)
    (ab : T.congruent a b A E) (bc : T.congruent b c E F) : T.congruent a c A F := by
  by_cases hne : a = b
  · subst b
    have := T.congruenceIdentity A E a (cong_symm T ab)
    subst E
    exact bc
  have v := T.fiveSegments a A b E c F a A ab bc (cong_trivial T a A) (cong_left_comm T (cong_right_comm T ab)) h k hne
  exact cong_comm T v

theorem inner_five {X : Type u} (T : TarskiPlane X) {a b c p A E F Q : X}
    (h : T.bet a b c) (k : T.bet A E F)
    (ac : T.congruent a c A F) (bc : T.congruent b c E F)
    (ap : T.congruent a p A Q) (cp : T.congruent c p F Q) : T.congruent b p E Q := by
  by_cases hne : a = c
  · subst c
    obtain rfl := T.betweennessIdentity a b h
    have eq := T.congruenceIdentity A F a (cong_symm T ac)
    subst F
    obtain rfl := T.betweennessIdentity A E k
    exact ap
  obtain ⟨x, hx, nx⟩ := ne_grow T a c
  obtain ⟨y, hy, ly⟩ := T.segmentConstruction A F c x
  have xp := T.fiveSegments a A c F x y p Q ac (cong_symm T ly) ap cp hx hy hne
  exact T.fiveSegments x y c F b E p Q
    (cong_comm T (cong_symm T ly)) (cong_comm T bc) xp cp
    (bet_symm T (bet_backwards T h hx)) (bet_symm T (bet_backwards T k hy)) nx.symm

theorem rigid_point {X : Type u} (T : TarskiPlane X) {a b x y : X}
    (hx : T.bet a x b) (ax : T.congruent a x a y) (bx : T.congruent b x b y) : x = y := by
  have h := inner_five T hx hx (cong_refl T a b) (cong_refl T x b) ax bx
  exact T.congruenceIdentity x y x (cong_symm T h)

theorem split_segment {X : Type u} (T : TarskiPlane X) {a b c A F : X}
    (h : T.bet a b c) (hac : T.congruent a c A F) :
    ∃ E : X, T.bet A E F ∧ T.congruent a b A E ∧ T.congruent b c E F := by
  obtain ⟨t, ht, nt⟩ := ne_grow T F A
  obtain ⟨v, hv, lv⟩ := T.segmentConstruction t A a b
  obtain ⟨w, hw, lw⟩ := T.segmentConstruction t v b c
  have hvw : T.bet A v w := bet_backwards T hv hw
  have htw : T.bet t A w := bet_through T hv hw
  have law : T.congruent a c A w := segment_add T h hvw (cong_symm T lv) (cong_symm T lw)
  have ef : w = F := end_unique T nt.symm htw (bet_symm T ht) (cong_trans T (cong_symm T law) hac)
  exact ⟨v, ef ▸ hvw, cong_symm T lv, ef ▸ cong_symm T lw⟩

theorem congr_bet {X : Type u} (T : TarskiPlane X) {a b c A E F : X}
    (h : T.bet a b c) (ab : T.congruent a b A E) (bc : T.congruent b c E F)
    (ac : T.congruent a c A F) : T.bet A E F := by
  obtain ⟨v, hv, lv, kv⟩ := split_segment T h ac
  have eq : v = E := rigid_point T hv
    (cong_trans T (cong_symm T lv) ab)
    (cong_left_comm T (cong_right_comm T (cong_trans T (cong_symm T kv) bc)))
  rwa [eq] at hv

theorem halfturn_iso {X : Type u} (T : TarskiPlane X) {a b o A E : X}
    (ha : T.bet a o A ∧ T.congruent a o o A)
    (hb : T.bet b o E ∧ T.congruent b o o E) : T.congruent a b A E := by
  obtain ⟨L, d, D, rev, zero, _⟩ := segment_quotient T
  have da : d a o = d o A := (D ..).1 ha.2
  have db : d b o = d o E := (D ..).1 hb.2
  obtain ⟨ba, _⟩ := ha
  obtain ⟨bb, _⟩ := hb
  have grow (x y z w : X) : ∃ t : X, T.bet x y t ∧ d y t = d z w := by
    obtain ⟨t, ht, lt⟩ := T.segmentConstruction x y z w; exact ⟨t, ht, (D ..).1 lt⟩
  have glue {p q r P Q R : X} (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p q = d P Q) (h2 : d q r = d Q R) : d p r = d P R :=
    (D ..).1 (segment_add T hp hP ((D ..).2 h1) ((D ..).2 h2))
  have five {p q r t P Q R S : X} (hne : p ≠ q) (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p q = d P Q) (h2 : d q r = d Q R) (h3 : d p t = d P S) (h4 : d q t = d Q S) :
      d r t = d R S :=
    (D ..).1 (T.fiveSegments p P q Q r R t S ((D ..).2 h1) ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h4) hp hP hne)
  have iFive {p q r t P Q R S : X} (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p r = d P R) (h2 : d q r = d Q R) (h3 : d p t = d P S) (h4 : d r t = d R S) :
      d q t = d Q S :=
    (D ..).1 (inner_five T hp hP ((D ..).2 h1) ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h4))
  by_cases oa : o = a
  · subst a
    have oo : o = A := T.congruenceIdentity o A o ((D ..).2 (da.symm.trans (zero o o)))
    subst A
    exact (D ..).2 (by rw [rev o b, db])
  by_cases ob : o = b
  · subst b
    have oo : o = E := T.congruenceIdentity o E o ((D ..).2 (db.symm.trans (zero o o)))
    subst E
    exact (D ..).2 (by rw [da, rev o A])
  have oa' : o ≠ A := by rintro rfl; exact oa (T.congruenceIdentity o a o ((D ..).2 (by rw [rev o a, da, zero o o])))
  have ob' : o ≠ E := by rintro rfl; exact ob (T.congruenceIdentity o b o ((D ..).2 (by rw [rev o b, db, zero o o])))
  obtain ⟨u, ou, au⟩ := grow o a o b
  obtain ⟨U, oU, AU⟩ := grow o A o b
  obtain ⟨v, ov, bv⟩ := grow o b o a
  obtain ⟨V, oV, EV⟩ := grow o E o a
  have rau : d o u = d o U := glue ou oU (by rw [rev o a, da]) (by rw [au, AU])
  have rbv : d o v = d o V := glue ov oV (by rw [rev o b, db]) (by rw [bv, EV])
  have rab : d u o = d o v := glue (bet_symm T ou) ov (by rw [rev u a, au]) (by rw [rev a o, ← bv, rev b v])
  have uu : T.bet u o U := bet_outer T (bet_symm T (bet_outer T (bet_symm T ba) ou oa)) oU oa'
  have vv : T.bet v o V := bet_outer T (bet_symm T (bet_outer T (bet_symm T bb) ov ob)) oV ob'
  have uo : u ≠ o := fun h => oa (T.betweennessIdentity _ _ (h ▸ ou))
  have diagon : d U V = d v u :=
    five (t := V) (S := u) uo uu (bet_symm T vv)
      (by rw [rab, rbv, rev o V])
      (by rw [← rau, rev o u, rab])
      (rev u V)
      (by rw [← rbv, ← rab, rev u o])
  have av : d a v = d A V :=
    iFive (t := v) (S := V) ou oU rau (by rw [au, AU])
      rbv (by rw [rev u v, ← diagon])
  have ab : d a b = d A E := by
    have h1 := iFive (t := a) (S := A) ov oV rbv (by rw [bv, EV])
      (by rw [rev o a, da]) (by rw [rev v a, av, rev A V])
    rw [rev a b, h1, rev E A]
  exact (D ..).2 ab

theorem revmid {X : Type u} (T : TarskiPlane X) {a b c : X}
    (h : T.bet a b c ∧ T.congruent a b b c) : T.bet c b a ∧ T.congruent c b b a :=
  ⟨bet_symm T h.1, cong_comm T (cong_symm T h.2)⟩

theorem reflect_exists {X : Type u} (T : TarskiPlane X) (a p : X) :
    ∃ q : X, T.bet a p q ∧ T.congruent a p p q := by
  obtain ⟨q, h, l⟩ := T.segmentConstruction a p a p
  exact ⟨q, h, cong_symm T l⟩

theorem reflect_unique {X : Type u} (T : TarskiPlane X) {a p b c : X}
    (h : T.bet a p b ∧ T.congruent a p p b)
    (k : T.bet a p c ∧ T.congruent a p p c) : b = c := by
  by_cases ap : a = p
  · subst a
    have t : p = b := T.congruenceIdentity p b p (cong_symm T h.2)
    have s : p = c := T.congruenceIdentity p c p (cong_symm T k.2)
    exact t.symm.trans s
  exact end_unique T ap h.1 k.1 (cong_trans T (cong_symm T h.2) k.2)

theorem mid_unique {X : Type u} (T : TarskiPlane X) {a b x y : X}
    (h : T.bet a x b ∧ T.congruent a x x b)
    (k : T.bet a y b ∧ T.congruent a y y b) : x = y := by
  obtain ⟨L, d, D, rev, zero, _⟩ := segment_quotient T
  obtain ⟨v, hv⟩ := reflect_exists T y x
  have av : d a y = d b v := (D ..).1 (halfturn_iso T h hv)
  have bv : d b y = d a v := (D ..).1 (halfturn_iso T (revmid T h) hv)
  have ky : d a y = d y b := (D ..).1 k.2
  have yv : y = v := rigid_point T k.1 ((D ..).2 (by grind)) ((D ..).2 (by grind))
  exact (T.betweennessIdentity y x (yv ▸ hv.1)).symm

theorem length_arithmetic {X L : Type u} (T : TarskiPlane X) (d : X → X → L)
    (D : ∀ a b c e : X, T.congruent a b c e ↔ d a b = d c e)
    (rev : ∀ a b : X, d a b = d b a) (zero : ∀ a b : X, d a a = d b b)
    (surj : ∀ t : L, ∃ a b : X, d a b = t)
    (conn : ∀ a b p q : X, a ≠ b → T.bet a b p → T.bet a b q → T.bet b p q ∨ T.bet b q p) :
    ∃ g : AddCancelCommMonoid L, let _ := g; ∃ o : LinearOrder L, let _ := o;
      IsOrderedCancelAddMonoid L ∧ (∀ a b : X, 0 ≤ d a b) ∧ (∀ a : X, d a a = 0) ∧
      (∀ a b c : X, T.bet a b c → d a b + d b c = d a c) := by
  classical
  obtain ⟨i, j, k, hijk⟩ := T.lowerDimension
  have grow (a b c e : X) : ∃ x : X, T.bet a b x ∧ d b x = d c e := by
    obtain ⟨x, h, l⟩ := T.segmentConstruction a b c e; exact ⟨x, h, (D ..).1 l⟩
  have place (a b : X) (v : L) : ∃ c : X, T.bet a b c ∧ d b c = v := by
    obtain ⟨q, t, rfl⟩ := surj v; exact grow a b q t
  have span (u v : L) : ∃ a b c : X, T.bet a b c ∧ d a b = u ∧ d b c = v := by
    obtain ⟨a, b, h⟩ := surj u; obtain ⟨c, hc, l⟩ := place a b v; exact ⟨a, b, c, hc, h, l⟩
  have span' := span
  choose A E F seg ab bc using span'
  let _ : Zero L := ⟨d i i⟩
  let _ : Add L := ⟨fun u v => d (A u v) (F u v)⟩
  have sum (a b c : X) (h : T.bet a b c) : d a b + d b c = d a c :=
    (D ..).1 (segment_add T (seg (d a b) (d b c)) h ((D ..).2 (ab ..)) ((D ..).2 (bc ..)))
  have zlen (a : X) : d a a = 0 := zero a i
  have comm (u v : L) : u + v = v + u := by
    obtain ⟨a, b, c, h, rfl, rfl⟩ := span u v
    rw [sum a b c h, rev a c, ← sum c b a (bet_symm T h), rev c b, rev b a]
  have unit (u : L) : u + 0 = u := by
    obtain ⟨a, b, rfl⟩ := surj u; rw [← zlen b]; exact sum a b b (bet_refl_right T a b)
  have assoc (u v w : L) : u + v + w = u + (v + w) := by
    obtain ⟨a, b, c, h, rfl, rfl⟩ := span u v
    obtain ⟨e, he, rfl⟩ := place a c w
    rw [sum a b c h, sum a c e he, sum b c e (bet_backwards T h he), sum a b e (bet_through T h he)]
  have cancel (u v w : L) (eq : u + v = u + w) : v = w := by
    obtain ⟨a, b, rfl⟩ := surj u
    obtain ⟨c, h, rfl⟩ := place a b v
    obtain ⟨e, he, rfl⟩ := place a b w
    rw [sum a b c h, sum a b e he] at eq
    have h1 := inner_five T (bet_symm T h) (bet_symm T he)
      ((D ..).2 (by grind)) ((D ..).2 rfl) ((D ..).2 (zero c e)) ((D ..).2 (by grind))
    exact (D ..).1 h1
  let g : AddCancelCommMonoid L :=
    { add_assoc := assoc
      add_zero := unit
      zero_add := fun x => (comm 0 x).trans (unit x)
      nsmul := nsmulRec
      add_comm := comm
      add_left_cancel := fun x _ _ => cancel x _ _ }
  have conical (u v : L) (eq : g.add u v = 0) : u = 0 := by
    obtain ⟨a, b, c, h, rfl, rfl⟩ := span u v
    change d a b + d b c = 0 at eq
    rw [sum a b c h, ← zlen a] at eq
    have ac : a = c := T.congruenceIdentity a c a ((D ..).2 eq)
    subst c
    obtain rfl := T.betweennessIdentity a b h
    exact zlen a
  have total (u v : L) : (∃ w, g.add u w = v) ∨ (∃ w, g.add v w = u) := by
    have ine : i ≠ j := by rintro rfl; exact hijk (Or.inl (bet_refl_left T i k))
    obtain ⟨p, hp, rfl⟩ := place i j u
    obtain ⟨q, hq, rfl⟩ := place i j v
    rcases conn i j p q ine hp hq with h | h
    · exact Or.inl ⟨d p q, sum j p q h⟩
    · exact Or.inr ⟨d q p, sum j q p h⟩
  let o : LinearOrder L :=
    { le := fun u v => ∃ w, g.add u w = v
      le_refl := fun u => ⟨0, g.add_zero u⟩
      le_trans := by
        intro u v w ⟨t, h⟩ ⟨s, k⟩
        refine ⟨g.add t s, ?_⟩
        exact (assoc u t s).symm.trans (by rw [show u + t = v from h, show v + s = w from k])
      le_antisymm := by
        intro u v ⟨s, h⟩ ⟨t, k⟩
        have eq : u + (s + t) = u + 0 :=
          (assoc u s t).symm.trans (by rw [show u + s = v from h, show v + t = u from k, unit u])
        have se : s = 0 := conical s t (cancel u (s + t) 0 eq)
        have h' : u + s = v := h
        rw [se, unit u] at h'
        exact h'
      le_total := total
      toDecidableLE := Classical.decRel _ }
  have mono : @IsOrderedAddMonoid L g.toAddCommMonoid o.toPartialOrder.toPreorder :=
    { add_le_add_left := fun a b h c => by
        obtain ⟨w, hw⟩ := h
        refine ⟨w, ?_⟩
        change (a + c) + w = b + c
        calc (a + c) + w = a + (c + w) := assoc a c w
          _ = a + (w + c) := by rw [comm c w]
          _ = (a + w) + c := (assoc a w c).symm
          _ = b + c := by rw [show a + w = b from hw]
      add_le_add_right := fun a b h c => by
        obtain ⟨w, hw⟩ := h
        refine ⟨w, ?_⟩
        change (c + a) + w = c + b
        exact (assoc c a w).trans (by rw [show a + w = b from hw]) }
  have ord : @IsOrderedCancelAddMonoid L g.toAddCommMonoid o.toPartialOrder.toPreorder :=
    { toIsOrderedAddMonoid := mono
      le_of_add_le_add_left := fun a b c h => by
        obtain ⟨w, hw⟩ := h
        refine ⟨w, cancel a (b + w) c ?_⟩
        exact (assoc a b w).symm.trans hw
      le_of_add_le_add_right := fun a b c h => by
        obtain ⟨w, hw⟩ := h
        refine ⟨w, cancel a (b + w) c ?_⟩
        calc a + (b + w) = (b + w) + a := comm a (b + w)
          _ = b + (w + a) := assoc b w a
          _ = b + (a + w) := by rw [comm w a]
          _ = (b + a) + w := (assoc b a w).symm
          _ = c + a := hw
          _ = a + c := comm c a }
  exact ⟨g, o, ord, fun a b => ⟨d a b, g.zero_add _⟩, zlen, sum⟩

theorem from_bisector {X L : Type u} (T : TarskiPlane X) (d : X → X → L)
    (D : ∀ a b c e : X, T.congruent a b c e ↔ d a b = d c e)
    (_rev : ∀ a b : X, d a b = d b a) (_zero : ∀ a b : X, d a a = d b b)
    {i j p q : X} (ij : i ≠ j) (pq : p ≠ q) (hi : d i p = d i q) (hj : d j p = d j q)
    {a b c e : X} (ab : a ≠ b) (hc : T.bet a b c) (he : T.bet a b e) :
    T.bet b c e ∨ T.bet b e c := by
  have grow (x y z w : X) : ∃ t : X, T.bet x y t ∧ d y t = d z w := by
    obtain ⟨t, ht, lt⟩ := T.segmentConstruction x y z w; exact ⟨t, ht, (D ..).1 lt⟩
  obtain ⟨u, hu, lu⟩ := grow i j b c
  obtain ⟨v, hv, lv⟩ := grow i j b e
  have up : d u p = d u q :=
    (D ..).1 (T.fiveSegments i i j j u u p q (cong_refl T i j) (cong_refl T j u)
      ((D ..).2 hi) ((D ..).2 hj) hu hu ij)
  have vp : d v p = d v q :=
    (D ..).1 (T.fiveSegments i i j j v v p q (cong_refl T i j) (cong_refl T j v)
      ((D ..).2 hi) ((D ..).2 hj) hv hv ij)
  have order : T.bet j u v ∨ T.bet j v u := by
    rcases T.upperDimension i u v p q pq ((D ..).2 hi) ((D ..).2 up) ((D ..).2 vp) with h | h | h
    · exact Or.inl (bet_backwards T hu h)
    · exact Or.inr (bet_backwards T hv (bet_symm T h))
    · have t := bet_backwards T (bet_symm T hv) h
      obtain ⟨x, hx, kx⟩ := T.innerPasch j i u i j t hu
      exact (ij ((T.betweennessIdentity _ _ hx).trans (T.betweennessIdentity _ _ kx).symm)).elim
  have transfer {c e u v : X} (hc : T.bet a b c) (he : T.bet a b e)
      (lu : d j u = d b c) (lv : d j v = d b e) (h : T.bet j u v) : T.bet b c e := by
    obtain ⟨t, ht, lt⟩ := grow a c u v
    have k := bet_backwards T hc ht
    have bt : d b t = d j v := (D ..).1 (segment_add T k h ((D ..).2 lu.symm) ((D ..).2 lt))
    have z := end_unique T ab (bet_through T hc ht) he ((D ..).2 (bt.trans lv))
    rwa [z] at k
  exact order.imp (transfer hc he lu lv) (transfer he hc lv lu)

theorem ray_connected {X : Type u} (T : TarskiPlane X) (a b c e : X)
    (ab : a ≠ b) (hc : T.bet a b c) (he : T.bet a b e) : T.bet b c e ∨ T.bet b e c := by
  obtain ⟨L, d, D, rev, zero, _⟩ := segment_quotient T
  by_cases bc : b = c
  · subst c; exact Or.inl (bet_refl_left T b e)
  by_cases beq : b = e
  · subst e; exact Or.inr (bet_refl_left T b c)
  by_cases ce : c = e
  · subst e; exact Or.inl (bet_refl_right T b c)
  have grow (x y z w : X) : ∃ t : X, T.bet x y t ∧ d y t = d z w := by
    obtain ⟨t, ht, lt⟩ := T.segmentConstruction x y z w; exact ⟨t, ht, (D ..).1 lt⟩
  have glue {p q r P Q R : X} (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p q = d P Q) (h2 : d q r = d Q R) : d p r = d P R :=
    (D ..).1 (segment_add T hp hP ((D ..).2 h1) ((D ..).2 h2))
  have five {p q r t P Q R S : X} (hne : p ≠ q) (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p q = d P Q) (h2 : d q r = d Q R) (h3 : d p t = d P S) (h4 : d q t = d Q S) :
      d r t = d R S :=
    (D ..).1 (T.fiveSegments p P q Q r R t S ((D ..).2 h1) ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h4) hp hP hne)
  obtain ⟨u, hu, lu⟩ := grow a e c e
  obtain ⟨v, hv, lv⟩ := grow a c c e
  obtain ⟨w, hw, lw⟩ := grow a u c b
  obtain ⟨z, hz, lz⟩ := grow a v e b
  have aub := bet_through T he hu
  have avb := bet_through T hc hv
  have eu := bet_backwards T he hu
  have cv := bet_backwards T hc hv
  have uw := bet_backwards T aub hw
  have vz := bet_backwards T avb hz
  have cu := bet_backwards T hu hw
  have ev := bet_backwards T hv hz
  have bv' := bet_through T cv vz
  have la : d b u = d z c := glue eu (bet_symm T ev) (by rw [rev b e, ← lz, rev v z]) (by rw [lu, ← lv, rev c v])
  have lb : d b w = d z b := glue uw (bet_symm T bv') la (by rw [lw, rev c b])
  have zw : w = z := end_unique T ab (bet_through T aub hw) (bet_through T avb hz) ((D ..).2 (by rw [lb, rev z b]))
  subst z
  have diag' : d v u = d e c := by
    have h1 := five (t := u) (S := c) bc cv (bet_symm T cu)
      (by rw [rev b c, ← lw, rev u w])
      (by rw [lv, ← lu, rev e u])
      la
      (rev c u)
    exact h1
  by_cases cu' : c = u
  · exact Or.inr (cu' ▸ eu)
  by_cases ev' : e = v
  · exact Or.inl (ev' ▸ cv)
  exact from_bisector T d D rev zero ev' cu' (by rw [rev e c, lu]) (by rw [rev v c, lv, rev c e, ← diag']) ab hc he

theorem compare_inside {X : Type u} (T : TarskiPlane X) {o a b e : X}
    (h : T.bet o a e) (k : T.bet o b e) : T.bet o a b ∨ T.bet o b a := by
  obtain ⟨s, hs, ns⟩ := ne_grow T e o
  have f := bet_symm T hs
  exact ray_connected T s o a b ns.symm (bet_inner T f h) (bet_inner T f k)

theorem neutral_lines {X : Type u} (T : TarskiPlane X) :
    ∃ lines : Set (Set X),
      (∀ a b : X, ∃ s ∈ lines, a ∈ s ∧ b ∈ s) ∧
      (∀ s ∈ lines, ∀ t ∈ lines, s ≠ t → (s ∩ t).Subsingleton) ∧
      (∀ s ∈ lines, ∃ a : X, a ∉ s) ∧
      (∀ s ∈ lines, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, T.bet a b c ∨ T.bet b c a ∨ T.bet c a b) ∧
      (∀ s ∈ lines, ∀ a x b : X, a ∈ s → b ∈ s → T.bet a x b → x ∈ s) ∧
      (∀ s ∈ lines, ∀ a x b : X, a ∈ s → x ∈ s → T.bet a x b ∧ T.congruent a x x b → b ∈ s) := by
  classical
  let col (a b c : X) := T.bet a b c ∨ T.bet b c a ∨ T.bet c a b
  have last (a b c : X) : col a b c ↔ col a c b := by
    constructor <;> rintro (h | h | h)
    · exact Or.inr (Or.inl (bet_symm T h))
    · exact Or.inl (bet_symm T h)
    · exact Or.inr (Or.inr (bet_symm T h))
    · exact Or.inr (Or.inl (bet_symm T h))
    · exact Or.inl (bet_symm T h)
    · exact Or.inr (Or.inr (bet_symm T h))
  have swap (a b c : X) : col a b c ↔ col b a c := by
    constructor <;> rintro (h | h | h)
    · exact Or.inr (Or.inr (bet_symm T h))
    · exact Or.inr (Or.inl (bet_symm T h))
    · exact Or.inl (bet_symm T h)
    · exact Or.inr (Or.inr (bet_symm T h))
    · exact Or.inr (Or.inl (bet_symm T h))
    · exact Or.inl (bet_symm T h)
  have tr₁ (a b : X) : col a b a := Or.inr (Or.inr (bet_refl_left T a b))
  have tr₂ (a b : X) : col a b b := Or.inl (bet_refl_right T a b)
  have gen (p q a b : X) (pq : p ≠ q) (ha : col p q a) (hb : col p q b) : col p a b := by
    have pos (h : T.bet p q a) (k : T.bet p q b) : col p a b := by
      rcases ray_connected T p q a b pq h k with o | o
      · by_cases eq : q = a
        · exact Or.inl (eq ▸ k)
        exact Or.inl (bet_extend T h o eq)
      · by_cases eq : q = b
        · exact (last p a b).2 (Or.inl (eq ▸ h))
        exact (last p a b).2 (Or.inl (bet_extend T k o eq))
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exact pos ha hb
    · exact (last p a b).2 (Or.inl (bet_through T (bet_symm T hb) ha))
    · exact Or.inr (Or.inr (bet_outer T hb ha pq))
    · exact Or.inl (bet_through T (bet_symm T ha) hb)
    · rcases compare_inside T (bet_symm T ha) (bet_symm T hb) with h | h
      · exact Or.inl h
      · exact (last p a b).2 (Or.inl h)
    · exact Or.inr (Or.inr (bet_inner T hb (bet_symm T ha)))
    · exact (last p a b).2 (Or.inr (Or.inr (bet_outer T ha hb pq)))
    · exact (last p a b).2 (Or.inr (Or.inr (bet_inner T ha (bet_symm T hb))))
    · rcases ray_connected T q p a b pq.symm (bet_symm T ha) (bet_symm T hb) with h | h
      · exact Or.inl h
      · exact (last p a b).2 (Or.inl h)
  let S (a b : X) : Set X := {x | col a b x}
  have exchange {p q a : X} (pq : p ≠ q) (pa : p ≠ a) (h : a ∈ S p q) : S p q = S p a := by
    ext x; exact ⟨gen p q a x pq h, gen p a q x pa ((last p q a).1 h)⟩
  have symmetry (p q : X) : S p q = S q p := Set.ext (fun x => swap p q x)
  have rebase {p q a b : X} (pq : p ≠ q) (ab : a ≠ b) (ha : a ∈ S p q) (hb : b ∈ S p q) :
      S p q = S a b := by
    by_cases pa : p = a
    · subst a; exact exchange pq ab hb
    have eq := (exchange pq pa ha).trans (symmetry p a)
    exact eq.trans (exchange (Ne.symm pa) ab (eq ▸ hb))
  let lines : Set (Set X) := {s | ∃ p q, p ≠ q ∧ s = S p q}
  have seteq {s : Set X} (hs : s ∈ lines) {a b : X} (ne : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
      s = S a b := by
    obtain ⟨p, q, pq, rfl⟩ := hs; exact rebase pq ne ha hb
  have triple {s : Set X} (hs : s ∈ lines) {a b c : X}
      (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : col a b c := by
    by_cases ab : a = b
    · subst b; exact Or.inl (bet_refl_left T a c)
    change c ∈ S a b
    rwa [← seteq hs ab ha hb]
  refine ⟨lines, ?_, ?_, ?_, fun _ hs _ ha _ hb _ hc => triple hs ha hb hc, ?_, ?_⟩
  · intro a b
    by_cases ab : a = b
    · subst b
      obtain ⟨v, _, nv⟩ := ne_grow T a a
      exact ⟨S a v, ⟨a, v, nv, rfl⟩, tr₁ a v, tr₁ a v⟩
    exact ⟨S a b, ⟨a, b, ab, rfl⟩, tr₁ a b, tr₂ a b⟩
  · intro s hs t ht ne a ha b hb
    by_contra ab
    exact ne ((seteq hs ab ha.1 hb.1).trans (seteq ht ab ha.2 hb.2).symm)
  · intro s hs
    by_contra! h
    obtain ⟨a, b, c, hc⟩ := T.lowerDimension
    exact hc (triple hs (h a) (h b) (h c))
  · intro s hs a x b ha hb h
    by_cases ab : a = b
    · subst b; exact T.betweennessIdentity a x h ▸ ha
    rw [seteq hs ab ha hb]; exact (last a b x).2 (Or.inl h)
  · intro s hs a x b ha hx h
    by_cases ax : a = x
    · subst x; exact T.congruenceIdentity a b a (cong_symm T h.2) ▸ ha
    rw [seteq hs ax ha hx]; exact Or.inl h.1

theorem isosceles_mid {X : Type u} (T : TarskiPlane X) {a b w : X}
    (equ : T.congruent w a w b) : ∃ x : X, T.bet a x b ∧ T.congruent a x x b := by
  obtain ⟨L, d, D, rev, zero, surj⟩ := segment_quotient T
  have conn := ray_connected T
  obtain ⟨g, o, ord, nn, zl, add⟩ := length_arithmetic T d D rev zero surj conn
  let _ := g; let _ := o; let _ := ord
  have five {p q r t P Q R S : X} (hne : p ≠ q) (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p q = d P Q) (h2 : d q r = d Q R) (h3 : d p t = d P S) (h4 : d q t = d Q S) :
      d r t = d R S :=
    (D ..).1 (T.fiveSegments p P q Q r R t S ((D ..).2 h1) ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h4) hp hP hne)
  have iFive {p q r t P Q R S : X} (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p r = d P R) (h2 : d q r = d Q R) (h3 : d p t = d P S) (h4 : d r t = d R S) :
      d q t = d Q S :=
    (D ..).1 (inner_five T hp hP ((D ..).2 h1) ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h4))
  have eq : d w a = d w b := (D ..).1 equ
  by_cases ab : a = b
  · subst b; exact ⟨a, bet_refl_right T a a, cong_refl T a a⟩
  by_cases col : T.bet a b w ∨ T.bet b w a ∨ T.bet w a b
  · rcases col with h | h | h
    · have k := add a b w h
      have hz : d a b = 0 := by
        have : d a b + d b w = d b w := by rw [k, rev a w, eq, rev w b]
        exact add_right_cancel (by simpa only [zero_add] using this)
      exact (ab (T.congruenceIdentity a b a ((D ..).2 (hz.trans (zl a).symm)))).elim
    · exact ⟨w, bet_symm T h, (D ..).2 ((rev a w).trans eq)⟩
    · have k := add w a b h
      have hz : d a b = 0 := by
        have : d w a + d a b = d w a := by rw [k, eq]
        exact add_left_cancel (by simpa only [add_zero] using this)
      exact (ab (T.congruenceIdentity a b a ((D ..).2 (hz.trans (zl a).symm)))).elim
  obtain ⟨p, hp⟩ := reflect_exists T w a
  obtain ⟨q, hq⟩ := reflect_exists T w b
  have ap : d w a = d a p := (D ..).1 hp.2
  have bq : d w b = d b q := (D ..).1 hq.2
  have wa : w ≠ a := by rintro rfl; exact col (Or.inr (Or.inr (bet_refl_left T w b)))
  have diag : d p b = d q a :=
    five wa hp.1 hq.1 eq (by grind) eq.symm (rev a b)
  obtain ⟨r, hr1, hr2⟩ := T.innerPasch p q w a b (bet_symm T hp.1) (bet_symm T hq.1)
  obtain ⟨r', k, lo, hi⟩ := split_segment T hr2 ((D ..).2 (show d b p = d a q by rw [rev b p, diag, rev q a]))
  have dlo : d b r = d a r' := (D ..).1 lo
  have dhi : d r p = d r' q := (D ..).1 hi
  have ra : d r a = d r' b := iFive hr2 k (by rw [rev b p, diag, rev q a]) dhi (rev b a) (by rw [rev p a, ← ap, eq, bq, rev b q])
  have rq : d r q = d r' p := iFive hr2 k (by rw [rev b p, diag, rev q a]) dhi (by rw [← bq, ← eq, ap]) (rev p q)
  have hr' : T.bet b r' p :=
    congr_bet T hr1 ((D ..).2 (by rw [rev a r, ra, rev r' b])) ((D ..).2 rq) ((D ..).2 (by rw [rev a q, ← diag, rev p b]))
  obtain ⟨lines, join, meet, _, coll, inside, extend⟩ := neutral_lines T
  obtain ⟨s, hs, as', qs⟩ := join a q
  obtain ⟨l, hl, bl, pl⟩ := join b p
  have ne : s ≠ l := by
    rintro rfl
    have ws := extend s hs p a w pl as' (revmid T hp)
    exact col (coll s hs a as' b bl w ws)
  have same : r = r' :=
    meet s hs l hl ne ⟨inside s hs a r q as' qs hr1, inside l hl b r p bl pl hr2⟩
      ⟨inside s hs a r' q as' qs k, inside l hl b r' p bl pl hr'⟩
  subst r'
  obtain ⟨z, hz, hz'⟩ := T.innerPasch w b p a r hp.1 hr2
  have zc : d z b = d z a := iFive (t := b) (S := a) hz' hz' rfl rfl ra.symm eq.symm
  exact ⟨z, hz, (D ..).2 (by rw [rev a z, zc])⟩

theorem bisector_col {X : Type u} (T : TarskiPlane X) {i j v p q : X}
    (ne : i ≠ j) (col : T.bet i j v ∨ T.bet j v i ∨ T.bet v i j)
    (hi : T.congruent i p i q) (hj : T.congruent j p j q) :
    T.congruent v p v q := by
  rcases col with h | h | h
  · exact T.fiveSegments i i j j v v p q (cong_refl T i j) (cong_refl T j v) hi hj h h ne
  · exact inner_five T h h (cong_refl T j i) (cong_refl T v i) hj hi
  · exact T.fiveSegments j j i i v v p q (cong_refl T j i) (cong_refl T i v) hj hi
      (bet_symm T h) (bet_symm T h) ne.symm

end NeutralCore

section RightAngleCalculus

theorem rightAngle_symm {X : Type u} (T : TarskiPlane X) {a v c : X}
    (h : RightAngle T a v c) : RightAngle T c v a := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  obtain ⟨c', hbc, hcc, hac⟩ := h
  obtain ⟨a', hba, haa⟩ := reflect_exists T a v
  refine ⟨a', hba, haa, ?_⟩
  have h1 : d c a' = d c' a := (D ..).1 (halfturn_iso T ⟨hbc, hcc⟩ (revmid T ⟨hba, haa⟩))
  have h2 : d a c = d a c' := (D ..).1 hac
  exact (D ..).2 (by rw [rev c a, h2, rev a c', ← h1])

theorem rightAngle_col_left {X : Type u} (T : TarskiPlane X) {a a' v c : X}
    (hne : a ≠ v) (col : T.bet a v a' ∨ T.bet v a' a ∨ T.bet a' a v)
    (h : RightAngle T a v c) : RightAngle T a' v c := by
  obtain ⟨c', hbc, hcc, hac⟩ := h
  exact ⟨c', hbc, hcc, bisector_col T hne col hac (cong_left_comm T hcc)⟩

theorem rightAngle_reflect {X : Type u} (T : TarskiPlane X) {a v c c' : X}
    (h : RightAngle T a v c) (hbet : T.bet c v c') (hcong : T.congruent c v v c') :
    RightAngle T a v c' := by
  obtain ⟨c'', hbc, hcc, hac⟩ := h
  have eq : c' = c'' := reflect_unique T ⟨hbet, hcong⟩ ⟨hbc, hcc⟩
  subst c''
  exact ⟨c, bet_symm T hbet, cong_comm T (cong_symm T hcong), cong_symm T hac⟩

theorem rightAngle_zero_right {X : Type u} (T : TarskiPlane X) (a v : X) :
    RightAngle T a v v :=
  ⟨v, bet_refl_right T v v, cong_refl T v v, cong_refl T a v⟩

theorem rightAngle_zero_left {X : Type u} (T : TarskiPlane X) (v c : X) :
    RightAngle T v v c :=
  rightAngle_symm T (rightAngle_zero_right T c v)

theorem rightAngle_cong {X : Type u} (T : TarskiPlane X) {a b c a' b' c' : X}
    (h : RightAngle T a b c) (hab : T.congruent a b a' b')
    (hbc : T.congruent b c b' c') (hac : T.congruent a c a' c') :
    RightAngle T a' b' c' := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  have d_ab : d a b = d a' b' := (D ..).1 hab
  have d_bc : d b c = d b' c' := (D ..).1 hbc
  have d_ac : d a c = d a' c' := (D ..).1 hac
  by_cases hcb : c = b
  · subst b
    have : c' = b' := T.congruenceIdentity c' b' c ((D ..).2 (by rw [rev c' b', ← d_bc]))
    subst c'
    exact rightAngle_zero_right T a' b'
  obtain ⟨x, hx, hcx, hax⟩ := h
  obtain ⟨x', hx', hcx'⟩ := reflect_exists T c' b'
  have d_cx : d c b = d b x := (D ..).1 hcx
  have d_cx' : d c' b' = d b' x' := (D ..).1 hcx'
  have d_ax : d a c = d a x := (D ..).1 hax
  refine ⟨x', hx', hcx', ?_⟩
  have h5 : d x a = d x' a' :=
    (D ..).1 (T.fiveSegments c c' b b' x x' a a'
      ((D ..).2 (by rw [rev c b, rev c' b', d_bc]))
      ((D ..).2 (by rw [← d_cx, ← d_cx', rev c b, rev c' b', d_bc]))
      ((D ..).2 (by rw [rev c a, rev c' a', d_ac]))
      ((D ..).2 (by rw [rev b a, rev b' a', d_ab]))
      hx hx' hcb)
  exact (D ..).2 (by rw [← d_ac, d_ax, rev a x, h5, rev x' a'])

theorem rightAngle_bet_eq {X : Type u} (T : TarskiPlane X) {a a' b c : X}
    (ha : RightAngle T a b c) (ha' : RightAngle T a' b c) (hbet : T.bet a c a') :
    b = c := by
  obtain ⟨c', hbc, hcc, hac⟩ := ha
  obtain ⟨c'', hbc', hcc', hac'⟩ := ha'
  have eq : c' = c'' := reflect_unique T ⟨hbc, hcc⟩ ⟨hbc', hcc'⟩
  subst c''
  have hcc' : c = c' := rigid_point T hbet hac hac'
  subst c'
  exact (T.betweennessIdentity c b hbc).symm

theorem rightAngle_no_two {X : Type u} (T : TarskiPlane X) {a b c : X}
    (hb : RightAngle T a b c) (hc : RightAngle T a c b) : b = c := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  obtain ⟨a', hba, haa, hca⟩ := rightAngle_symm T hb
  have d_ca : d c a = d c a' := (D ..).1 hca
  have d_aa : d a b = d b a' := (D ..).1 haa
  have ha' : RightAngle T a' c b :=
    rightAngle_cong T hc ((D ..).2 (by rw [rev a c, d_ca, rev c a']))
      (cong_refl T c b) ((D ..).2 (by rw [d_aa, rev b a']))
  exact (rightAngle_bet_eq T hc ha' hba).symm

theorem rightAngle_col_eq {X : Type u} (T : TarskiPlane X) {a b c : X}
    (h : RightAngle T a b c) (col : T.bet a b c ∨ T.bet b c a ∨ T.bet c a b) :
    a = b ∨ c = b := by
  by_cases hab : a = b
  · exact Or.inl hab
  right
  obtain ⟨c', hbc, _, hcc'⟩ := rightAngle_col_left T hab col h
  have : c = c' := T.congruenceIdentity c c' c (cong_symm T hcc')
  subst c'
  exact T.betweennessIdentity c b hbc

theorem rightAngle_perp_col {X : Type u} (T : TarskiPlane X) {a b v c : X}
    (hcv : c ≠ v) (ha : RightAngle T a v c) (hb : RightAngle T b v c) :
    T.bet a b v ∨ T.bet b v a ∨ T.bet v a b := by
  obtain ⟨c', hbc, hcc, hac⟩ := ha
  obtain ⟨c'', hbc', hcc', hbc_eq⟩ := hb
  have eq : c' = c'' := reflect_unique T ⟨hbc, hcc⟩ ⟨hbc', hcc'⟩
  subst c''
  have hne : c ≠ c' := by
    intro hce; subst c'
    exact hcv (T.betweennessIdentity c v hbc)
  exact T.upperDimension a b v c c' hne hac hbc_eq (cong_left_comm T hcc)

theorem rightAngle_hyp_unique_same_leg {X : Type u} (T : TarskiPlane X) {a a' v c : X}
    (ha : RightAngle T a v c) (ha' : RightAngle T a' v c) (hlen : T.congruent a v a' v) :
    T.congruent a c a' c := by
  obtain ⟨L, d, D, rev, zero, surj⟩ := segment_quotient T
  obtain ⟨g, o, ord, _, zl, add⟩ := length_arithmetic T d D rev zero surj (ray_connected T)
  let _ := g; let _ := o; let _ := ord
  have d_len : d a v = d a' v := (D ..).1 hlen
  by_cases hcv : c = v
  · subst c; exact hlen
  have col := rightAngle_perp_col T hcv ha ha'
  obtain ⟨c', hbc, hcc, hac⟩ := ha
  obtain ⟨c'', hbc', hcc', hac'⟩ := ha'
  have eq : c' = c'' := reflect_unique T ⟨hbc, hcc⟩ ⟨hbc', hcc'⟩
  subst c''
  have d_ac : d a c = d a c' := (D ..).1 hac
  rcases col with h | h | h
  · have hsum := add v a' a (bet_symm T h)
    have hz : d a' a = 0 := by
      have : d v a' + d a' a = d v a' := by rw [hsum, rev v a, rev v a', d_len]
      exact add_left_cancel (by simpa only [add_zero] using this)
    have : a' = a := T.congruenceIdentity a' a a ((D ..).2 (hz.trans (zl a).symm))
    subst a'; exact cong_refl T a c
  · have hmid : T.bet a' v a ∧ T.congruent a' v v a := ⟨h, (D ..).2 (by grind)⟩
    have h1 : d a' c = d a c' := (D ..).1 (halfturn_iso T hmid ⟨hbc, hcc⟩)
    exact (D ..).2 (by grind)
  · have hsum := add v a a' h
    have hz : d a a' = 0 := by
      have : d v a + d a a' = d v a := by rw [hsum, rev v a', rev v a, d_len]
      exact add_left_cancel (by simpa only [add_zero] using this)
    have : a = a' := T.congruenceIdentity a a' a ((D ..).2 (hz.trans (zl a).symm))
    subst a'; exact cong_refl T a c

theorem hypotenuse_comm {X : Type u} (T : TarskiPlane X) {a b d : Segment X}
    (h : Hypotenuse T a b d) : Hypotenuse T b a d := by
  obtain ⟨u, v, w, hra, ha, hb, hd⟩ := h
  exact ⟨w, v, u, rightAngle_symm T hra, cong_right_comm T hb, cong_right_comm T ha, cong_right_comm T hd⟩

theorem hypotenuse_zero_left {X : Type u} (T : TarskiPlane X) {a b d : Segment X}
    (ha : a.1 = a.2) (h : Hypotenuse T a b d) : CongruentSegments T d b := by
  obtain ⟨u, v, w, _, h1, h2, hd⟩ := h
  have h1' : T.congruent u v a.1 a.2 := cong_symm T h1
  rw [ha] at h1'
  have huv : u = v := T.congruenceIdentity u v a.2 h1'
  subst v
  exact cong_trans T hd (cong_symm T h2)

theorem hypotenuse_zero_right {X : Type u} (T : TarskiPlane X) {a b d : Segment X}
    (hb : b.1 = b.2) (h : Hypotenuse T a b d) : CongruentSegments T d a :=
  hypotenuse_zero_left T hb (hypotenuse_comm T h)

end RightAngleCalculus

section PerpAndMidpoint

abbrev Col {X : Type u} (T : TarskiPlane X) (a b c : X) : Prop :=
  T.bet a b c ∨ T.bet b c a ∨ T.bet c a b

lemma col_swap23 {X : Type u} (T : TarskiPlane X) {a b c : X} :
    Col T a b c ↔ Col T a c b := by
  constructor <;> rintro (h | h | h)
  · exact Or.inr (Or.inl (bet_symm T h))
  · exact Or.inl (bet_symm T h)
  · exact Or.inr (Or.inr (bet_symm T h))
  · exact Or.inr (Or.inl (bet_symm T h))
  · exact Or.inl (bet_symm T h)
  · exact Or.inr (Or.inr (bet_symm T h))

lemma col_swap12 {X : Type u} (T : TarskiPlane X) {a b c : X} :
    Col T a b c ↔ Col T b a c := by
  constructor <;> rintro (h | h | h)
  · exact Or.inr (Or.inr (bet_symm T h))
  · exact Or.inr (Or.inl (bet_symm T h))
  · exact Or.inl (bet_symm T h)
  · exact Or.inr (Or.inr (bet_symm T h))
  · exact Or.inr (Or.inl (bet_symm T h))
  · exact Or.inl (bet_symm T h)

lemma col_rot {X : Type u} (T : TarskiPlane X) {a b c : X} :
    Col T a b c → Col T b c a := by
  rintro (h | h | h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma col_triv12 {X : Type u} (T : TarskiPlane X) (a b : X) : Col T a a b :=
  Or.inl (bet_refl_left T a b)

lemma col_triv13 {X : Type u} (T : TarskiPlane X) (a b : X) : Col T a b a :=
  Or.inr (Or.inr (bet_refl_left T a b))

lemma col_triv23 {X : Type u} (T : TarskiPlane X) (a b : X) : Col T a b b :=
  Or.inl (bet_refl_right T a b)

lemma col_gen {X : Type u} (T : TarskiPlane X) {p q a b : X}
    (pq : p ≠ q) (ha : Col T p q a) (hb : Col T p q b) : Col T p a b := by
  have pos (h : T.bet p q a) (k : T.bet p q b) : Col T p a b := by
    rcases ray_connected T p q a b pq h k with o | o
    · by_cases eq : q = a
      · exact Or.inl (eq ▸ k)
      exact Or.inl (bet_extend T h o eq)
    · by_cases eq : q = b
      · exact (col_swap23 T).2 (Or.inl (eq ▸ h))
      exact (col_swap23 T).2 (Or.inl (bet_extend T k o eq))
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact pos ha hb
  · exact (col_swap23 T).2 (Or.inl (bet_through T (bet_symm T hb) ha))
  · exact Or.inr (Or.inr (bet_outer T hb ha pq))
  · exact Or.inl (bet_through T (bet_symm T ha) hb)
  · rcases compare_inside T (bet_symm T ha) (bet_symm T hb) with h | h
    · exact Or.inl h
    · exact (col_swap23 T).2 (Or.inl h)
  · exact Or.inr (Or.inr (bet_inner T hb (bet_symm T ha)))
  · exact (col_swap23 T).2 (Or.inr (Or.inr (bet_outer T ha hb pq)))
  · exact (col_swap23 T).2 (Or.inr (Or.inr (bet_inner T ha (bet_symm T hb))))
  · rcases ray_connected T q p a b pq.symm (bet_symm T ha) (bet_symm T hb) with h | h
    · exact Or.inl h
    · exact (col_swap23 T).2 (Or.inl h)

lemma col_trans {X : Type u} (T : TarskiPlane X) {p q a b c : X}
    (pq : p ≠ q) (ha : Col T p q a) (hb : Col T p q b) (hc : Col T p q c) : Col T a b c := by
  by_cases pa : p = a
  · subst a
    by_cases pb : p = b
    · subst b; exact col_triv12 T p c
    have cb : Col T p b c := col_gen T pq hb hc
    exact cb
  have h1 : Col T p a b := col_gen T pq ha hb
  have h2 : Col T p a c := col_gen T pq ha hc
  have h_ap_b : Col T a p b := (col_swap12 T).1 h1
  have h_ap_c : Col T a p c := (col_swap12 T).1 h2
  exact col_gen T (Ne.symm pa) h_ap_b h_ap_c

lemma col_meet {X : Type u} (T : TarskiPlane X) {a b c d x y : X}
    (hnc : ¬ Col T a b c) (hcd : c ≠ d)
    (hxa : Col T a b x) (hxb : Col T c d x)
    (hya : Col T a b y) (hyb : Col T c d y) : x = y := by
  by_contra hxy
  have hab : a ≠ b := by rintro rfl; exact hnc (col_triv12 T a c)
  have hxc : Col T x y c := col_trans T hcd hxb hyb (col_triv13 T c d)
  have hxa' : Col T x y a := col_trans T hab hxa hya (col_triv13 T a b)
  have hxb' : Col T x y b := col_trans T hab hxa hya (col_triv23 T a b)
  exact hnc (col_trans T hxy hxa' hxb' hxc)

lemma le_add_self {L : Type u} (g : AddCancelCommMonoid L) (o : LinearOrder L)
    (ord : @IsOrderedCancelAddMonoid L g.toAddCommMonoid o.toPartialOrder.toPreorder)
    {u v : L} (hv : let _ := g; let _ := o; 0 ≤ v) :
    let _ := g; let _ := o; u ≤ u + v := by
  let _ := g; let _ := o; let _ := ord
  have h : 0 + u ≤ v + u := add_le_add_left hv u
  rwa [zero_add, add_comm v u] at h

lemma krippen_aux {X L : Type u} (T : TarskiPlane X) (d : X → X → L)
    (D : ∀ a b c e : X, T.congruent a b c e ↔ d a b = d c e)
    (rev : ∀ a b : X, d a b = d b a)
    (g : AddCancelCommMonoid L) (o : LinearOrder L)
    (ord : @IsOrderedCancelAddMonoid L g.toAddCommMonoid o.toPartialOrder.toPreorder)
    (nn : let _ := g; let _ := o; ∀ a b : X, 0 ≤ d a b)
    (zl : let _ := g; ∀ a : X, d a a = 0)
    (add : let _ := g; ∀ a b c : X, T.bet a b c → d a b + d b c = d a c)
    {a1 a2 b1 b2 c m1 m2 : X}
    (ha : T.bet a1 c a2) (hb : T.bet b1 c b2)
    (h1 : T.congruent c a1 c b1) (h2 : T.congruent c a2 c b2)
    (hm1 : T.bet a1 m1 b1 ∧ T.congruent a1 m1 m1 b1)
    (hm2 : T.bet a2 m2 b2 ∧ T.congruent a2 m2 m2 b2)
    (hle' : let _ := o; d c a1 ≤ d c a2) :
    T.bet m1 c m2 := by
  let _ := g; let _ := o; let _ := ord
  have dc1 : d c a1 = d c b1 := (D ..).1 h1
  have dc2 : d c a2 = d c b2 := (D ..).1 h2
  have five {p q r t P Q R S : X} (hne : p ≠ q) (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p q = d P Q) (h2 : d q r = d Q R) (h3 : d p t = d P S) (h4 : d q t = d Q S) :
      d r t = d R S :=
    (D ..).1 (T.fiveSegments p P q Q r R t S ((D ..).2 h1) ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h4) hp hP hne)
  have iFive {p q r t P Q R S : X} (hp : T.bet p q r) (hP : T.bet P Q R)
      (h1 : d p r = d P R) (h2 : d q r = d Q R) (h3 : d p t = d P S) (h4 : d r t = d R S) :
      d q t = d Q S :=
    (D ..).1 (inner_five T hp hP ((D ..).2 h1) ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h4))
  by_cases ha1c : a1 = c
  · subst a1
    have hb1c : c = b1 := T.congruenceIdentity c b1 c ((D ..).2 (by rw [← dc1, zl]))
    subst b1
    have hm1c : c = m1 := T.betweennessIdentity c m1 hm1.1
    subst m1
    exact bet_refl_left T c m2
  have ha2c : a2 ≠ c := by
    intro h; subst a2
    have h0 : d c a1 = 0 := le_antisymm (zl c ▸ hle') (nn c a1)
    exact ha1c (T.congruenceIdentity a1 c c ((D ..).2 (by rw [rev a1 c, h0, zl])))
  obtain ⟨A, hA⟩ := reflect_exists T a2 c
  obtain ⟨B, hB⟩ := reflect_exists T b2 c
  obtain ⟨M, hM⟩ := reflect_exists T m2 c
  have hAM : T.bet A M B ∧ T.congruent A M M B := by
    have hAB : d a2 b2 = d A B := (D ..).1 (halfturn_iso T hA hB)
    have hAM' : d a2 m2 = d A M := (D ..).1 (halfturn_iso T hA hM)
    have hMB' : d m2 b2 = d M B := (D ..).1 (halfturn_iso T hM hB)
    exact ⟨congr_bet T hm2.1 ((D ..).2 hAM') ((D ..).2 hMB') ((D ..).2 hAB),
           (D ..).2 (by rw [← hAM', (D ..).1 hm2.2, hMB'])⟩
  have dA : d c A = d c a2 := by rw [← (D ..).1 hA.2, rev a2 c]
  have dB : d c B = d c b2 := by rw [← (D ..).1 hB.2, rev b2 c]
  have hABeq : d c A = d c B := by rw [dA, dc2, ← dB]
  have bet_c_a1_A : T.bet c a1 A := by
    rcases ray_connected T a2 c a1 A ha2c (bet_symm T ha) hA.1 with h | h
    · exact h
    · have hsum := add c A a1 h
      have hge : d c A ≤ d c a1 := hsum ▸ le_add_self g o ord (nn A a1)
      have heq : d c a1 = d c A := le_antisymm (dA.symm ▸ hle') hge
      rw [← heq] at hsum
      have hz : d A a1 = 0 := add_left_cancel (by rw [hsum, add_zero])
      have hAa1 : A = a1 := T.congruenceIdentity A a1 c ((D ..).2 (hz.trans (zl c).symm))
      exact hAa1 ▸ bet_refl_right T c A
  have hb2c : b2 ≠ c := by
    intro h; subst b2
    exact ha2c (T.congruenceIdentity a2 c c ((D ..).2 (by rw [rev a2 c, dc2, zl])))
  have bet_c_b1_B : T.bet c b1 B := by
    rcases ray_connected T b2 c b1 B hb2c (bet_symm T hb) hB.1 with h | h
    · exact h
    · have hsum := add c B b1 h
      have hge : d c B ≤ d c b1 := hsum ▸ le_add_self g o ord (nn B b1)
      have heq : d c b1 = d c B := le_antisymm (by rw [← dc1, dB, ← dc2]; exact hle') hge
      rw [← heq] at hsum
      have hz : d B b1 = 0 := add_left_cancel (by rw [hsum, add_zero])
      have hBb1 : B = b1 := T.congruenceIdentity B b1 c ((D ..).2 (hz.trans (zl c).symm))
      exact hBb1 ▸ bet_refl_right T c B
  have da1A : d a1 A = d b1 B := by
    have s1 := add c a1 A bet_c_a1_A
    have s2 := add c b1 B bet_c_b1_B
    rw [← dc1, ← hABeq] at s2
    exact add_left_cancel (s1.trans s2.symm)
  by_cases ha1A : a1 = A
  · subst a1
    have hb1B : b1 = B := T.congruenceIdentity b1 B c ((D ..).2 (by rw [← da1A, zl A, zl c]))
    subst b1
    have hm1M : m1 = M := mid_unique T hm1 hAM
    subst m1
    exact bet_symm T hM.1
  by_cases hcol : Col T c A B
  · have sameAB (hAB' : A = B) : T.bet m1 c m2 := by
      subst B
      have ha1b1 : a1 = b1 := by
        rcases compare_inside T (bet_symm T bet_c_a1_A) (bet_symm T bet_c_b1_B) with k | k
        · have s1 := add A a1 b1 k
          have : d A a1 = d A b1 := by rw [rev A a1, da1A, rev b1 A]
          rw [← this] at s1
          exact T.congruenceIdentity a1 b1 c ((D ..).2 ((add_left_cancel (s1.trans (add_zero _).symm)).trans (zl c).symm))
        · have s1 := add A b1 a1 k
          have : d A b1 = d A a1 := by rw [rev A b1, ← da1A, rev a1 A]
          rw [← this] at s1
          exact (T.congruenceIdentity b1 a1 c ((D ..).2 ((add_left_cancel (s1.trans (add_zero _).symm)).trans (zl c).symm))).symm
      subst b1
      have hm1a : a1 = m1 := T.betweennessIdentity a1 m1 hm1.1
      subst m1
      have hMA : A = M := T.betweennessIdentity A M hAM.1
      subst M
      exact bet_backwards T (bet_symm T bet_c_a1_A) (bet_symm T hM.1)
    rcases hcol with h | h | h
    · have s := add c A B h
      have hz : d A B = 0 := add_left_cancel (by rw [s, ← hABeq, add_zero])
      exact sameAB (T.congruenceIdentity A B c ((D ..).2 (hz.trans (zl c).symm)))
    · have s := add A B c h
      have hz : d A B = 0 := add_right_cancel (by rw [s, rev A c, hABeq, rev c B, zero_add])
      exact sameAB (T.congruenceIdentity A B c ((D ..).2 (hz.trans (zl c).symm)))
    · have hcM : c = M := mid_unique T ⟨bet_symm T h, (D ..).2 (by rw [rev A c, hABeq])⟩ hAM
      subst M
      have hcm1 : c = m1 := by
        have ha1cB : T.bet a1 c B := bet_backwards T (bet_symm T bet_c_a1_A) (bet_symm T h)
        have hba : T.bet a1 c b1 := bet_symm T (bet_backwards T (bet_symm T bet_c_b1_B) (bet_symm T ha1cB))
        exact mid_unique T ⟨hba, (D ..).2 (by rw [rev a1 c, dc1])⟩ hm1
      subst m1
      exact bet_refl_left T c m2
  have hABne : A ≠ B := by rintro rfl; exact hcol (col_triv23 T c A)
  have hb1B_ne : b1 ≠ B := by intro he; subst b1; exact ha1A (T.congruenceIdentity a1 A c ((D ..).2 (by rw [da1A, zl B, zl c])))
  have hdiag : d A b1 = d B a1 :=
    five (Ne.symm ha1c) bet_c_a1_A bet_c_b1_B dc1 da1A dc1.symm (rev a1 b1)
  obtain ⟨R, hR1, hR2⟩ := T.innerPasch A B c a1 b1 (bet_symm T bet_c_a1_A) (bet_symm T bet_c_b1_B)
  obtain ⟨R', k, _, hi⟩ := split_segment T hR2 ((D ..).2 (show d b1 A = d a1 B by rw [rev b1 A, hdiag, rev B a1]))
  have dhi : d R A = d R' B := (D ..).1 hi
  have dRa1 : d R a1 = d R' b1 :=
    iFive hR2 k (by rw [rev b1 A, hdiag, rev B a1]) dhi (rev b1 a1) (by rw [rev A a1, da1A, rev b1 B])
  have dRB : d R B = d R' A :=
    iFive hR2 k (by rw [rev b1 A, hdiag, rev B a1]) dhi (by rw [← da1A, rev a1 A]) (rev A B)
  have hR' : T.bet b1 R' A :=
    congr_bet T hR1 ((D ..).2 (by rw [rev a1 R, dRa1, rev R' b1])) ((D ..).2 dRB)
      ((D ..).2 (by rw [rev a1 B, ← hdiag, rev A b1]))
  have hR_eq : R = R' := by
    apply col_meet T (a := a1) (b := B) (c := b1) (d := A) ?_ ?_
      (Or.inr (Or.inl (bet_symm T hR1))) (Or.inr (Or.inl (bet_symm T hR2)))
      (Or.inr (Or.inl (bet_symm T k))) (Or.inr (Or.inl (bet_symm T hR')))
    · intro h
      have hcB : Col T c a1 B :=
        col_trans T hb1B_ne (Or.inr (Or.inr bet_c_b1_B)) ((col_swap12 T).1 (col_rot T h)) (col_triv23 T b1 B)
      exact hcol (col_trans T (Ne.symm ha1c) (col_triv13 T c a1) (Or.inl bet_c_a1_A) hcB)
    · intro he; subst A
      exact hcol ((col_swap23 T).1 (Or.inr (Or.inl (bet_symm T bet_c_b1_B))))
  subst R'
  obtain ⟨Z1, hZ1, hZ2⟩ := T.innerPasch c b1 A a1 R bet_c_a1_A hR2
  have dZ1 : d Z1 a1 = d Z1 b1 := iFive hZ2 hZ2 rfl rfl dRa1 dc1
  have hZ1m1 : Z1 = m1 := mid_unique T ⟨hZ1, (D ..).2 (by rw [rev a1 Z1, dZ1])⟩ hm1
  subst Z1
  obtain ⟨S, hS1, hS2⟩ := T.innerPasch A c B M b1 hAM.1 bet_c_b1_B
  have hRM : Col T c R M :=
    T.upperDimension c R M A B hABne ((D ..).2 hABeq) ((D ..).2 dhi) ((D ..).2 (by rw [rev M A, (D ..).1 hAM.2]))
  have hSR : S = R := by
    have hb1c_ne : b1 ≠ c := by
      intro he; subst b1
      exact ha1c (T.congruenceIdentity a1 c c ((D ..).2 (by rw [rev a1 c, dc1, zl])))
    have hMB_ne : M ≠ B := by
      intro he; subst M
      have hAB0 : d A B = 0 := by rw [(D ..).1 hAM.2, zl]
      exact hABne (T.congruenceIdentity A B c ((D ..).2 (hAB0.trans (zl c).symm)))
    apply col_meet T (a := c) (b := M) (c := b1) (d := A) ?_ ?_
      (Or.inr (Or.inl hS1)) (Or.inr (Or.inl (bet_symm T hS2))) ((col_swap23 T).1 hRM) (Or.inr (Or.inl (bet_symm T hR2)))
    · intro h
      have hcMB : Col T c M B :=
        col_trans T hb1c_ne (col_triv23 T b1 c) (col_rot T (col_rot T h)) (Or.inr (Or.inr (bet_symm T bet_c_b1_B)))
      have hMBc : Col T M B c := col_rot T hcMB
      have hMBA : Col T M B A := col_rot T (Or.inl hAM.1)
      exact hcol (col_trans T hMB_ne hMBc hMBA (col_triv23 T M B))
    · intro he; subst A
      exact hcol ((col_swap23 T).1 (Or.inr (Or.inl (bet_symm T bet_c_b1_B))))
  subst S
  have hc_m1_M : T.bet c m1 M := bet_through T (bet_symm T hZ2) (bet_symm T hS1)
  exact bet_backwards T (bet_symm T hc_m1_M) (bet_symm T hM.1)

theorem krippen_lemma {X : Type u} (T : TarskiPlane X) {a1 a2 b1 b2 c m1 m2 : X}
    (ha : T.bet a1 c a2) (hb : T.bet b1 c b2)
    (h1 : T.congruent c a1 c b1) (h2 : T.congruent c a2 c b2)
    (hm1 : T.bet a1 m1 b1 ∧ T.congruent a1 m1 m1 b1)
    (hm2 : T.bet a2 m2 b2 ∧ T.congruent a2 m2 m2 b2) :
    T.bet m1 c m2 := by
  obtain ⟨L, d, D, rev, zero, surj⟩ := segment_quotient T
  obtain ⟨g, o, ord, nn, zl, add⟩ := length_arithmetic T d D rev zero surj (ray_connected T)
  let _ := g; let _ := o; let _ := ord
  rcases le_total (d c a1) (d c a2) with hle | hge
  · exact krippen_aux T d D rev g o ord nn zl add ha hb h1 h2 hm1 hm2 hle
  · exact bet_symm T (krippen_aux T d D rev g o ord nn zl add (bet_symm T ha) (bet_symm T hb) h2 h1 hm2 hm1 hge)

theorem exists_perp_foot {X : Type u} (T : TarskiPlane X) {a b c : X}
    (hnc : ¬ (T.bet a b c ∨ T.bet b c a ∨ T.bet c a b)) :
    ∃ x : X, (T.bet a b x ∨ T.bet b x a ∨ T.bet x a b) ∧
      RightAngle T a x c ∧ RightAngle T b x c := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  have hab : a ≠ b := by rintro rfl; exact hnc (col_triv12 T a c)
  have hac_ne : a ≠ c := by rintro rfl; exact hnc (col_triv13 T a b)
  obtain ⟨Y, hYbet, hYcong⟩ := T.segmentConstruction b a a c
  have haY : a ≠ Y := by
    intro he; subst Y
    exact hac_ne (T.congruenceIdentity a c a (cong_symm T hYcong))
  obtain ⟨P, hP'⟩ := isosceles_mid T hYcong
  have hP : T.bet c P Y ∧ T.congruent c P P Y := revmid T hP'
  have hPY : P ≠ Y := by
    intro he; subst P
    have hcY : c = Y := T.congruenceIdentity c Y Y hP.2
    subst c
    exact hnc (Or.inr (Or.inr (bet_symm T hYbet)))
  have hra_aPY : RightAngle T a P Y :=
    ⟨c, bet_symm T hP.1, cong_comm T (cong_symm T hP.2), hYcong⟩
  obtain ⟨Z, hZbet, hZcong⟩ := T.segmentConstruction a Y Y P
  have hZY : Z ≠ Y := by
    intro he; subst Z
    exact hPY (T.congruenceIdentity P Y Y ((D ..).2 (by rw [rev P Y, ← (D ..).1 hZcong])))
  obtain ⟨Q, hQbet, hQcong⟩ := T.segmentConstruction P Y Y a
  have hQY : Q ≠ Y := by
    intro he; subst Q
    exact haY (T.congruenceIdentity a Y Y ((D ..).2 (by rw [rev a Y, ← (D ..).1 hQcong])))
  obtain ⟨Q', hQ'⟩ := reflect_exists T Q Z
  obtain ⟨C', hC'bet, hC'cong⟩ := T.segmentConstruction Q' Y Y c
  obtain ⟨X, hX'⟩ := isosceles_mid T hC'cong
  have hX : T.bet c X C' ∧ T.congruent c X X C' := revmid T hX'
  have hYQ_Ya : d Y Q = d Y a := (D ..).1 hQcong
  have hZQ_Pa : T.congruent Z Q P a :=
    T.fiveSegments a Q Y Y Z P Q a
      ((D ..).2 (by rw [rev a Y, ← hYQ_Ya, rev Y Q]))
      hZcong
      (T.congruenceReversal a Q)
      hQcong
      hZbet (bet_symm T hQbet) haY
  have hra_QZY : RightAngle T Q Z Y :=
    rightAngle_cong T hra_aPY
      ((D ..).2 (by rw [rev a P, ← (D ..).1 hZQ_Pa, rev Z Q]))
      ((D ..).2 (by rw [rev P Y, ← (D ..).1 hZcong, rev Y Z]))
      ((D ..).2 (by rw [rev a Y, ← hYQ_Ya, rev Y Q]))
  have hra_YZQ : RightAngle T Y Z Q := rightAngle_symm T hra_QZY
  obtain ⟨Q'', hQ''b, hQ''c, hQ''e⟩ := hra_YZQ
  have hQ'eq : Q' = Q'' := reflect_unique T hQ' ⟨hQ''b, hQ''c⟩
  subst Q''
  have hQYc : T.bet Q Y c := bet_symm T (bet_extend T hP.1 hQbet hPY)
  have hZYX : T.bet Z Y X := krippen_lemma T hQYc hC'bet hQ''e (cong_symm T hC'cong) hQ' hX
  have habY : Col T a b Y := Or.inr (Or.inr (bet_symm T hYbet))
  have haYZ : Col T a Y Z := Or.inl hZbet
  have habZ : Col T a b Z :=
    col_trans T haY (col_triv13 T a Y) (Or.inr (Or.inr hYbet)) haYZ
  have hZY_a : Col T Z Y a := col_trans T hab habZ habY (col_triv13 T a b)
  have hZY_b : Col T Z Y b := col_trans T hab habZ habY (col_triv23 T a b)
  have hXcol : Col T a b X := col_trans T hZY hZY_a hZY_b (Or.inl hZYX)
  have hZcC' : T.congruent Z c Z C' := by
    have h5 := T.fiveSegments Q Q' Y Y c C' Z Z
      ((D ..).2 (by rw [rev Q Y, (D ..).1 hQ''e, rev Y Q']))
      (cong_symm T hC'cong)
      ((D ..).2 (by rw [(D ..).1 hQ'.2, rev Z Q']))
      (cong_refl T Y Z)
      hQYc hC'bet hQY
    exact cong_comm T h5
  have hac' : T.congruent a c a C' := bisector_col T hZY hZY_a hZcC' (cong_symm T hC'cong)
  have hbc' : T.congruent b c b C' := bisector_col T hZY hZY_b hZcC' (cong_symm T hC'cong)
  exact ⟨X, hXcol, ⟨C', hX.1, hX.2, hac'⟩, ⟨C', hX.1, hX.2, hbc'⟩⟩

theorem perp_foot_unique {X : Type u} (T : TarskiPlane X) {a b c x y : X}
    (hnc : ¬ (T.bet a b c ∨ T.bet b c a ∨ T.bet c a b))
    (hx : T.bet a b x ∨ T.bet b x a ∨ T.bet x a b)
    (hy : T.bet a b y ∨ T.bet b y a ∨ T.bet y a b)
    (hxa : RightAngle T a x c) (hxb : RightAngle T b x c)
    (hya : RightAngle T a y c) (hyb : RightAngle T b y c) :
    x = y := by
  have hab : a ≠ b := by rintro rfl; exact hnc (col_triv12 T a c)
  have hyx : RightAngle T y x c := by
    by_cases hax : a = x
    · have hbx : b ≠ x := fun h => hab (hax.trans h.symm)
      exact rightAngle_col_left T hbx (col_trans T hab (col_triv23 T a b) hx hy) hxb
    · exact rightAngle_col_left T hax (col_trans T hab (col_triv13 T a b) hx hy) hxa
  have hxy : RightAngle T x y c := by
    by_cases hay : a = y
    · have hby : b ≠ y := fun h => hab (hay.trans h.symm)
      exact rightAngle_col_left T hby (col_trans T hab (col_triv23 T a b) hy hx) hyb
    · exact rightAngle_col_left T hay (col_trans T hab (col_triv13 T a b) hy hx) hya
  exact rightAngle_no_two T (rightAngle_symm T hyx) (rightAngle_symm T hxy)

lemma exists_off_line {X : Type u} (T : TarskiPlane X) {a b : X} (hab : a ≠ b) :
    ∃ c : X, ¬ Col T a b c := by
  obtain ⟨u, v, w, hnd⟩ := T.lowerDimension
  by_cases hu : ¬ Col T a b u
  · exact ⟨u, hu⟩
  by_cases hv : ¬ Col T a b v
  · exact ⟨v, hv⟩
  by_cases hw : ¬ Col T a b w
  · exact ⟨w, hw⟩
  push Not at hu hv hw
  exact (hnd (col_trans T hab hu hv hw)).elim

theorem exists_perp_at_off {X : Type u} (T : TarskiPlane X) {a b c : X}
    (hnc : ¬ Col T a b c) :
    ∃ p t : X, p ≠ a ∧ RightAngle T b a p ∧ Col T a b t ∧ T.bet c t p := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  have hab : a ≠ b := by rintro rfl; exact hnc (col_triv12 T a c)
  obtain ⟨x, hxcol, hxa, hxb⟩ := exists_perp_foot T hnc
  by_cases hxa_eq : x = a
  · subst x
    obtain ⟨p, hp⟩ := reflect_exists T c a
    have hpa : p ≠ a := by
      intro he; subst p
      have hca : c = a := T.congruenceIdentity c a a hp.2
      subst c; exact hnc (col_triv13 T a b)
    have hra : RightAngle T b a p := rightAngle_reflect T hxb hp.1 hp.2
    exact ⟨p, a, hpa, hra, col_triv13 T a b, hp.1⟩
  obtain ⟨c', hc'b, hc'c, hac'⟩ := hxa
  obtain ⟨c'', hc''⟩ := reflect_exists T c a
  have hcc'_eq : T.congruent a c' a c'' :=
    (D ..).2 (by rw [← (D ..).1 hac', rev a c, (D ..).1 hc''.2])
  obtain ⟨p, hp⟩ := isosceles_mid T hcc'_eq
  have hc'x_ne : c ≠ x := by
    intro he; subst c; exact hnc hxcol
  have hpa : p ≠ a := by
    intro he; subst p
    have hc'c_eq : c' = c := reflect_unique T (revmid T hp) (revmid T hc'')
    subst c'
    exact hc'x_ne (T.betweennessIdentity c x hc'b)
  have hra_xap : RightAngle T x a p := by
    obtain ⟨p', hp'⟩ := reflect_exists T p a
    obtain ⟨w, hw⟩ := reflect_exists T c' a
    have hmw : T.bet w p' c ∧ T.congruent w p' p' c := by
      have h1 : d c' c'' = d w c := (D ..).1 (halfturn_iso T hw (revmid T hc''))
      have h2 : d c' p = d w p' := (D ..).1 (halfturn_iso T hw hp')
      have h3 : d p c'' = d p' c := (D ..).1 (halfturn_iso T hp' (revmid T hc''))
      exact ⟨congr_bet T hp.1 ((D ..).2 h2) ((D ..).2 h3) ((D ..).2 h1),
             (D ..).2 (by rw [← h2, (D ..).1 hp.2, h3])⟩
    have hc''w : T.congruent c c'' c' w :=
      segment_add T hc''.1 hw.1
        ((D ..).2 (by rw [rev c a, (D ..).1 hac', rev a c']))
        ((D ..).2 (by rw [← (D ..).1 hc''.2, rev c a, (D ..).1 hac', rev a c', (D ..).1 hw.2]))
    have hc'c''_wc : T.congruent c' c'' w c := halfturn_iso T hw (revmid T hc'')
    have hxc''_xw : T.congruent x c'' x w :=
      inner_five T hc'b (bet_symm T hc'b)
        ((D ..).2 (rev c c'))
        ((D ..).2 (by rw [← (D ..).1 hc'c, rev c x]))
        hc''w
        ((D ..).2 (by rw [(D ..).1 hc'c''_wc, rev w c]))
    have hpc''_p'c : T.congruent p c'' p' c := halfturn_iso T hp' (revmid T hc'')
    have h1 : d p c'' = d p' w := by rw [(D ..).1 hpc''_p'c, ← (D ..).1 hmw.2, rev w p']
    have h2 : d c' c'' = d c w := by rw [(D ..).1 hc'c''_wc, rev w c]
    have hp_x : T.congruent p x p' x :=
      inner_five T hp.1 (bet_symm T hmw.1)
        ((D ..).2 h2)
        ((D ..).2 h1)
        ((D ..).2 (by rw [rev c' x, ← (D ..).1 hc'c]))
        ((D ..).2 (by rw [rev c'' x, (D ..).1 hxc''_xw, rev x w]))
    exact ⟨p', hp'.1, hp'.2, cong_comm T hp_x⟩
  have hra_bap : RightAngle T b a p :=
    rightAngle_col_left T hxa_eq (col_trans T hab hxcol (col_triv13 T a b) (col_triv23 T a b)) hra_xap
  obtain ⟨u, hu1, hu2⟩ := T.innerPasch c c' c'' a p hc''.1 hp.1
  obtain ⟨t, ht1, ht2⟩ := T.innerPasch a c c' u x hu1 hc'b
  have hctp : T.bet c t p := bet_symm T (bet_inside T hu2 ht1)
  have htcol : Col T a b t :=
    col_trans T hxa_eq (col_triv23 T x a)
      (col_trans T hab hxcol (col_triv13 T a b) (col_triv23 T a b))
      (Or.inr (Or.inl (bet_symm T ht2)))
  exact ⟨p, t, hpa, hra_bap, htcol, hctp⟩

theorem exists_perp_at {X : Type u} (T : TarskiPlane X) {a b : X} (hab : a ≠ b) (c : X) :
    ∃ p t : X, p ≠ a ∧ RightAngle T b a p ∧
      (T.bet a b t ∨ T.bet b t a ∨ T.bet t a b) ∧ T.bet c t p := by
  by_cases hnc : Col T a b c
  · obtain ⟨c0, hc0⟩ := exists_off_line T hab
    obtain ⟨p, _, hpa, hra, _, _⟩ := exists_perp_at_off T hc0
    exact ⟨p, c, hpa, hra, hnc, bet_refl_left T c p⟩
  · exact exists_perp_at_off T hnc

lemma per_cong {X : Type u} (T : TarskiPlane X) {a b p r x : X}
    (hab : a ≠ b) (hap : a ≠ p)
    (hp : RightAngle T b a p) (hr : RightAngle T a b r)
    (hlen : T.congruent a p b r) (hx : Col T a b x) (hpxr : T.bet p x r) :
    T.congruent a r p b := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  have hbr : b ≠ r := by
    intro he; subst r
    exact hap (T.congruenceIdentity a p b hlen)
  have hnp : ¬ Col T a b p := by
    intro hc
    rcases rightAngle_col_eq T hp ((col_swap12 T).1 hc) with h | h
    · exact hab h.symm
    · exact hap h.symm
  have hnr : ¬ Col T a b r := by
    intro hc
    rcases rightAngle_col_eq T hr hc with h | h
    · exact hab h
    · exact hbr h.symm
  have hxa : x ≠ a := by
    intro he; subst x
    have h_pab : RightAngle T p a b := rightAngle_symm T hp
    have h_rab : RightAngle T r a b := rightAngle_col_left T hap.symm (Or.inl hpxr) h_pab
    exact hab (rightAngle_no_two T h_rab (rightAngle_symm T hr))
  obtain ⟨p', hp'⟩ := reflect_exists T p a
  obtain ⟨r', hr'b, hr'c⟩ := T.segmentConstruction p' x x r
  obtain ⟨M, hM'⟩ := isosceles_mid T hr'c
  have hM : T.bet r M r' ∧ T.congruent r M M r' := revmid T hM'
  have hxa_p : RightAngle T x a p :=
    rightAngle_col_left T hab.symm ((col_swap12 T).1 hx) hp
  have hxp_xp' : T.congruent x p x p' := by
    obtain ⟨p'', hp''b, hp''c, hp''e⟩ := hxa_p
    have : p' = p'' := reflect_unique T hp' ⟨hp''b, hp''c⟩
    subst p''
    exact hp''e
  have haxM : T.bet a x M :=
    krippen_lemma T hpxr hr'b hxp_xp' (cong_symm T hr'c) hp' hM
  have hMcol : Col T a b M :=
    col_trans T hxa (col_triv23 T x a)
      (col_trans T hab hx (col_triv13 T a b) (col_triv23 T a b))
      (Or.inr (Or.inr (bet_symm T haxM)))
  have hxr_ne : x ≠ r := by
    intro he; subst x; exact hnr hx
  have hpx_ne : p ≠ x := by
    intro he; subst x; exact hnp hx
  have hMb : M = b := by
    have hxr_M : RightAngle T x M r := ⟨r', hM.1, hM.2, cong_symm T hr'c⟩
    have hMx_ne : M ≠ x := by
      intro he; subst M
      have hpp'_ne : p ≠ p' := by
        intro he; subst p'
        exact hap (T.betweennessIdentity p a hp'.1).symm
      have hxr'_ne : x ≠ r' := by
        intro he; subst r'
        exact hxr_ne (T.congruenceIdentity x r x (cong_symm T hr'c))
      have hxp'r : Col T x r p' :=
        col_trans T hxr'_ne (col_triv13 T x r') (Or.inr (Or.inr hM.1)) (Or.inr (Or.inr hr'b))
      have hpxp' : Col T p p' x :=
        col_trans T hxr_ne (Or.inr (Or.inr hpxr)) hxp'r (col_triv13 T x r)
      have haxp : Col T x p a :=
        col_trans T hpp'_ne hpxp' (col_triv13 T p p') (Or.inr (Or.inl (bet_symm T hp'.1)))
      exact hnp (col_trans T hxa (col_triv23 T x a)
        (col_trans T hab hx (col_triv13 T a b) (col_triv23 T a b))
        ((col_swap23 T).1 haxp))
    have haMr : RightAngle T a M r :=
      rightAngle_col_left T hMx_ne.symm
        (col_trans T hxa (col_triv13 T x a) (Or.inr (Or.inr (bet_symm T haxM))) (col_triv23 T x a)) hxr_M
    have hbMr : RightAngle T b M r :=
      rightAngle_col_left T hMx_ne.symm
        (col_trans T hxa (col_triv13 T x a) (Or.inr (Or.inr (bet_symm T haxM)))
          (col_trans T hab hx (col_triv13 T a b) (col_triv23 T a b))) hxr_M
    exact perp_foot_unique T hnr hMcol (col_triv23 T a b) haMr hbMr hr (rightAngle_zero_left T b r)
  subst M
  have hrp'_r'p : T.congruent r p' r' p :=
    T.fiveSegments p p' x x r r' p' p
      ((D ..).2 (by rw [rev p x, (D ..).1 hxp_xp', rev x p']))
      (cong_symm T hr'c)
      (T.congruenceReversal p p')
      (cong_symm T hxp_xp')
      hpxr hr'b hpx_ne
  have har_pb : T.congruent a r p b := by
    have h1' : d p' a = d r' b := by rw [rev p' a, ← (D ..).1 hp'.2, rev p a, (D ..).1 hlen, rev b r, (D ..).1 hM.2, rev b r']
    have h2' : d a p = d b r := (D ..).1 hlen
    have h5 := inner_five T (bet_symm T hp'.1) (bet_symm T hM.1)
      (segment_add T (bet_symm T hp'.1) (bet_symm T hM.1) ((D ..).2 h1') ((D ..).2 h2'))
      ((D ..).2 h2')
      ((D ..).2 (by rw [rev p' r, (D ..).1 hrp'_r'p]))
      ((D ..).2 (rev p r))
    exact cong_right_comm T h5
  exact har_pb

lemma parallelogram_mid {X : Type u} (T : TarskiPlane X) {a b p r x : X}
    (hnp : ¬ Col T a b p) (h1 : T.congruent a p b r) (h2 : T.congruent a r p b)
    (hx : Col T a b x) (hpxr : T.bet p x r) :
    T.bet a x b ∧ T.congruent a x x b := by
  obtain ⟨L, d, D, rev, zero, surj⟩ := segment_quotient T
  obtain ⟨g, o, _, _, zl, add⟩ := length_arithmetic T d D rev zero surj (ray_connected T)
  let _ := g; let _ := o
  have hab : a ≠ b := by rintro rfl; exact hnp (col_triv12 T a p)
  have hpr : p ≠ r := by
    intro he; subst r
    have hx_eq : p = x := T.betweennessIdentity p x hpxr
    subst x; exact hnp hx
  have d1 : d a p = d b r := (D ..).1 h1
  have d2 : d a r = d p b := (D ..).1 h2
  have build : ∃ x' : X, Col T a b x' ∧ d a x = d b x' ∧ d x p = d x' r ∧ d x r = d x' p := by
    rcases hx with h | h | h
    · obtain ⟨x', hx', l2⟩ := T.segmentConstruction b a b x
      have l1 : d a x = d b x' :=
        (D ..).1 (segment_add T h hx' (T.congruenceReversal a b) (cong_symm T l2))
      have hp' : d x p = d x' r :=
        (D ..).1 (T.fiveSegments a b b a x x' p r (T.congruenceReversal a b) (cong_symm T l2)
          ((D ..).2 d1) ((D ..).2 (by rw [rev b p, ← d2, rev a r])) h hx' hab)
      have hr' : d x r = d x' p :=
        (D ..).1 (T.fiveSegments a b b a x x' r p (T.congruenceReversal a b) (cong_symm T l2)
          ((D ..).2 (by rw [d2, rev p b])) ((D ..).2 (by rw [← d1, rev a p])) h hx' hab)
      exact ⟨x', Or.inr (Or.inr (bet_symm T hx')), l1, hp', hr'⟩
    · obtain ⟨x', hx', l1, l2⟩ := split_segment T (bet_symm T h) (T.congruenceReversal a b)
      have hp' : d x p = d x' r :=
        (D ..).1 (inner_five T (bet_symm T h) hx' (T.congruenceReversal a b) l2
          ((D ..).2 d1) ((D ..).2 (by rw [rev b p, ← d2, rev a r])))
      have hr' : d x r = d x' p :=
        (D ..).1 (inner_five T (bet_symm T h) hx' (T.congruenceReversal a b) l2
          ((D ..).2 (by rw [d2, rev p b])) ((D ..).2 (by rw [← d1, rev a p])))
      exact ⟨x', Or.inr (Or.inl hx'), (D ..).1 l1, hp', hr'⟩
    · obtain ⟨x', hx', l1⟩ := T.segmentConstruction a b a x
      have l2 : d b x = d a x' :=
        (D ..).1 (segment_add T (bet_symm T h) hx' (T.congruenceReversal b a) (cong_symm T l1))
      have hp' : d x p = d x' r :=
        (D ..).1 (T.fiveSegments b a a b x x' p r (T.congruenceReversal b a) (cong_symm T l1)
          ((D ..).2 (by rw [rev b p, ← d2, rev a r])) ((D ..).2 d1) (bet_symm T h) hx' hab.symm)
      have hr' : d x r = d x' p :=
        (D ..).1 (T.fiveSegments b a a b x x' r p (T.congruenceReversal b a) (cong_symm T l1)
          ((D ..).2 (by rw [← d1, rev a p])) ((D ..).2 (by rw [d2, rev p b])) (bet_symm T h) hx' hab.symm)
      exact ⟨x', Or.inl hx', (D ..).1 (cong_symm T l1), hp', hr'⟩
  obtain ⟨x', hx'col, l1, hp', hr'⟩ := build
  have hrx'p : T.bet r x' p :=
    congr_bet T hpxr ((D ..).2 (by rw [rev p x, hp', rev x' r])) ((D ..).2 hr') (T.congruenceReversal p r)
  have hxx' : x = x' :=
    col_meet T hnp hpr hx (Or.inr (Or.inl (bet_symm T hpxr))) hx'col (Or.inr (Or.inl hrx'p))
  subst x'
  rcases hx with h | h | h
  · have hsum := add a b x h
    have hz : d a b = 0 := by
      have : d a b + d b x = 0 + d b x := by rw [hsum, l1, zero_add]
      exact add_right_cancel this
    exact (hab (T.congruenceIdentity a b a ((D ..).2 (hz.trans (zl a).symm)))).elim
  · exact ⟨bet_symm T h, (D ..).2 (by rw [l1, rev b x])⟩
  · have hsum := add b a x (bet_symm T h)
    have hz : d b a = 0 := by
      have : d b a + d a x = 0 + d a x := by rw [hsum, ← l1, zero_add]
      exact add_right_cancel this
    exact (hab (T.congruenceIdentity b a a ((D ..).2 (hz.trans (zl a).symm))).symm).elim

theorem exists_midpoint {X : Type u} (T : TarskiPlane X) (a b : X) :
    ∃ m : X, T.bet a m b ∧ T.congruent a m m b := by
  by_cases hab : a = b
  · subst b; exact ⟨a, bet_refl_right T a a, cong_refl T a a⟩
  obtain ⟨L, d, D, rev, zero, surj⟩ := segment_quotient T
  obtain ⟨g, o, ord, nn, zl, add⟩ := length_arithmetic T d D rev zero surj (ray_connected T)
  let _ := g; let _ := o; let _ := ord
  obtain ⟨q, _, hqb, hqra, _, _⟩ := exists_perp_at T (Ne.symm hab) a
  obtain ⟨p, t, hpa, hpra, htcol, hqtp⟩ := exists_perp_at T hab q
  have aux {a b p q t : X} (hab : a ≠ b) (hpa : p ≠ a) (hqb : q ≠ b)
      (hpra : RightAngle T b a p) (hqra : RightAngle T a b q)
      (htcol : Col T a b t) (hqtp : T.bet q t p) (hle : d a p ≤ d b q) :
      ∃ m : X, T.bet a m b ∧ T.congruent a m m b := by
    have hnp : ¬ Col T a b p := by
      intro hc
      rcases rightAngle_col_eq T hpra ((col_swap12 T).1 hc) with h | h
      · exact hab h.symm
      · exact hpa h
    obtain ⟨s, hs, hbs⟩ := ne_grow T q b
    obtain ⟨r, hsr, hlr⟩ := T.segmentConstruction s b a p
    have hbrq : T.bet b r q := by
      rcases ray_connected T s b r q hbs.symm hsr (bet_symm T hs) with h | h
      · exact h
      · have hsum := add b q r h
        have hge : d b q ≤ d b r := hsum ▸ le_add_self g o ord (nn q r)
        have heq : d b r = d b q := le_antisymm ((D ..).1 hlr ▸ hle) hge
        rw [heq] at hsum
        have hz : d q r = 0 := add_left_cancel (by rw [hsum, add_zero])
        have hqr : q = r := T.congruenceIdentity q r b ((D ..).2 (hz.trans (zl b).symm))
        exact hqr ▸ bet_refl_right T b q
    obtain ⟨x, htxb, hrxp⟩ := T.innerPasch p b q t r (bet_symm T hqtp) hbrq
    have hxcol : Col T a b x := by
      by_cases htb : t = b
      · subst t
        have hxb : x = b := (T.betweennessIdentity b x htxb).symm
        subst x; exact col_triv23 T a b
      exact col_trans T htb
        (col_trans T hab htcol (col_triv23 T a b) (col_triv13 T a b))
        (col_triv23 T t b)
        (Or.inr (Or.inl (bet_symm T htxb)))
    have hrra : RightAngle T a b r :=
      rightAngle_symm T (rightAngle_col_left T hqb (Or.inr (Or.inl hbrq)) (rightAngle_symm T hqra))
    have har_pb : T.congruent a r p b :=
      per_cong T hab hpa.symm hpra hrra (cong_symm T hlr) hxcol (bet_symm T hrxp)
    exact ⟨x, parallelogram_mid T hnp (cong_symm T hlr) har_pb hxcol (bet_symm T hrxp)⟩
  rcases le_total (d a p) (d b q) with hle | hge
  · exact aux hab hpa hqb hpra hqra htcol hqtp hle
  · obtain ⟨m, hm1, hm2⟩ := aux (Ne.symm hab) hqb hpa hqra hpra ((col_swap12 T).1 htcol) (bet_symm T hqtp) hge
    exact ⟨m, revmid T ⟨hm1, hm2⟩⟩

theorem line_refl_iso {X : Type u} (T : TarskiPlane X) {a b p p' q q' mp mq : X}
    (hab : a ≠ b)
    (hmp_col : T.bet a b mp ∨ T.bet b mp a ∨ T.bet mp a b)
    (hmq_col : T.bet a b mq ∨ T.bet b mq a ∨ T.bet mq a b)
    (hp_mid : T.bet p mp p' ∧ T.congruent p mp mp p')
    (hq_mid : T.bet q mq q' ∧ T.congruent q mq mq q')
    (hp_a : T.congruent a p a p') (hp_b : T.congruent b p b p')
    (hq_a : T.congruent a q a q') (hq_b : T.congruent b q b q') :
    T.congruent p q p' q' := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  have bis_p {y : X} (hy : Col T a b y) : T.congruent y p y p' :=
    bisector_col T hab hy hp_a hp_b
  have bis_q {y : X} (hy : Col T a b y) : T.congruent y q y q' :=
    bisector_col T hab hy hq_a hq_b
  by_cases hpmp : p = mp
  · subst p
    have hpp' : mp = p' := T.congruenceIdentity mp p' mp (cong_symm T hp_mid.2)
    subst p'
    exact bis_q hmp_col
  by_cases hqmq : q = mq
  · subst q
    have hqq' : mq = q' := T.congruenceIdentity mq q' mq (cong_symm T hq_mid.2)
    subst q'
    exact cong_comm T (bis_p hmq_col)
  by_cases hmp_mq : mp = mq
  · subst mq
    exact halfturn_iso T hp_mid hq_mid
  obtain ⟨x, hx⟩ := exists_midpoint T mp mq
  have hx_col : Col T a b x :=
    col_trans T hmp_mq
      (col_trans T hab hmp_col hmq_col (col_triv13 T a b))
      (col_trans T hab hmp_col hmq_col (col_triv23 T a b))
      (Or.inr (Or.inl (bet_symm T hx.1)))
  have hxq : T.congruent x q x q' := bis_q hx_col
  obtain ⟨r, hr⟩ := reflect_exists T q x
  obtain ⟨r', hr'⟩ := reflect_exists T q' x
  have hrmp_eq : d q mq = d r mp := (D ..).1 (halfturn_iso T hr (revmid T hx))
  have hr'mp_eq : d q' mq = d r' mp := (D ..).1 (halfturn_iso T hr' (revmid T hx))
  have hrr'_eq : d q q' = d r r' := (D ..).1 (halfturn_iso T hr hr')
  have hr_mid : T.bet r mp r' ∧ T.congruent r mp mp r' :=
    ⟨congr_bet T hq_mid.1
      ((D ..).2 hrmp_eq)
      ((D ..).2 (by rw [rev mq q', hr'mp_eq, rev r' mp]))
      ((D ..).2 hrr'_eq),
     (D ..).2 (by rw [← hrmp_eq, (D ..).1 hq_mid.2, rev mq q', hr'mp_eq, rev r' mp])⟩
  have hrmp : r ≠ mp := by
    intro he; subst r
    have hqq : d q mq = d mp mp := hrmp_eq
    exact hqmq (T.congruenceIdentity q mq mp ((D ..).2 hqq))
  have hra_mq_mp_r : RightAngle T mq mp r :=
    rightAngle_cong T (⟨q', hq_mid.1, hq_mid.2, bis_q hmp_col⟩ : RightAngle T mp mq q)
      ((D ..).2 (by rw [rev mp mq]))
      ((D ..).2 (by rw [rev mq q, hrmp_eq, rev r mp]))
      ((D ..).2 (by rw [← (D ..).1 (halfturn_iso T hx hr)]))
  have hra_mq_mp_p : RightAngle T mq mp p :=
    ⟨p', hp_mid.1, hp_mid.2, bis_p hmq_col⟩
  have hcol_pr : Col T p r mp :=
    rightAngle_perp_col T (Ne.symm hmp_mq) (rightAngle_symm T hra_mq_mp_p) (rightAngle_symm T hra_mq_mp_r)
  have hqr_q'r' : d q r = d q' r' := by
    have h1 : d q x = d q' x := by rw [rev q x, (D ..).1 hxq, rev x q']
    have h2 : d x r = d x r' := by rw [← (D ..).1 hr.2, h1, (D ..).1 hr'.2]
    exact (D ..).1 (segment_add T hr.1 hr'.1 ((D ..).2 h1) ((D ..).2 h2))
  have hrp : d r p = d r' p' := (D ..).1 (halfturn_iso T hr_mid hp_mid)
  have hmpq : d mp q = d mp q' := (D ..).1 (bis_q hmp_col)
  have hq_mp_p : d mp p = d mp p' := (D ..).1 (bis_p hmp_col)
  have hq_mp_r : d mp r = d mp r' := by rw [rev mp r, (D ..).1 hr_mid.2]
  rcases hcol_pr with h | h | h
  · have h' : T.bet p' r' mp :=
      congr_bet T h ((D ..).2 (by rw [rev p r, hrp, rev r' p']))
        ((D ..).2 (by rw [rev r mp, hq_mp_r, rev mp r']))
        ((D ..).2 (by rw [rev p mp, hq_mp_p, rev mp p']))
    exact T.fiveSegments mp mp r r' p p' q q'
      ((D ..).2 hq_mp_r)
      ((D ..).2 hrp)
      ((D ..).2 hmpq)
      ((D ..).2 (by rw [rev r q, hqr_q'r', rev r' q']))
      (bet_symm T h) (bet_symm T h') (Ne.symm hrmp)
  · have h' : T.bet r' mp p' :=
      congr_bet T h ((D ..).2 (by rw [rev r mp, hq_mp_r, rev mp r'])) ((D ..).2 hq_mp_p) ((D ..).2 hrp)
    exact T.fiveSegments r r' mp mp p p' q q'
      ((D ..).2 (by rw [rev r mp, hq_mp_r, rev mp r']))
      ((D ..).2 hq_mp_p)
      ((D ..).2 (by rw [rev r q, hqr_q'r', rev r' q']))
      ((D ..).2 hmpq)
      h h' hrmp
  · have h' : T.bet mp p' r' :=
      congr_bet T h ((D ..).2 hq_mp_p) ((D ..).2 (by rw [rev p r, hrp, rev r' p'])) ((D ..).2 hq_mp_r)
    exact inner_five T h h'
      ((D ..).2 hq_mp_r)
      ((D ..).2 (by rw [rev p r, hrp, rev r' p']))
      ((D ..).2 hmpq)
      ((D ..).2 (by rw [rev r q, hqr_q'r', rev r' q']))

theorem rightAngle_hyp_unique {X : Type u} (T : TarskiPlane X) {a v c a' v' c' : X}
    (h : RightAngle T a v c) (h' : RightAngle T a' v' c')
    (hav : T.congruent a v a' v') (hvc : T.congruent v c v' c') :
    T.congruent a c a' c' := by
  obtain ⟨L, d, D, rev, _, _⟩ := segment_quotient T
  by_cases hav_eq : a = v
  · subst a
    have ha'v' : a' = v' := T.congruenceIdentity a' v' v (cong_symm T hav)
    subst a'
    exact hvc
  by_cases hvc_eq : v = c
  · subst c
    have hv'c' : v' = c' := T.congruenceIdentity v' c' v (cong_symm T hvc)
    subst c'
    exact hav
  obtain ⟨m, hm⟩ := exists_midpoint T v v'
  obtain ⟨a1, ha1⟩ := reflect_exists T a' m
  obtain ⟨c1, hc1⟩ := reflect_exists T c' m
  have ha1v : d a' v' = d a1 v := (D ..).1 (halfturn_iso T ha1 (revmid T hm))
  have hvc1 : d v' c' = d v c1 := (D ..).1 (halfturn_iso T (revmid T hm) hc1)
  have ha1c1 : d a' c' = d a1 c1 := (D ..).1 (halfturn_iso T ha1 hc1)
  have h1 : RightAngle T a1 v c1 :=
    rightAngle_cong T h' ((D ..).2 ha1v) ((D ..).2 hvc1) ((D ..).2 ha1c1)
  have d_av : d a v = d a1 v := ((D ..).1 hav).trans ha1v
  have d_vc : d v c = d v c1 := ((D ..).1 hvc).trans hvc1
  suffices hgoal : d a c = d a1 c1 by
    exact (D ..).2 (hgoal.trans ha1c1.symm)
  by_cases ha1a : a1 = a
  · subst a1
    have := rightAngle_hyp_unique_same_leg T (rightAngle_symm T h) (rightAngle_symm T h1)
      ((D ..).2 (by rw [rev c v, d_vc, rev v c1]))
    rw [rev a c, (D ..).1 this, rev c1 a]
  obtain ⟨k, hk⟩ := isosceles_mid T ((D v a v a1).2 (by rw [rev v a, d_av, rev a1 v]))
  by_cases hkv : k = v
  · subst k
    have ha1v_ne : a1 ≠ v := by
      intro he; subst a1
      exact hav_eq (T.congruenceIdentity a v v ((D ..).2 d_av))
    have hra_avc1 : RightAngle T a v c1 :=
      rightAngle_col_left T ha1v_ne (Or.inl (bet_symm T hk.1)) h1
    obtain ⟨a2, ha2b, ha2c, ha2e⟩ := rightAngle_symm T h1
    have ha2eq : a = a2 := reflect_unique T (revmid T hk) ⟨ha2b, ha2c⟩
    subst a2
    have h_same := rightAngle_hyp_unique_same_leg T (rightAngle_symm T h) (rightAngle_symm T hra_avc1)
      ((D ..).2 (by rw [rev c v, d_vc, rev v c1]))
    rw [rev a c, (D ..).1 h_same, ← (D ..).1 ha2e, rev c1 a1]
  have refl_c1 : ∃ mq c2 : X, Col T v k mq ∧ (T.bet c1 mq c2 ∧ T.congruent c1 mq mq c2) ∧
      T.congruent v c1 v c2 ∧ T.congruent k c1 k c2 := by
    by_cases hcol : Col T v k c1
    · exact ⟨c1, c1, hcol, ⟨bet_refl_right T c1 c1, cong_refl T c1 c1⟩, cong_refl T v c1, cong_refl T k c1⟩
    · obtain ⟨mq, hmq_col, hvmq, hkmq⟩ := exists_perp_foot T hcol
      obtain ⟨c2, hc2b, hc2c, hvc2⟩ := hvmq
      obtain ⟨c2', hc2'b, hc2'c, hkc2'⟩ := hkmq
      have heq : c2 = c2' := reflect_unique T ⟨hc2b, hc2c⟩ ⟨hc2'b, hc2'c⟩
      subst c2'
      exact ⟨mq, c2, hmq_col, ⟨hc2b, hc2c⟩, hvc2, hkc2'⟩
  obtain ⟨mq, c2, hmq_col, hc_mid, hvc2, hkc2⟩ := refl_c1
  have h_iso : T.congruent a1 c1 a c2 :=
    line_refl_iso T (Ne.symm hkv) (col_triv23 T v k) hmq_col (revmid T hk) hc_mid
      ((D ..).2 (by rw [rev v a1, ← d_av, rev a v]))
      ((D ..).2 (by rw [← (D ..).1 hk.2, rev a k]))
      hvc2 hkc2
  have hra2 : RightAngle T a v c2 :=
    rightAngle_cong T h1 ((D ..).2 d_av.symm) hvc2 h_iso
  have h_same := rightAngle_hyp_unique_same_leg T (rightAngle_symm T h) (rightAngle_symm T hra2)
    ((D ..).2 (by rw [rev c v, d_vc, (D ..).1 hvc2, rev v c2]))
  rw [rev a c, (D ..).1 h_same, rev c2 a, ← (D ..).1 h_iso]

theorem hypotenuse_unique {X : Type u} (T : TarskiPlane X) {a b d1 d2 : Segment X}
    (h1 : Hypotenuse T a b d1) (h2 : Hypotenuse T a b d2) :
    CongruentSegments T d1 d2 := by
  obtain ⟨u1, v1, w1, hra1, ha1, hb1, hd1⟩ := h1
  obtain ⟨u2, v2, w2, hra2, ha2, hb2, hd2⟩ := h2
  have huw := rightAngle_hyp_unique T hra1 hra2
    (cong_trans T (cong_symm T ha1) ha2) (cong_trans T (cong_symm T hb1) hb2)
  exact cong_trans T hd1 (cong_trans T huw (cong_symm T hd2))

end PerpAndMidpoint

section Reflections

/-- Isometries of the plane, as permutations. -/
def Iso {X : Type u} (T : TarskiPlane X) (f : Equiv.Perm X) : Prop :=
  ∀ a b : X, T.congruent (f a) (f b) a b

/-- Line reflections: involutive isometries whose fixed points form a line. -/
def Refl {X : Type u} (T : TarskiPlane X) (s : Equiv.Perm X) : Prop :=
  Iso T s ∧ s * s = 1 ∧ ∃ a b : X, a ≠ b ∧ ∀ p : X, s p = p ↔ Col T a b p

theorem iso_mul {X : Type u} (T : TarskiPlane X) {f g : Equiv.Perm X}
    (hf : Iso T f) (hg : Iso T g) : Iso T (f * g) := fun a b =>
  cong_trans T (hf (g a) (g b)) (hg a b)

theorem iso_bet {X : Type u} (T : TarskiPlane X) {f : Equiv.Perm X} (hf : Iso T f)
    {a b c : X} (h : T.bet a b c) : T.bet (f a) (f b) (f c) :=
  congr_bet T h (cong_symm T (hf a b)) (cong_symm T (hf b c)) (cong_symm T (hf a c))

theorem col_fix {X : Type u} (T : TarskiPlane X) {f : Equiv.Perm X} (hf : Iso T f)
    {a b c : X} (hab : a ≠ b) (ha : f a = a) (hb : f b = b) (h : Col T a b c) : f c = c := by
  have h1 : T.congruent a c a (f c) := by have := cong_symm T (hf a c); rwa [ha] at this
  have h2 : T.congruent b c b (f c) := by have := cong_symm T (hf b c); rwa [hb] at this
  exact (T.congruenceIdentity c (f c) c (cong_symm T (bisector_col T hab h h1 h2))).symm

theorem bet_fix {X : Type u} (T : TarskiPlane X) {f : Equiv.Perm X} (hf : Iso T f)
    {a b c : X} (ha : f a = a) (hc : f c = c) (h : T.bet a b c) : f b = b := by
  have h1 : T.congruent a b a (f b) := by have := cong_symm T (hf a b); rwa [ha] at this
  have h2 : T.congruent c b c (f b) := by have := cong_symm T (hf c b); rwa [hc] at this
  exact (rigid_point T h h1 h2).symm

theorem fix_three {X : Type u} (T : TarskiPlane X) {f : Equiv.Perm X} (hf : Iso T f)
    {a b c : X} (hn : ¬ Col T a b c) (ha : f a = a) (hb : f b = b) (hc : f c = c) : f = 1 := by
  ext q
  by_contra hq
  have k {x : X} (hx : f x = x) : T.congruent x q x (f q) := by
    have := cong_symm T (hf x q); rwa [hx] at this
  exact hn (T.upperDimension a b c q (f q) (fun h => hq h.symm) (k ha) (k hb) (k hc))

theorem swap_mid {X : Type u} (T : TarskiPlane X) {f : Equiv.Perm X} (hf : Iso T f)
    {a b m : X} (ha : f a = b) (hb : f b = a) (hm : T.bet a m b ∧ T.congruent a m m b) :
    f m = m := by
  have h1 := iso_bet T hf hm.1
  have h2 := cong_trans T (hf a m) (cong_trans T hm.2 (cong_symm T (hf m b)))
  rw [ha, hb] at h1 h2
  exact mid_unique T (revmid T ⟨h1, h2⟩) hm

theorem two_points {X : Type u} (T : TarskiPlane X) {a b q p r : X}
    (hn : ¬ Col T a b q) (h1 : T.congruent a q a p) (h2 : T.congruent b q b p)
    (h3 : T.congruent a q a r) (h4 : T.congruent b q b r) (hp : p ≠ q) (hr : r ≠ q) : p = r := by
  have foot {p : X} (h1 : T.congruent a q a p) (h2 : T.congruent b q b p) (hp : p ≠ q) :
      ∃ m : X, (T.bet q m p ∧ T.congruent q m m p) ∧ Col T a b m ∧ RightAngle T a m q ∧
        RightAngle T b m q := by
    obtain ⟨m, hm⟩ := exists_midpoint T q p
    refine ⟨m, hm, ?_, ⟨p, hm.1, hm.2, h1⟩, ⟨p, hm.1, hm.2, h2⟩⟩
    exact T.upperDimension a b m q p hp.symm h1 h2 (cong_left_comm T hm.2)
  obtain ⟨m, hm, cm, am, bm⟩ := foot h1 h2 hp
  obtain ⟨n, hn', cn, an, bn⟩ := foot h3 h4 hr
  have e : m = n := perp_foot_unique T hn
    (by rcases cm with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)])
    (by rcases cn with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)])
    am bm an bn
  subst e
  exact reflect_unique T hm hn'

theorem line_exists {X : Type u} (T : TarskiPlane X) {a b : X} (hab : a ≠ b) :
    ∃ s, Refl T s ∧ s a = a ∧ s b = b := by
  have key : ∀ p : X, ∃ p' m : X, Col T a b m ∧ (T.bet p m p' ∧ T.congruent p m m p') ∧
      T.congruent a p a p' ∧ T.congruent b p b p' := by
    intro p
    by_cases hp : Col T a b p
    · exact ⟨p, p, hp, ⟨bet_refl_right T p p, cong_refl T p p⟩, cong_refl T a p, cong_refl T b p⟩
    · obtain ⟨m, hm, ham, hbm⟩ := exists_perp_foot T hp
      obtain ⟨p1, b1, c1, e1⟩ := ham
      obtain ⟨p2, b2, c2, e2⟩ := hbm
      obtain rfl := reflect_unique T ⟨b1, c1⟩ ⟨b2, c2⟩
      exact ⟨p1, m, hm, ⟨b1, c1⟩, e1, e2⟩
  choose f m hm hmid ha hb using key
  have iso (p q : X) : T.congruent p q (f p) (f q) :=
    line_refl_iso T hab (hm p) (hm q) (hmid p) (hmid q) (ha p) (hb p) (ha q) (hb q)
  have inv (p : X) : f (f p) = p := by
    have := line_refl_iso T hab (hm p) (hm (f p)) (revmid T (hmid p)) (hmid (f p))
      (cong_symm T (ha p)) (cong_symm T (hb p)) (ha (f p)) (hb (f p))
    exact (T.congruenceIdentity _ _ _ (cong_symm T this)).symm
  have fixes (p : X) : f p = p ↔ Col T a b p := by
    constructor
    · intro h
      have h1 := (hmid p).1
      rw [h] at h1
      exact T.betweennessIdentity _ _ h1 ▸ hm p
    · intro h
      exact (T.congruenceIdentity p (f p) p (cong_symm T
        (bisector_col T hab h (ha p) (hb p)))).symm
  refine ⟨⟨f, f, inv, inv⟩, ⟨fun p q => cong_symm T (iso p q), Equiv.ext inv, a, b, hab, fixes⟩, ?_, ?_⟩
  · exact (fixes a).2 (col_triv13 T a b)
  · exact (fixes b).2 (col_triv23 T a b)

variable {X : Type u} (T : TarskiPlane X)

theorem refl_app {s : Equiv.Perm X} (hs : Refl T s) (p : X) : s (s p) = p := by
  have := congrArg (fun f : Equiv.Perm X => f p) hs.2.1
  simpa using this

theorem refl_inv {s : Equiv.Perm X} (hs : Refl T s) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right hs.2.1

theorem refl_ne_one {s : Equiv.Perm X} (hs : Refl T s) : s ≠ 1 := by
  rintro rfl
  obtain ⟨_, _, a, b, hab, h⟩ := hs
  obtain ⟨c, hc⟩ := exists_off_line T hab
  exact hc ((h c).1 rfl)

theorem fix_iff {s : Equiv.Perm X} (hs : Refl T s) {q : X} (hq : s q ≠ q) (p : X) :
    s p = p ↔ T.congruent p q p (s q) := by
  constructor
  · intro h
    have := cong_symm T (hs.1 p q); rwa [h] at this
  · intro h
    obtain ⟨hi, _, a, b, _, hf⟩ := hs
    have k {x : X} (hx : s x = x) : T.congruent x q x (s q) := by
      have := cong_symm T (hi x q); rwa [hx] at this
    exact (hf p).2 (T.upperDimension a b p q (s q) (Ne.symm hq)
      (k ((hf a).2 (col_triv13 T a b))) (k ((hf b).2 (col_triv23 T a b))) h)

theorem refl_line_unique {s t : Equiv.Perm X} (hs : Refl T s) (ht : Refl T t) {a b : X}
    (hab : a ≠ b) (sa : s a = a) (sb : s b = b) (ta : t a = a) (tb : t b = b) : s = t := by
  obtain ⟨q, hq⟩ := exists_off_line T hab
  have mv {s : Equiv.Perm X} (hs : Refl T s) (sa : s a = a) (sb : s b = b) : s q ≠ q :=
    fun h => refl_ne_one T hs (fix_three T hs.1 hq sa sb h)
  have e : s q = t q := two_points T hq ((fix_iff T hs (mv hs sa sb) a).1 sa)
    ((fix_iff T hs (mv hs sa sb) b).1 sb) ((fix_iff T ht (mv ht ta tb) a).1 ta)
    ((fix_iff T ht (mv ht ta tb) b).1 tb) (mv hs sa sb) (mv ht ta tb)
  have h := fix_three T (iso_mul T ht.1 hs.1) hq (by simp [sa, ta]) (by simp [sb, tb])
    (by simp [e, refl_app T ht])
  have := eq_inv_of_mul_eq_one_right h
  rwa [refl_inv T ht] at this

theorem refl_unique {s t : Equiv.Perm X} (hs : Refl T s) (ht : Refl T t) {q : X}
    (h : s q = t q) (hq : s q ≠ q) : s = t := by
  obtain ⟨a, b, hab, hf⟩ := hs.2.2
  have sa := (hf a).2 (col_triv13 T a b)
  have sb := (hf b).2 (col_triv23 T a b)
  have hq' : t q ≠ q := h ▸ hq
  refine refl_line_unique T hs ht hab sa sb ?_ ?_
  · rw [fix_iff T ht hq', ← h]; exact (fix_iff T hs hq a).1 sa
  · rw [fix_iff T ht hq', ← h]; exact (fix_iff T hs hq b).1 sb

/-- F3: two different reflections that agree at a point both fix it. -/
theorem agree_fix {s t : Equiv.Perm X} (hs : Refl T s) (ht : Refl T t) (hne : s ≠ t) {q : X}
    (h : s q = t q) : s q = q := by
  by_contra hq
  exact hne (refl_unique T hs ht h hq)

theorem bis_exists {p q : X} (hpq : p ≠ q) : ∃ s, Refl T s ∧ s p = q := by
  obtain ⟨m, hm⟩ := exists_midpoint T p q
  have hmp : m ≠ p := by
    rintro rfl; exact hpq (T.congruenceIdentity _ _ _ (cong_symm T hm.2))
  obtain ⟨x, _, hx, hr, _, _⟩ := exists_perp_at T hmp q
  obtain ⟨r, r1, r2, r3⟩ := rightAngle_symm T hr
  obtain rfl := reflect_unique T ⟨r1, r2⟩ hm
  obtain ⟨s, hs, sm, sx⟩ := line_exists T hx.symm
  have hsp : s p ≠ p := by
    intro h
    have c : Col T m x p := by
      by_contra hc
      exact refl_ne_one T hs (fix_three T hs.1 hc sm sx h)
    exact hpq (T.congruenceIdentity p r p (cong_symm T
      (bisector_col T hx.symm c (cong_left_comm T hm.2) r3)))
  have hn : ¬ Col T m x p := fun h => hsp (col_fix T hs.1 hx.symm sm sx h)
  exact ⟨s, hs, two_points T hn ((fix_iff T hs hsp m).1 sm) ((fix_iff T hs hsp x).1 sx)
    (cong_left_comm T hm.2) r3 hsp hpq.symm⟩

/-- F4 -/
theorem fix_two {s f : Equiv.Perm X} (hf : Iso T f) (hs : Refl T s) {a b : X} (hab : a ≠ b)
    (fa : f a = a) (fb : f b = b) (sa : s a = a) (sb : s b = b) : f = 1 ∨ f = s := by
  by_cases h1 : f = 1
  · exact Or.inl h1
  right
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ q := by
    by_contra h; push Not at h; exact h1 (Equiv.ext h)
  obtain ⟨m, hm, mq⟩ := bis_exists T hq
  have mq' : m q ≠ q := by
    intro h; exact hq (m.injective (mq.trans h.symm))
  have mq2 : m q = f q := by have := refl_app T hm (f q); rwa [mq] at this
  have k {x : X} (hx : f x = x) : m x = x := by
    rw [fix_iff T hm mq', mq2]
    have := cong_symm T (hf x q); rwa [hx] at this
  have hn : ¬ Col T a b q := fun h => mq' (col_fix T hm.1 hab (k fa) (k fb) h)
  have h := fix_three T (iso_mul T hm.1 hf) hn (by simp [fa, k fa]) (by simp [fb, k fb])
    (by simp [mq])
  have := eq_inv_of_mul_eq_one_right h
  rw [refl_inv T hm] at this
  rw [this]
  exact refl_line_unique T hm hs hab (k fa) (k fb) sa sb

theorem refl_conj {f s : Equiv.Perm X} (hf : Iso T f) (hs : Refl T s) : Refl T (f * s * f⁻¹) := by
  have hf' : Iso T f⁻¹ := fun a b => by
    have := cong_symm T (hf (f⁻¹ a) (f⁻¹ b)); simpa using this
  obtain ⟨hi, h2, a, b, hab, h⟩ := hs
  refine ⟨iso_mul T (iso_mul T hf hi) hf', ?_, f a, f b, fun e => hab (f.injective e), ?_⟩
  · calc f * s * f⁻¹ * (f * s * f⁻¹) = f * (s * s) * f⁻¹ := by group
      _ = 1 := by rw [h2]; group
  · intro p
    have e : (f * s * f⁻¹) p = p ↔ s (f⁻¹ p) = f⁻¹ p := by
      simp only [Equiv.Perm.mul_apply]
      exact (Equiv.Perm.eq_inv_iff_eq).symm
    rw [e, h]
    constructor
    · intro hc
      have : ∀ {x y z : X}, T.bet x y z → T.bet (f x) (f y) (f z) := fun h => iso_bet T hf h
      rcases hc with h | h | h
      · left; simpa using this h
      · right; left; simpa using this h
      · right; right; simpa using this h
    · intro hc
      have : ∀ {x y z : X}, T.bet x y z → T.bet (f⁻¹ x) (f⁻¹ y) (f⁻¹ z) := fun h => iso_bet T hf' h
      rcases hc with h | h | h
      · left; simpa using this h
      · right; left; simpa using this h
      · right; right; simpa using this h

theorem refl_conj' {t s : Equiv.Perm X} (ht : Refl T t) (hs : Refl T s) : Refl T (t * s * t) := by
  have := refl_conj T ht.1 hs
  rwa [refl_inv T ht] at this

end Reflections

section Perpendiculars
variable {X : Type u} (T : TarskiPlane X)

/-- Perpendicular lines, expressed by their reflections. -/
def Perp (s t : Equiv.Perm X) : Prop := s * t = t * s ∧ s ≠ t

theorem perp_app {s t : Equiv.Perm X} (h : Perp s t) (p : X) : s (t p) = t (s p) := by
  have := congrArg (fun f : Equiv.Perm X => f p) h.1
  simpa using this

theorem on_line {s : Equiv.Perm X} (hs : Refl T s) (x : X) : ∃ y : X, y ≠ x ∧ s y = y := by
  obtain ⟨_, _, a, b, hab, hf⟩ := hs
  by_cases ha : a = x
  · exact ⟨b, fun h => hab (ha.trans h.symm), (hf b).2 (col_triv23 T a b)⟩
  · exact ⟨a, ha, (hf a).2 (col_triv13 T a b)⟩

theorem fix_col {s : Equiv.Perm X} (hs : Refl T s) {x y z : X} (hx : s x = x) (hy : s y = y)
    (hz : s z = z) : Col T x y z := by
  obtain ⟨_, _, a, b, hab, hf⟩ := hs
  exact col_trans T hab ((hf x).1 hx) ((hf y).1 hy) ((hf z).1 hz)

theorem share {s t : Equiv.Perm X} (hs : Refl T s) (ht : Refl T t) (hne : s ≠ t) {x y : X}
    (sx : s x = x) (sy : s y = y) (tx : t x = x) (ty : t y = y) : x = y := by
  by_contra h
  exact hne (refl_line_unique T hs ht h sx sy tx ty)

theorem perp_foot {a g : Equiv.Perm X} (ha : Refl T a) (hg : Refl T g) (h : Perp a g) :
    ∃ x : X, a x = x ∧ g x = x := by
  obtain ⟨y, _, hy⟩ := on_line T ha (Classical.choice ⟨T.lowerDimension.choose⟩)
  obtain ⟨k, hk⟩ := exists_midpoint T y (g y)
  exact ⟨k, bet_fix T ha.1 hy (by rw [perp_app h, hy]) hk.1,
    swap_mid T hg.1 rfl (refl_app T hg y) hk⟩

theorem bis_perp {m g : Equiv.Perm X} (hm : Refl T m) (hg : Refl T g) {p q : X} (hpq : p ≠ q)
    (gp : g p = p) (gq : g q = q) (mp : m p = q) : Perp m g := by
  have e : g * m * g = m := refl_unique T (refl_conj' T hg hm) hm (q := p)
    (by simp [gp, mp, gq]) (by simpa [gp, mp, gq] using hpq.symm)
  refine ⟨?_, ?_⟩
  · calc m * g = (g * m * g) * g := by rw [e]
      _ = g * m * (g * g) := by group
      _ = g * m := by rw [hg.2.1, mul_one]
  · rintro rfl; exact hpq (gp.symm.trans mp)

theorem perp_exists {g : Equiv.Perm X} (hg : Refl T g) (x : X) :
    ∃ h, Refl T h ∧ Perp h g ∧ h x = x := by
  by_cases hx : g x = x
  · obtain ⟨y, hyx, hy⟩ := on_line T hg x
    obtain ⟨z, hz⟩ := reflect_exists T y x
    have hyz : y ≠ z := by
      rintro rfl; exact hyx (T.betweennessIdentity _ _ hz.1)
    obtain ⟨h, hh, hq⟩ := bis_exists T hyz
    have gz : g z = z := col_fix T hg.1 hyx.symm hx hy (Or.inr (Or.inr (bet_symm T hz.1)))
    refine ⟨h, hh, bis_perp T hh hg hyz hy gz hq, ?_⟩
    rw [fix_iff T hh (q := y) (by rw [hq]; exact hyz.symm), hq]
    exact cong_left_comm T hz.2
  · obtain ⟨h, hh, h1, h2⟩ := line_exists T (Ne.symm hx)
    have e : g * h * g = h := refl_line_unique T (refl_conj' T hg hh) hh (Ne.symm hx)
      (by simp [h2, refl_app T hg]) (by simp [h1, refl_app T hg]) h1 h2
    refine ⟨h, hh, ⟨?_, ?_⟩, h1⟩
    · calc h * g = (g * h * g) * g := by rw [e]
        _ = g * h * (g * g) := by group
        _ = g * h := by rw [hg.2.1, mul_one]
    · rintro rfl; exact hx h1

theorem line_circle {g : Equiv.Perm X} (hg : Refl T g) {x y z : X} (gx : g x = x) (gy : g y = y)
    (gz : g z = z) (hyz : y ≠ z) (h : T.congruent x y x z) :
    T.bet y x z ∧ T.congruent y x x z := by
  obtain ⟨k, hk⟩ := exists_midpoint T y z
  have gk := bet_fix T hg.1 gy gz hk.1
  by_cases hkx : k = x
  · subst hkx; exact hk
  exact (hyz (T.congruenceIdentity y z y (cong_symm T
    (bisector_col T hkx (fix_col T hg gk gx gy) (cong_left_comm T hk.2) h)))).elim

theorem perp_unique {g h k : Equiv.Perm X} (hg : Refl T g) (hh : Refl T h) (hk : Refl T k)
    (h1 : Perp h g) (k1 : Perp k g) {x : X} (h2 : h x = x) (k2 : k x = x) : h = k := by
  by_cases hx : g x = x
  · obtain ⟨y, hyx, hy⟩ := on_line T hg x
    have key {h : Equiv.Perm X} (hh : Refl T h) (h1 : Perp h g) (h2 : h x = x) :
        y ≠ h y ∧ T.bet y x (h y) ∧ T.congruent y x x (h y) := by
      have n : y ≠ h y := fun e => h1.2 (refl_line_unique T hh hg hyx e.symm h2 hy hx)
      refine ⟨n, line_circle T hg hx hy (by rw [← perp_app h1, hy]) n ?_⟩
      have := cong_symm T (hh.1 x y); rwa [h2] at this
    obtain ⟨n, a⟩ := key hh h1 h2
    obtain ⟨_, b⟩ := key hk k1 k2
    exact refl_unique T hh hk (reflect_unique T a b) n.symm
  · exact refl_line_unique T hh hk (Ne.symm hx) h2 (by rw [perp_app h1, h2]) k2
      (by rw [perp_app k1, k2])

/-- F5: the product of three reflections in lines through a point. -/
theorem three_point {a b c : Equiv.Perm X} (ha : Refl T a) (hb : Refl T b) (hc : Refl T c) {x : X}
    (ax : a x = x) (bx : b x = x) (cx : c x = x) : Refl T (a * b * c) := by
  by_cases hab : a = b
  · subst hab; rwa [ha.2.1, one_mul]
  have nofix {w : X} (hw : w ≠ x) : a (b w) ≠ w := by
    intro h
    have e : a w = b w := by rw [← h, refl_app T ha, h]
    have f := agree_fix T ha hb hab e
    exact hw (share T ha hb hab f ax (e ▸ f) bx)
  obtain ⟨y, hyx, cy⟩ := on_line T hc x
  obtain ⟨m, hm, my⟩ := bis_exists T (nofix hyx).symm
  have mx : m x = x := by
    rw [fix_iff T hm (q := y) (by rw [my]; exact nofix hyx), my]
    have := cong_symm T (iso_mul T ha.1 hb.1 x y); simpa [ax, bx] using this
  have my' : m (a (b y)) = y := by rw [← my, refl_app T hm]
  have k := fix_two T (iso_mul T hm.1 (iso_mul T (iso_mul T ha.1 hb.1) hc.1)) hc hyx
    (by simp [cy, my']) (by simp [ax, bx, cx, mx]) cy cx
  rcases k with k | k
  · have := eq_inv_of_mul_eq_one_right k
    rw [refl_inv T hm] at this; rwa [this]
  · obtain ⟨w, hwx, mw⟩ := on_line T hm x
    have e : m (a (b w)) = w := by
      have := congrArg (fun f : Equiv.Perm X => f (c w)) k
      simpa [refl_app T hc] using this
    exact (nofix hwx (m.injective (e.trans mw.symm))).elim

theorem perp_conj {s b g : Equiv.Perm X} (hs : Refl T s) (sg : Perp s g) (bg : Perp b g) :
    Perp (s * b * s) g := by
  refine ⟨?_, ?_⟩
  · exact ((Commute.mul_left (show Commute s g from sg.1) (show Commute b g from bg.1)).mul_left
      (show Commute s g from sg.1))
  · intro h
    apply bg.2
    calc b = (s * s) * b * (s * s) := by rw [hs.2.1]; group
      _ = s * (s * b * s) * s := by group
      _ = s * g * s := by rw [h]
      _ = g * (s * s) := by rw [sg.1]; group
      _ = g := by rw [hs.2.1, mul_one]

theorem half {a b g : Equiv.Perm X} (hg : Refl T g) (ha : Refl T a) (hb : Refl T b)
    (ag : Perp a g) (bg : Perp b g) (hab : a ≠ b) :
    ∃ s, Refl T s ∧ Perp s g ∧ s * b * s = a := by
  obtain ⟨x, ax, gx⟩ := perp_foot T ha hg ag
  obtain ⟨y, by_, gy⟩ := perp_foot T hb hg bg
  have hyx : y ≠ x := by
    rintro rfl; exact hab (perp_unique T hg ha hb ag bg ax by_)
  obtain ⟨s, hs, sy⟩ := bis_exists T hyx
  have sg := bis_perp T hs hg hyx gy gx sy
  have sx : s x = y := by rw [← sy, refl_app T hs]
  exact ⟨s, hs, sg, perp_unique T hg (refl_conj' T hs hb) ha (perp_conj T hs sg bg) ag
    (x := x) (by simp [sx, by_, sy]) ax⟩

/-- F6: the product of three reflections in lines perpendicular to a common line. -/
theorem three_perp {a b c g : Equiv.Perm X} (hg : Refl T g) (ha : Refl T a) (hb : Refl T b)
    (hc : Refl T c) (ag : Perp a g) (bg : Perp b g) (cg : Perp c g) :
    Refl T (a * b * c) ∧ Perp (a * b * c) g := by
  by_cases hab : a = b
  · subst hab; rw [ha.2.1, one_mul]; exact ⟨hc, cg⟩
  have nofix {w : X} (hw : g w = w) : a (b w) ≠ w := by
    intro h
    have e : a w = b w := by rw [← h, refl_app T ha, h]
    have f := agree_fix T ha hb hab e
    exact hab (perp_unique T hg ha hb ag bg f (e ▸ f))
  obtain ⟨z, cz, gz⟩ := perp_foot T hc hg cg
  have gab {w : X} (hw : g w = w) : g (a (b w)) = a (b w) := by
    rw [← perp_app ag, ← perp_app bg, hw]
  obtain ⟨m, hm, mz⟩ := bis_exists T (nofix gz).symm
  have mg := bis_perp T hm hg (nofix gz).symm gz (gab gz) mz
  have mz' : m (a (b z)) = z := by rw [← mz, refl_app T hm]
  have hmc : m ≠ c := by
    rintro rfl; exact nofix gz (by rw [← mz, cz])
  have iab := iso_mul T ha.1 hb.1
  have ik := iso_mul T hm.1 (iso_mul T iab hc.1)
  obtain ⟨w, hwz, gw⟩ := on_line T hg z
  have k : m * (a * b * c) = 1 ∨ m * (a * b * c) = g := by
    by_cases kw : m (a (b (c w))) = w
    · exact fix_two T ik hg hwz (by simpa using kw) (by simp [cz, mz']) gw gz
    exfalso
    have cw : c w ≠ w := fun h => cg.2 (refl_line_unique T hc hg hwz h cz gw gz)
    have gcw : g (c w) = c w := by rw [← perp_app cg, gw]
    have h1 := line_circle T hg gz gw gcw cw.symm
      (by have := cong_symm T (hc.1 z w); rwa [cz] at this)
    have h2 := line_circle T hg gz gw (z := m (a (b (c w))))
      (by rw [← perp_app mg, gab gcw]) (Ne.symm kw)
      (by have := cong_symm T (ik z w); simpa [cz, mz'] using this)
    have e := reflect_unique T h1 h2
    have hcwz : c w ≠ z := by
      intro h; exact hwz (by rw [← refl_app T hc w, h, cz])
    obtain ⟨f, mf, gf⟩ := perp_foot T hm hg mg
    have e1 : m (a (b f)) = f := by
      rcases fix_two T (iso_mul T hm.1 iab) hg hcwz (by simpa using e.symm) (by simp [mz'])
        gcw gz with h | h
      · have := congrArg (fun f' : Equiv.Perm X => f' f) h; simpa using this
      · have := congrArg (fun f' : Equiv.Perm X => f' f) h; simpa [gf] using this
    exact nofix gf (m.injective (e1.trans mf.symm))
  rcases k with k | k
  · have := eq_inv_of_mul_eq_one_right k
    rw [refl_inv T hm] at this; rw [this]; exact ⟨hm, mg⟩
  exfalso
  have k' : a * b = m * c * g := by
    calc a * b = (m * m) * a * b * (c * c) := by rw [hm.2.1, hc.2.1]; group
      _ = m * (m * (a * b * c)) * c := by group
      _ = m * (g * c) := by rw [k]; group
      _ = m * c * g := by rw [← cg.1]; group
  obtain ⟨s, hs, sg, hs1⟩ := half T hg ha hb ag bg hab
  obtain ⟨t, ht, tg, ht1⟩ := half T hg hm hc mg cg hmc
  have on {w : X} (gw : g w = w) : s (b w) = t (c w) := by
    have hne := nofix gw
    obtain ⟨n, hn, nw⟩ := bis_exists T hne.symm
    have hng : n ≠ g := by rintro rfl; exact hne (by rw [← nw, gw])
    have aux {s' b' : Equiv.Perm X} (hs' : Refl T s') (hb' : Refl T b')
        (h : s' (b' (s' (b' w))) = a (b w)) : n (s' (b' w)) = s' (b' w) := by
      rw [fix_iff T hn (q := w) (by rw [nw]; exact hne), nw, ← h]
      have := iso_mul T hs'.1 hb'.1 w (s' (b' w))
      exact cong_left_comm T (cong_symm T (by simpa using this))
    have e1 : s (b (s (b w))) = a (b w) := by rw [← hs1]; simp
    have e2 : t (c (t (c w))) = a (b w) := by
      have : (a * b) w = (m * c * g) w := by rw [k']
      have h : a (b w) = m (c w) := by simpa [gw] using this
      rw [h, ← ht1]; simp
    exact share T hn hg hng (aux hs hb e1) (aux ht hc e2)
      (by rw [← perp_app sg, ← perp_app bg, gw]) (by rw [← perp_app tg, ← perp_app cg, gw])
  have cS : g * (t * c) = t * c * g := by
    calc g * (t * c) = (g * t) * c := by group
      _ = t * (g * c) := by rw [← tg.1]; group
      _ = t * c * g := by rw [← cg.1]; group
  have e : t * c * (t * c) = s * b * (s * b) := by
    have itc : Iso T ((t * c)⁻¹ * (s * b)) := by
      have : (t * c)⁻¹ = c * t := by rw [mul_inv_rev, refl_inv T ht, refl_inv T hc]
      rw [this]
      exact iso_mul T (iso_mul T hc.1 ht.1) (iso_mul T hs.1 hb.1)
    have fx {w : X} (gw : g w = w) : ((t * c)⁻¹ * (s * b)) w = w := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; simpa using on gw
    rcases fix_two T itc hg hwz (fx gw) (fx gz) gw gz with h | h
    · rw [inv_mul_eq_iff_eq_mul.1 h, mul_one]
    · rw [inv_mul_eq_iff_eq_mul.1 h]
      calc t * c * (t * c) = t * c * (t * c) * (g * g) := by rw [hg.2.1, mul_one]
        _ = t * c * (t * c * g) * g := by group
        _ = t * c * (g * (t * c)) * g := by rw [cS]
        _ = t * c * g * (t * c * g) := by group
  apply refl_ne_one T hg
  have e' : m * c = a * b := by
    calc m * c = t * c * (t * c) := by rw [← ht1]; group
      _ = a * b := by rw [e, ← hs1]; group
  rw [← e'] at k'
  exact (mul_eq_left.1 k'.symm)

end Perpendiculars

section Main
variable {X : Type u} (T : TarskiPlane X)

/-- Step 2: three lines whose reflections invert the same product lie in one pencil. -/
theorem pencil {p n q j z : Equiv.Perm X} (hp : Refl T p) (hn : Refl T n) (hq : Refl T q)
    (hj : Refl T j) (hz : Refl T z) (h1 : p * j * q = z) (h2 : Refl T (n * j * p)) (hne : p ≠ j) :
    p * n * q * (p * n * q) = 1 := by
  have app {f : Equiv.Perm X} (h : f * f = 1) (x : X) : f (f x) = x := by
    have := congrArg (fun f : Equiv.Perm X => f x) h; simpa using this
  have pp := refl_app T hp
  have nn := refl_app T hn
  have qq := refl_app T hq
  have jj := refl_app T hj
  have zz (x : X) : z x = p (j (q x)) := by rw [← h1]; rfl
  have qp (x : X) : q (j (p x)) = p (j (q x)) := by
    have h := refl_app T hz (q (j (p x)))
    rw [zz, zz, qq, jj, pp] at h; exact h.symm
  have np (x : X) : n (j (p x)) = p (j (n x)) := by
    have h := app h2.2.1 (p (j (n x)))
    simp only [Equiv.Perm.mul_apply, pp, jj, nn] at h; exact h
  have qp' (x : X) : q (p (j x)) = j (p (q x)) := by
    have h := qp (p (j x)); rw [pp, jj] at h; rw [h, pp, jj]
  have np' (x : X) : n (p (j x)) = j (p (n x)) := by
    have h := np (p (j x)); rw [pp, jj] at h; rw [h, pp, jj]
  have ij : Iso T (j * p) := iso_mul T hj.1 hp.1
  by_cases h0 : ∃ x, j (p (j (p x))) = x
  · obtain ⟨x, hx⟩ := h0
    obtain ⟨k, hk⟩ := exists_midpoint T x (j (p x))
    have fk : j (p k) = k := swap_mid T ij (a := x) (b := j (p x)) rfl hx hk
    have both {y : X} (h : j (p y) = y) : p y = y ∧ j y = y := by
      have e : p y = j y := by rw [← h, jj, h]
      have f := agree_fix T hp hj hne e
      exact ⟨f, e ▸ f⟩
    obtain ⟨pk, jk⟩ := both fk
    have nk : n k = k := by
      obtain ⟨a, b⟩ := both (y := n k) (by rw [← np', jk, pk])
      exact share T hp hj hne a pk b jk
    have qk : q k = k := by
      obtain ⟨a, b⟩ := both (y := q k) (by rw [← qp', jk, pk])
      exact share T hp hj hne a pk b jk
    exact (three_point T hp hn hq pk nk qk).2.1
  push Not at h0
  by_contra hg
  have hpq : p ≠ q := by
    rintro rfl; exact hg (refl_conj' T hp hn).2.1
  have iγ : Iso T (p * n * q) := iso_mul T (iso_mul T hp.1 hn.1) hq.1
  obtain ⟨y, hy, yg⟩ : ∃ y, (p y = y ∨ q y = y) ∧ p (n (q (p (n (q y))))) ≠ y := by
    by_contra hc
    push Not at hc
    obtain ⟨a, b, hab, hf⟩ := hp.2.2
    obtain ⟨c, d, hcd, hf'⟩ := hq.2.2
    have pa := (hf a).2 (col_triv13 T a b)
    have pb := (hf b).2 (col_triv23 T a b)
    have qc := (hf' c).2 (col_triv13 T c d)
    have qd := (hf' d).2 (col_triv23 T c d)
    have fin {e : X} (qe : q e = e) (pe : p e ≠ e) : False :=
      hg (fix_three T (iso_mul T iγ iγ) (fun h => pe ((hf e).2 h))
        (by simpa using hc a (Or.inl pa)) (by simpa using hc b (Or.inl pb))
        (by simpa using hc e (Or.inr qe)))
    by_cases pc : p c = c
    · by_cases pd : p d = d
      · exact hpq (refl_line_unique T hp hq hcd pc pd qc qd)
      · exact fin qd pd
    · exact fin qc pc
  -- the glide `p n q` conjugates `j p` into its inverse `p j`
  have r1 (x : X) : p (n (q (j (p x)))) = p (j (p (n (q x)))) := by rw [qp, np']
  have r2 (x : X) : p (n (q (p (j x)))) = j (p (p (n (q x)))) := by rw [qp', np, pp, pp]
  have ji : Iso T (p * j) := iso_mul T hp.1 hj.1
  obtain ⟨x, hx⟩ : ∃ x, p (n (q x)) = y := ⟨q (n (p y)), by rw [qq, nn, pp]⟩
  have hxz : x ≠ p (n (q y)) := by
    intro h; apply yg; rw [← h, hx]
  have dist (w : X) : T.congruent w x (p (n (q w))) y := by
    have := cong_symm T (iγ w x); simpa [hx] using this
  have c1 : T.congruent y x y (p (n (q y))) := cong_right_comm T (dist y)
  have c2 : T.congruent (j (p y)) x (j (p y)) (p (n (q y))) := by
    have h := dist (j (p y))
    rw [r1] at h
    have h' := cong_symm T (ij (p (j (p (n (q y))))) y)
    simp only [Equiv.Perm.mul_apply, pp, jj] at h'
    exact cong_right_comm T (cong_trans T h (by simpa [pp, jj] using h'))
  have c3 : T.congruent (p (j y)) x (p (j y)) (p (n (q y))) := by
    have h := dist (p (j y))
    rw [r2] at h
    have h' := cong_symm T (ji (j (p (p (n (q y))))) y)
    simp only [Equiv.Perm.mul_apply, jj] at h'
    rw [pp (p (n (q y)))] at h'
    exact cong_right_comm T (cong_trans T h h')
  have col : Col T y (j (p y)) (p (j y)) := T.upperDimension _ _ _ _ _ hxz c1 c2 c3
  have sep (w : X) : j (p w) ≠ p (j w) := by
    intro h; apply h0 w; rw [h, pp, jj]
  obtain ⟨g, hG, g1, g2⟩ := line_exists T (sep y)
  have g0 : g y = y := col_fix T hG.1 (sep y) g1 g2 (col_rot T col)
  have moved (w : X) : j (p w) ≠ w := by
    intro h; apply h0 w; rw [h, h]
  have hst : ∃ s t, Refl T s ∧ Refl T t ∧ Perp s g ∧ Perp t g ∧ j * p = s * t := by
    rcases hy with hy | hy
    · refine ⟨j, p, hj, hp, ?_, ?_, rfl⟩
      · exact bis_perp T hj hG (moved y).symm g0 g1 (by rw [hy])
      · exact bis_perp T hp hG (sep y) g1 g2 (by rw [← hy, pp, hy] )
    · have zy : z y = p (j y) := by rw [zz, hy]
      refine ⟨q, z, hq, hz, ?_, ?_, ?_⟩
      · exact bis_perp T hq hG (sep y) g1 g2 (by rw [qp, hy])
      · refine bis_perp T hz hG ?_ g0 g2 zy
        intro h; apply moved y; rw [congrArg p h, pp, jj]
      · ext w; simp only [Equiv.Perm.mul_apply]; rw [zz, ← qp, qq]
  obtain ⟨s, t, hs, ht, sg, tg, e⟩ := hst
  have all {x : Equiv.Perm X} (hx : Refl T x) (inv : ∀ w, x (j (p w)) = p (j (x w))) :
      Perp x g := by
    obtain ⟨w, _, xw⟩ := on_line T hx y
    obtain ⟨h, hh, hg', hw⟩ := perp_exists T hG w
    have hr := (three_perp T hG hh hs ht hg' sg tg).1
    have e2 : h * s * t = h * (j * p) := by rw [e]; group
    rw [e2] at hr
    have k := app hr.2.1 w
    simp only [Equiv.Perm.mul_apply] at k
    have k2 : h (j (p w)) = p (j w) := by
      have k1 := congrArg h k
      rw [refl_app T hh, hw] at k1
      rw [← congrArg j k1, jj, pp]
    have : x = h := refl_unique T hx hh (by rw [inv, xw, k2]) (by rw [inv, xw]; exact (sep w).symm)
    rw [this]; exact hg'
  exact hg (three_perp T hG hp hn hq (all hp fun w => rfl) (all hn np) (all hq qp)).1.2.1

end Main

section Main2
variable {X : Type u} (T : TarskiPlane X)

theorem rev3 {a b c : Equiv.Perm X} (ha : Refl T a) (hb : Refl T b) (hc : Refl T c)
    (h : a * b * c * (a * b * c) = 1) : a * b * c = c * b * a := by
  have := inv_eq_of_mul_eq_one_right h
  rw [← this, mul_inv_rev, mul_inv_rev, refl_inv T ha, refl_inv T hb, refl_inv T hc, mul_assoc]

/-- Steps 1 and 3: the planar comparison of the two hypotenuses. -/
theorem compare {l a d u v : Equiv.Perm X} {A B C D O : X} (hl : Refl T l) (ha : Refl T a)
    (hd : Refl T d) (hu : Refl T u) (hv : Refl T v) (al : Perp a l) (dl : Perp d l)
    (hBC : B ≠ C) (lB : l B = B) (lC : l C = C) (aB : a B = B) (dC : d C = C) (aA : a A = A)
    (dD : d D = D) (lD : l D ≠ D) (uB : u B = B) (lu : l (u D) = u D) (vC : v C = C)
    (lv : l (v A) = v A) (uO : u O = O) (vO : v O = O) : T.congruent A (u D) D (v A) := by
  have ll := refl_app T hl
  have aa := refl_app T ha
  have dd := refl_app T hd
  have uu := refl_app T hu
  have vv := refl_app T hv
  obtain ⟨f, hf, fl, fO⟩ := perp_exists T hl O
  have hOD : O ≠ D := by
    rintro rfl; rw [uO] at lu; exact lD lu
  obtain ⟨w, hw, wO, wD⟩ := line_exists T hOD
  have ff := refl_app T hf
  have ww := refl_app T hw
  have la (x : X) : l (a x) = a (l x) := (perp_app al x).symm
  have ld (x : X) : l (d x) = d (l x) := (perp_app dl x).symm
  have lf (x : X) : l (f x) = f (l x) := (perp_app fl x).symm
  have hp := three_point T hu ha hl uB aB lB
  have hq := three_point T hl hd hv lC dC vC
  have hj := (three_perp T hl ha hf hd al fl dl)
  have hz := three_point T hu hf hv uO fO vO
  have hr := three_point T hu hw hv uO wO vO
  have hk := three_point T hw hf hu wO fO uO
  have hlu := refl_conj' T hu hl
  have hlv := refl_conj' T hv hl
  have hn := three_point T hlu hw hd (x := D) (by simp [lu, uu]) wD dD
  have pr := rev3 T hu ha hl hp.2.1
  have jr := rev3 T ha hf hd hj.1.2.1
  have rr := rev3 T hu hw hv hr.2.1
  have h1 : u * a * l * (a * f * d) * (l * d * v) = u * f * v := by
    ext x; simp [la, ld, lf, ll, aa, dd]
  have h2 : u * l * u * w * d * (a * f * d) * (u * a * l) = u * l * u * (w * f * u) * (u * l * u) := by
    rw [pr, jr]; ext x; simp [la, aa, dd, uu]
  have hne : u * a * l ≠ a * f * d := by
    intro h
    have e : a * f * d = a := perp_unique T hl hj.1 ha hj.2 al (x := B)
      (by rw [← h]; simp [lB, aB, uB]) aB
    have e2 : u D = l D := by
      have := congrArg (fun g : Equiv.Perm X => g (l (a D))) (h.trans e)
      simpa [la, ll, aa] using this
    apply lD
    rw [e2, ll] at lu; exact lu.symm
  have hs := pencil T hp hn hq hj.1 hz h1 (by rw [h2]; exact refl_conj' T hlu hk) hne
  have e3 : u * a * l * (u * l * u * w * d) * (l * d * v) = a * (u * w * v) * (v * l * v) := by
    rw [pr]; ext x; simp [la, ld, ll, dd, uu, vv]
  rw [e3] at hs
  have hs' := rev3 T ha hr hlv hs
  have key : a (u (w (v A))) = v (l (v (u (w (v A))))) := by
    have := congrArg (fun g : Equiv.Perm X => g A) hs'
    simpa [lv, vv, aA] using this
  have hav : a ≠ v * l * v := by
    intro h
    have aC : a C = C := by rw [h]; simp [vC, lC]
    exact al.2 (refl_line_unique T ha hl hBC aB aC lB lC)
  have f1 : a (u (w (v A))) = u (w (v A)) := agree_fix T ha hlv hav (by simpa using key)
  have rA : u (w (v A)) = A :=
    share T ha hlv hav f1 aA (by simpa using key.symm.trans f1) (by simp [lv, vv])
  have rA' : w (u A) = v A := by
    have := congrArg (fun g : Equiv.Perm X => g A) rr
    simp only [Equiv.Perm.mul_apply] at this
    rw [rA] at this
    rw [congrArg v this, vv]
  have c1 : T.congruent D (v A) D (u A) := by
    have := hw.1 D (u A); rwa [wD, rA'] at this
  have c2 : T.congruent D (u A) (u D) A := by
    have := cong_symm T (hu.1 D (u A)); rwa [uu] at this
  exact cong_symm T (cong_right_comm T (cong_trans T c1 c2))

theorem angle_bis {B C D : X} (hD : ¬ Col T B C D) :
    ∃ (u : Equiv.Perm X) (N : X), Refl T u ∧ u B = B ∧ Col T B C (u D) ∧
      T.congruent B (u D) B D ∧ T.bet C N D ∧ u N = N := by
  obtain ⟨s, hs, hsB⟩ := ne_grow T C B
  obtain ⟨P, hP, cP⟩ := T.segmentConstruction s B B D
  have hray := ray_connected T s B C P hsB.symm (bet_symm T hs) hP
  have col : Col T B C P := by
    rcases hray with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (bet_symm T h))
  have hDP : D ≠ P := by rintro rfl; exact hD col
  obtain ⟨u, hu, uD⟩ := bis_exists T hDP
  have uP : u P = D := by rw [← uD, refl_app T hu]
  have uB : u B = B := by
    rw [fix_iff T hu (q := D) (by rw [uD]; exact hDP.symm), uD]; exact cong_symm T cP
  rcases hray with h | h
  · obtain ⟨K, hK⟩ := exists_midpoint T D P
    have uK := swap_mid T hu.1 uD uP hK
    obtain ⟨N, h1, h2⟩ := T.innerPasch B D P C K h hK.1
    exact ⟨u, N, hu, uB, uD ▸ col, uD ▸ cP, h1, bet_fix T hu.1 uK uB h2⟩
  · obtain ⟨K, hK⟩ := exists_midpoint T C (u C)
    have uK := swap_mid T hu.1 rfl (refl_app T hu C) hK
    have h' := iso_bet T hu.1 h
    rw [uB, uP] at h'
    obtain ⟨N, h1, h2⟩ := T.innerPasch B C (u C) D K h' hK.1
    exact ⟨u, N, hu, uB, uD ▸ col, uD ▸ cP, bet_symm T h1, bet_fix T hu.1 uK uB h2⟩

theorem perp_right {a l : Equiv.Perm X} (ha : Refl T a) (hl : Refl T l) (al : Perp a l)
    {A B W : X} (aA : a A = A) (aB : a B = B) (lB : l B = B) (lW : l W = W) :
    RightAngle T A B W := by
  have h1 : T.congruent A W A (a W) := by have := cong_symm T (ha.1 A W); rwa [aA] at this
  by_cases h : a W = W
  · obtain rfl := share T ha hl al.2 aB h lB lW
    exact rightAngle_zero_right T A B
  · have h2 : T.congruent B W B (a W) := by have := cong_symm T (ha.1 B W); rwa [aB] at this
    have h3 := line_circle T hl lB lW (by rw [← perp_app al, lW]) (Ne.symm h) h2
    exact ⟨a W, h3.1, h3.2, h1⟩

/-- All points of the configuration, and the comparison. -/
theorem config {B C : X} (hBC : B ≠ C) {a c : Segment X} (ha0 : a.1 ≠ a.2) (hc0 : c.1 ≠ c.2) :
    ∃ A D P Q : X, RightAngle T A B C ∧ RightAngle T A B P ∧ RightAngle T D C B ∧
      RightAngle T D C Q ∧ T.congruent B A a.1 a.2 ∧ T.congruent C D c.1 c.2 ∧
      T.congruent B P B D ∧ T.congruent C Q C A ∧ T.congruent A P D Q := by
  obtain ⟨l, hl, lB, lC⟩ := line_exists T hBC
  obtain ⟨r, hr, rl, rB⟩ := perp_exists T hl B
  obtain ⟨y, hyB, ry⟩ := on_line T hr B
  obtain ⟨A, hA, cA⟩ := T.segmentConstruction y B a.1 a.2
  have rA : r A = A := col_fix T hr.1 hyB ry rB (Or.inl hA)
  have hAB : A ≠ B := by
    rintro rfl; exact ha0 (T.congruenceIdentity _ _ _ (cong_symm T cA))
  have lA : l A ≠ A := fun h => hAB (share T hr hl rl.2 rA rB h lB)
  obtain ⟨e, he, eB⟩ := bis_exists T hBC
  have eC : e C = B := by rw [← eB, refl_app T he]
  have el := bis_perp T he hl hBC lB lC eB
  have ll := refl_app T hl
  have ee := refl_app T he
  have hh (x : X) : e (l (e (l x))) = x := by rw [← perp_app el, ee, ll]
  obtain ⟨D, hD, cD⟩ := T.segmentConstruction (e (l A)) C c.1 c.2
  have hd := refl_conj' T he hr
  have dl := perp_conj T he el rl
  have dC : (e * r * e) C = C := by simp [eC, rB, eB]
  have dS : (e * r * e) (e (l A)) = e (l A) := by simp [ee, perp_app rl, rA]
  have hSC : e (l A) ≠ C := by
    intro h; exact hAB (l.injective (e.injective (by rw [h, lB, eB])))
  have dD : (e * r * e) D = D := col_fix T hd.1 hSC dS dC (Or.inl hD)
  have hDC : D ≠ C := by
    rintro rfl; exact hc0 (T.congruenceIdentity _ _ _ (cong_symm T cD))
  have lD : l D ≠ D := fun h => hDC (share T hd hl dl.2 dD dC h lC)
  obtain ⟨u, N, hu, uB, uD, cP, hN, uN⟩ := angle_bis T
    (fun h => lD (col_fix T hl.1 hBC lB lC h))
  obtain ⟨v, M, hv, vC, vA, cQ, hM, vM⟩ := angle_bis T
    (fun h => lA (col_fix T hl.1 hBC.symm lC lB h))
  have lP := col_fix T hl.1 hBC lB lC uD
  have lQ := col_fix T hl.1 hBC.symm lC lB vA
  -- the common point of `u` and `v`
  obtain ⟨E, hE⟩ := exists_midpoint T B C
  have eE := swap_mid T he.1 eB eC hE
  have lE := bet_fix T hl.1 lB lC hE.1
  have iel := iso_mul T he.1 hl.1
  have through (x : X) : T.bet x E (e (l x)) := by
    obtain ⟨k, hk⟩ := exists_midpoint T x (e (l x))
    have h1 : e (l k) = k := swap_mid T iel rfl (hh x) hk
    have h2 : e k = l k := by rw [← h1, ee, h1]
    have h3 := agree_fix T he hl el.2 h2
    rw [← share T he hl el.2 h3 eE (h2 ▸ h3) lE]; exact hk.1
  have b1 : T.bet C (e (l M)) (e (l A)) := by
    have := iso_bet T iel hM; simpa [lB, eB] using this
  have b2 : T.bet (e (l M)) C N := bet_inner T (bet_backwards T (bet_symm T b1) hD) hN
  have b3 : T.bet M B (e (l N)) := by
    have := iso_bet T iel b2; simpa [lC, eC, hh] using this
  obtain ⟨x, x1, x2⟩ := T.innerPasch M N (e (l M)) E C (through M) (bet_symm T b2)
  obtain ⟨z, z1, z2⟩ := T.innerPasch N M (e (l N)) E B (through N) b3
  obtain ⟨O, o1, o2⟩ := T.innerPasch M N E z x (bet_symm T z1) (bet_symm T x1)
  have uO := bet_fix T hu.1 (bet_fix T hu.1 uB uN z2) uN o1
  have vO := bet_fix T hv.1 (bet_fix T hv.1 vC vM x2) vM o2
  exact ⟨A, D, u D, v A, perp_right T hr hl rl rA rB lB lC, perp_right T hr hl rl rA rB lB lP,
    perp_right T hd hl dl dD dC lC lB, perp_right T hd hl dl dD dC lC lQ, cA, cD, cP, cQ,
    compare T hl hr hd hu hv rl dl hBC lB lC rB dC rA dD lD uB lP vC lQ uO vO⟩

theorem hyp_congr {a b d a' b' : Segment X} (ha : CongruentSegments T a a')
    (hb : CongruentSegments T b b') (h : Hypotenuse T a b d) : Hypotenuse T a' b' d := by
  obtain ⟨x, y, z, h1, h2, h3, h4⟩ := h
  exact ⟨x, y, z, h1, cong_trans T (cong_symm T ha) h2, cong_trans T (cong_symm T hb) h3, h4⟩

theorem assoc {a b c ab bc left right : Segment X} (h1 : Hypotenuse T a b ab)
    (h2 : Hypotenuse T ab c left) (h3 : Hypotenuse T b c bc) (h4 : Hypotenuse T a bc right) :
    CongruentSegments T left right := by
  have re (s : Segment X) : CongruentSegments T s s := cong_refl T _ _
  by_cases ha : a.1 = a.2
  · exact cong_trans T (hypotenuse_unique T (hyp_congr T (hypotenuse_zero_left T ha h1) (re c) h2) h3)
      (cong_symm T (hypotenuse_zero_left T ha h4))
  by_cases hb : b.1 = b.2
  · exact hypotenuse_unique T (hyp_congr T (hypotenuse_zero_right T hb h1) (re c) h2)
      (hyp_congr T (re a) (hypotenuse_zero_left T hb h3) h4)
  by_cases hc : c.1 = c.2
  · exact cong_trans T (hypotenuse_zero_right T hc h2)
      (hypotenuse_unique T h1 (hyp_congr T (re a) (hypotenuse_zero_right T hc h3) h4))
  obtain ⟨A, D, P, Q, r1, r2, r3, r4, cA, cD, cP, cQ, fin⟩ := config T hb (a := a) (c := c) ha hc
  have k1 : Hypotenuse T a b (b.2, A) :=
    ⟨A, b.1, b.2, r1, cong_right_comm T (cong_symm T cA), cong_refl T _ _, cong_left_comm T (cong_refl T _ _)⟩
  have k3 : Hypotenuse T b c (b.1, D) :=
    hypotenuse_comm T ⟨D, b.2, b.1, r3, cong_right_comm T (cong_symm T cD),
      cong_right_comm T (cong_refl T _ _), cong_right_comm T (cong_refl T _ _)⟩
  have k2 : Hypotenuse T (b.2, A) c (D, Q) :=
    hypotenuse_comm T ⟨D, b.2, Q, r4, cong_right_comm T (cong_symm T cD), cong_symm T cQ, cong_refl T _ _⟩
  have k4 : Hypotenuse T a (b.1, D) (A, P) :=
    ⟨A, b.1, P, r2, cong_right_comm T (cong_symm T cA), cong_symm T cP, cong_refl T _ _⟩
  have e1 := hypotenuse_unique T (hyp_congr T (hypotenuse_unique T h1 k1) (re c) h2) k2
  have e2 := hypotenuse_unique T (hyp_congr T (re a) (hypotenuse_unique T h3 k3) h4) k4
  exact cong_trans T e1 (cong_trans T (cong_symm T fin) (cong_symm T e2))

end Main2

section Sides
variable {X : Type u} (T : TarskiPlane X)

abbrev Mid (a m b : X) : Prop := T.bet a m b ∧ T.congruent a m m b

/-- The segment `U V` meets the axis of `n`. -/
def Meets (n : Equiv.Perm X) (U V : X) : Prop := ∃ x, T.bet U x V ∧ n x = x

theorem meets_symm {n : Equiv.Perm X} {U V : X} (h : Meets T n U V) : Meets T n V U := by
  obtain ⟨x, h1, h2⟩ := h; exact ⟨x, bet_symm T h1, h2⟩

theorem half_bet {o a b c a' b' c' : X} (ha : Mid T a o a') (hb : Mid T b o b') (hc : Mid T c o c')
    (h : T.bet a b c) : T.bet a' b' c' :=
  congr_bet T h (halfturn_iso T ha hb) (halfturn_iso T hb hc) (halfturn_iso T ha hc)

theorem dich_core {n : Equiv.Perm X} (hn : Refl T n) {U V r q o U' : X}
    (nr : n r = r) (nq : n q = q) (ho : Mid T r o q) (hU : Mid T U o U')
    (h : T.bet q V U' ∨ T.bet q U' V) : Meets T n U V := by
  have no : n o = o := bet_fix T hn.1 nr nq ho.1
  rcases h with h | h
  · obtain ⟨x, h1, h2⟩ := T.innerPasch U q U' o V hU.1 h
    exact ⟨x, bet_symm T h2, bet_fix T hn.1 no nq h1⟩
  · obtain ⟨V', hV⟩ := reflect_exists T V o
    have h' : T.bet r U V' := half_bet T (revmid T ho) (revmid T hU) hV h
    obtain ⟨x, h1, h2⟩ := T.innerPasch V r V' o U hV.1 h'
    exact ⟨x, h2, bet_fix T hn.1 no nr h1⟩

theorem mid_fix {n : Equiv.Perm X} (hn : Refl T n) (U : X) :
    ∃ r, n r = r ∧ Mid T U r (n U) := by
  obtain ⟨r, hr⟩ := exists_midpoint T U (n U)
  exact ⟨r, swap_mid T hn.1 rfl (refl_app T hn U) hr, hr⟩

theorem iso_fix {n : Equiv.Perm X} (hn : Refl T n) {w : X} (hw : n w = w) (U : X) :
    T.congruent w U w (n U) := by
  have := cong_symm T (hn.1 w U); rwa [hw] at this

/-- Every point sees any other point, or its mirror image, across the axis. -/
theorem dichotomy {n : Equiv.Perm X} (hn : Refl T n) (U V : X) :
    Meets T n U V ∨ Meets T n U (n V) := by
  by_cases nV : n V = V
  · exact Or.inl ⟨V, bet_refl_right T U V, nV⟩
  obtain ⟨r, nr, hr⟩ := mid_fix T hn U
  obtain ⟨q, nq, hq⟩ := mid_fix T hn V
  obtain ⟨o, ho⟩ := exists_midpoint T r q
  have no : n o = o := bet_fix T hn.1 nr nq ho.1
  obtain ⟨U', hU⟩ := reflect_exists T U o
  obtain ⟨W', hW⟩ := reflect_exists T (n U) o
  have hq' : Mid T U' q W' :=
    ⟨half_bet T hU ho hW hr.1, cong_trans T (cong_symm T (halfturn_iso T hU ho))
      (cong_trans T hr.2 (halfturn_iso T ho hW))⟩
  obtain ⟨w, hwq, nw⟩ := on_line T hn q
  have hw' : RightAngle T U' q w := by
    obtain ⟨z, hz⟩ := reflect_exists T w o
    have nz : n z = z := by
      by_cases e : w = o
      · subst e
        have := T.congruenceIdentity w z w (cong_symm T hz.2)
        rw [← this]; exact nw
      · exact col_fix T hn.1 e nw no (Or.inl hz.1)
    refine rightAngle_symm T ⟨W', hq'.1, hq'.2, ?_⟩
    exact cong_trans T (halfturn_iso T hz (revmid T hU)) (cong_trans T (iso_fix T hn nz U)
      (cong_symm T (halfturn_iso T hz (revmid T hW))))
  have hv' : RightAngle T V q w := rightAngle_symm T ⟨n V, hq.1, hq.2, iso_fix T hn nw V⟩
  have Vq : V ≠ q := by rintro rfl; exact nV nq
  rcases rightAngle_perp_col T hwq hw' hv' with h | h | h
  · exact Or.inl (dich_core T hn nr nq ho hU (Or.inl (bet_symm T h)))
  · have h2 := ray_connected T V q (n V) U' Vq hq.1 h
    exact Or.inr (dich_core T hn nr nq ho hU h2)
  · exact Or.inl (dich_core T hn nr nq ho hU (Or.inr h))

/-- An axis cannot meet the three sides of a triangle whose vertices are off the axis. -/
theorem three_core {n : Equiv.Perm X} (hn : Refl T n) {P A B x y w : X}
    (nA : n A ≠ A) (nB : n B ≠ B) (nP : n P ≠ P)
    (nx : n x = x) (ny : n y = y) (nw : n w = w)
    (hx : T.bet A x P) (hy : T.bet B y P) (hw : T.bet A w B) (h : T.bet x w y) : False := by
  obtain ⟨q, h1, h2⟩ := T.innerPasch A B P x y hx hy
  -- q in [x,B], [y,A]
  obtain ⟨r, h3, h4⟩ := T.innerPasch x A B q w h1 hw
  -- r in [q,A], [w,x]
  have nr : n r = r := bet_fix T hn.1 nw nx h4
  have h5 : T.bet y r A := bet_inside T h2 h3
  have ry : r = y := by
    by_contra e
    exact nA (col_fix T hn.1 (Ne.symm e) ny nr (Or.inl h5))
  subst ry
  have wy : w = r := T.betweennessIdentity _ _ (bet_backwards T h (bet_symm T h4))
  subst wy
  have Bw : B ≠ w := by rintro rfl; exact nB ny
  have hr := ray_connected T B w A P Bw (bet_symm T hw) hy
  by_cases xw : x = w
  · subst xw
    rcases hr with h6 | h6
    · exact nA (by rw [T.betweennessIdentity _ _ (bet_backwards T (bet_symm T h6) (bet_symm T hx))]; exact nx)
    · exact nP (by rw [T.betweennessIdentity _ _ (bet_backwards T (bet_symm T h6) hx)]; exact nx)
  · have cA : Col T w A P := by
      rcases hr with h6 | h6
      · exact Or.inl h6
      · exact Or.inr (Or.inl (bet_symm T h6))
    by_cases AP : A = P
    · subst AP
      exact nA (by rw [T.betweennessIdentity _ _ hx]; exact nx)
    have cw : Col T A P w := col_rot T cA
    have cx : Col T A P x := Or.inr (Or.inl (bet_symm T hx))
    exact nA (col_fix T hn.1 xw nx ny (col_trans T AP cx cw (col_triv13 T A P)))

theorem exclusive {n : Equiv.Perm X} (hn : Refl T n) {A C : X} (nA : n A ≠ A) (nC : n C ≠ C)
    (h1 : Meets T n A C) (h2 : Meets T n (n A) C) : False := by
  obtain ⟨m, nm, hm⟩ := mid_fix T hn A
  obtain ⟨i, hi, ni⟩ := h1
  obtain ⟨j, hj, nj⟩ := h2
  have nA' : n (n A) ≠ n A := fun h => nA (n.injective h)
  rcases fix_col T hn ni nj nm with h | h | h
  · exact three_core T hn nC nA' nA ni nm nj (bet_symm T hi) (bet_symm T hm.1) (bet_symm T hj) h
  · exact three_core T hn nA' nA nC nj ni nm hj hi (bet_symm T hm.1) h
  · exact three_core T hn nA nC nA' nm nj ni hm.1 (bet_symm T hj) hi h

/-- Points of one ray from a point of the axis lie on the same side. -/
theorem ray_side {n : Equiv.Perm X} (hn : Refl T n) {O A B C : X} (nO : n O = O)
    (nA : n A ≠ A) (h : T.bet O A B ∨ T.bet O B A) (hm : Meets T n A C) : Meets T n B C := by
  have shrink {A B C : X} (h : T.bet O B A) (hm : Meets T n A C) : Meets T n B C := by
    obtain ⟨i, hi, ni⟩ := hm
    obtain ⟨x, h1, h2⟩ := T.innerPasch O C A B i h (bet_symm T hi)
    exact ⟨x, h1, bet_fix T hn.1 ni nO h2⟩
  rcases h with h | h
  · by_cases nC : n C = C
    · exact ⟨C, bet_refl_right T B C, nC⟩
    rcases dichotomy T hn C B with k | k
    · exact meets_symm T k
    · have h' := iso_bet T hn.1 h
      rw [nO] at h'
      exact (exclusive T hn nA nC hm (shrink h' (meets_symm T k))).elim
  · exact shrink h hm

end Sides

section Leg
variable {X : Type u} (T : TarskiPlane X)

theorem fix_of_bis {s : Equiv.Perm X} (hs : Refl T s) {p q x : X} (hpq : p ≠ q) (h : s p = q)
    (hx : T.congruent x p x q) : s x = x := by
  rw [fix_iff T hs (q := p) (by rw [h]; exact hpq.symm), h]; exact hx

theorem perp_mul {k n u : Equiv.Perm X} (hu : Refl T u) (h : Perp n k) :
    Perp (u * n * u) (u * k * u) := by
  have e : u * u = 1 := hu.2.1
  refine ⟨?_, ?_⟩
  · calc u * n * u * (u * k * u) = u * n * (u * u) * k * u := by group
      _ = u * (n * k) * u := by rw [e]; group
      _ = u * (k * n) * u := by rw [h.1]
      _ = u * k * (u * u) * n * u := by rw [e]; group
      _ = u * k * u * (u * n * u) := by group
  · intro h'
    apply h.2
    have : u * (u * n * u) * u = u * (u * k * u) * u := by rw [h']
    calc n = (u * u) * n * (u * u) := by rw [e]; group
      _ = u * (u * n * u) * u := by group
      _ = u * (u * k * u) * u := this
      _ = (u * u) * k * (u * u) := by group
      _ = k := by rw [e]; group

/-- Two different lines perpendicular to a third one do not meet. -/
theorem no_common {k n s : Equiv.Perm X} (hk : Refl T k) (hn : Refl T n) (hs : Refl T s)
    (h1 : Perp n k) (h2 : Perp s k) (hne : n ≠ s) {x : X} (nx : n x = x) (sx : s x = x) : False :=
  hne (perp_unique T hk hn hs h1 h2 nx sx)

/-- In a right triangle no hypotenuse is cut off strictly inside a leg. -/
theorem leg_core {a v c k : X} (h : RightAngle T a v c) (av : a ≠ v) (cv : c ≠ v)
    (hk : T.bet a k v) (kv : k ≠ v) (ak : a ≠ k) (e : T.congruent a k a c) : False := by
  obtain ⟨l, hl, la, lv⟩ := line_exists T av
  have lk : l k = k := bet_fix T hl.1 la lv hk
  obtain ⟨n, hn, nl, nk⟩ := perp_exists T hl k
  have offn {x : X} (lx : l x = x) (xk : x ≠ k) : n x ≠ x := fun h =>
    xk (share T hn hl nl.2 h nk lx lk)
  have lc : l c ≠ c := fun h' => by
    rcases rightAngle_col_eq T h (fix_col T hl la lv h') with h | h
    · exact av h
    · exact cv h
  have kc : k ≠ c := by rintro rfl; exact lc lk
  -- the line v c does not meet n
  have novc {x : X} (hx : T.bet v x c) (nx : n x = x) : False := by
    have h1 : RightAngle T x k v := perp_right T hn hl nl nx nk lk lv
    have h2 : RightAngle T k v x := by
      have h3 : RightAngle T a v x := by
        exact rightAngle_symm T (rightAngle_col_left T cv (Or.inr (Or.inl hx)) (rightAngle_symm T h))
      exact rightAngle_col_left T av (Or.inr (Or.inl (bet_symm T hk))) h3
    exact kv (rightAngle_no_two T h1 (rightAngle_symm T h2))
  have nc : n c ≠ c := fun h' => novc (bet_refl_right T v c) h'
  have hv : T.bet v k (n v) :=
    (line_circle T hl lk lv (by rw [← perp_app nl, lv]) (offn lv kv.symm).symm (iso_fix T hn nk v)).1
  have m1 : Meets T n (n v) c := by
    rcases dichotomy T hn c v with ⟨x, h1, h2⟩ | h
    · exact (novc (bet_symm T h1) h2).elim
    · exact meets_symm T h
  have m2 : Meets T n a c := ray_side T hn nk (fun h => offn lv kv.symm (n.injective h))
    (ray_connected T v k (n v) a kv.symm hv (bet_symm T hk)) m1
  obtain ⟨K, hK⟩ := exists_midpoint T k c
  have Kk : K ≠ k := by
    rintro rfl; exact kc (T.congruenceIdentity _ _ _ (cong_symm T hK.2))
  have lK : l K ≠ K := fun h' => lc (col_fix T hl.1 Kk.symm lk h' (Or.inl hK.1))
  have m3 : Meets T n K a :=
    ray_side T hn nk nc (Or.inr hK.1) (meets_symm T m2)
  have nK : n K ≠ K := fun h' => nc (col_fix T hn.1 Kk.symm nk h' (Or.inl hK.1))
  -- the axis s of k c passes through a and K
  obtain ⟨s, hs, sk⟩ := bis_exists T kc
  have sa : s a = a := fix_of_bis T hs kc sk e
  have sK : s K = K := fix_of_bis T hs kc sk (cong_left_comm T hK.2)
  -- copy K to the ray k a
  obtain ⟨t, ht, tk⟩ := ne_grow T a k
  obtain ⟨K', hK', eK⟩ := T.segmentConstruction t k k K
  have ray := ray_connected T t k K' a tk.symm hK' (bet_symm T ht)
  have lK' : l K' = K' := by
    refine col_fix T hl.1 ak la lk ?_
    rcases ray with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (bet_symm T h))
  have KK : K ≠ K' := by rintro rfl; exact lK lK'
  have K'k : K' ≠ k := by
    rintro rfl; exact Kk (T.congruenceIdentity _ _ _ (cong_symm T eK)).symm
  obtain ⟨u, hu, uK⟩ := bis_exists T KK
  have uK' : u K' = K := by rw [← uK, refl_app T hu]
  have uk : u k = k := fix_of_bis T hu KK uK (cong_symm T eK)
  obtain ⟨g, hg, gk, gK⟩ := line_exists T Kk.symm
  have gc : g c = c := col_fix T hg.1 Kk.symm gk gK (Or.inl hK.1)
  have el : u * l * u = g := refl_line_unique T (refl_conj' T hu hl) hg Kk.symm
    (by simp [uk, lk]) (by simp [uK, lK', uK']) gk gK
  have hm := refl_conj' T hu hn
  have mg : Perp (u * n * u) g := el ▸ perp_mul T hu nl
  have sg : Perp s g := bis_perp T hs hg kc gk gc sk
  have ray' : T.bet k K (u a) ∨ T.bet k (u a) K := by
    rcases ray with h | h
    · left; have := iso_bet T hu.1 h; rwa [uk, uK'] at this
    · right; have := iso_bet T hu.1 h; rwa [uk, uK'] at this
  have m4 : Meets T n (u a) a := ray_side T hn nk nK ray' m3
  have m5 : Meets T n K' (u a) :=
    ray_side T hn nk (offn la ak) ray.symm (meets_symm T m4)
  obtain ⟨x, hx, nx⟩ := m5
  have hx' := iso_bet T hu.1 hx
  rw [uK', refl_app T hu] at hx'
  refine no_common T hg hm hs mg sg ?_ (x := u x) (by simp [refl_app T hu, nx])
    (bet_fix T hs.1 sK sa hx')
  intro h'
  have : (u * n * u) k = k := by simp [uk, nk]
  rw [h', sk] at this
  exact kc this.symm

end Leg

section Lengths
variable {X : Type u} {T : TarskiPlane X} {L : Type u} [AddCancelCommMonoid L] [LinearOrder L]
  [IsOrderedCancelAddMonoid L]

/-- Lengths of segments as elements of an ordered monoid. -/
structure Len (T : TarskiPlane X) (L : Type u) [AddCancelCommMonoid L] [LinearOrder L] where
  d : X → X → L
  D : ∀ a b c e : X, T.congruent a b c e ↔ d a b = d c e
  rev : ∀ a b : X, d a b = d b a
  surj : ∀ t : L, ∃ a b : X, d a b = t
  nn : ∀ a b : X, 0 ≤ d a b
  dz : ∀ a : X, d a a = 0
  sum : ∀ a b c : X, T.bet a b c → d a b + d b c = d a c

variable (M : Len T L)

omit [IsOrderedCancelAddMonoid L] in
theorem Len.eq0 {a b : X} (h : M.d a b = 0) : a = b :=
  T.congruenceIdentity a b b ((M.D ..).2 (h.trans (M.dz b).symm))

theorem Len.le1 {a b c : X} (h : T.bet a b c) : M.d a b ≤ M.d a c := by
  rw [← M.sum a b c h]; exact le_add_of_nonneg_right (M.nn ..)

theorem Len.le2 {a b c : X} (h : T.bet a b c) : M.d b c ≤ M.d a c := by
  rw [← M.sum a b c h]; exact le_add_of_nonneg_left (M.nn ..)

theorem Len.cut {a v p q : X} (h : M.d p q ≤ M.d a v) : ∃ k, T.bet a k v ∧ M.d a k = M.d p q := by
  obtain ⟨t, ht, at'⟩ := ne_grow T v a
  obtain ⟨k, hk, e⟩ := T.segmentConstruction t a p q
  have e := (M.D ..).1 e
  rcases ray_connected T t a k v at'.symm hk (bet_symm T ht) with h1 | h1
  · exact ⟨k, h1, e⟩
  · have h2 : M.d a v = M.d a k := le_antisymm (M.le1 h1) (e ▸ h)
    have h3 := M.sum a v k h1
    rw [h2] at h3
    obtain rfl := M.eq0 (add_eq_left.1 h3)
    exact ⟨v, bet_refl_right T a v, e⟩

theorem Len.leg {a v c : X} (h : RightAngle T a v c) : M.d a v ≤ M.d a c := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have av : a ≠ v := by rintro rfl; rw [M.dz] at hlt; exact absurd (M.nn a c) (not_le.2 hlt)
  have cv : c ≠ v := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨k, hk, e⟩ := M.cut hlt.le
  have kv : k ≠ v := by rintro rfl; exact absurd e.symm hlt.ne
  have ak : a ≠ k := by
    rintro rfl
    rw [M.dz] at e
    obtain rfl := M.eq0 e.symm
    rcases rightAngle_col_eq T h (col_triv13 T a v) with h | h <;> exact av h
  exact leg_core T h av cv hk kv ak ((M.D ..).2 e)

theorem right_foot {g : Equiv.Perm X} (hg : Refl T g) (b : X) :
    ∃ r, g r = r ∧ ∀ w, g w = w → RightAngle T w r b := by
  obtain ⟨r, h1, h2⟩ := mid_fix T hg b
  exact ⟨r, h1, fun w hw => ⟨g b, h2.1, h2.2, iso_fix T hg hw b⟩⟩

theorem Len.tri (a b c : X) : M.d a c ≤ M.d a b + M.d b c := by
  by_cases ac : a = c
  · subst ac; rw [M.dz]; exact add_nonneg (M.nn ..) (M.nn ..)
  obtain ⟨g, hg, ga, gc⟩ := line_exists T ac
  obtain ⟨r, gr, hr⟩ := right_foot hg b
  have h1 := M.leg (hr a ga)
  have h2 := M.leg (hr c gc)
  rw [M.rev c r, M.rev c b] at h2
  rcases fix_col T hg ga gc gr with h | h | h
  · exact (M.le1 h).trans (h1.trans (le_add_of_nonneg_right (M.nn ..)))
  · rw [← M.sum a r c (bet_symm T h)]; exact add_le_add h1 h2
  · exact (M.le2 h).trans (h2.trans (le_add_of_nonneg_left (M.nn ..)))

omit [IsOrderedCancelAddMonoid L] in
theorem Len.along {g : Equiv.Perm X} (hg : Refl T g) {f : X} (gf : g f = f) (t : L) :
    ∃ w, g w = w ∧ M.d f w = t := by
  obtain ⟨p, q, rfl⟩ := M.surj t
  obtain ⟨y, yf, gy⟩ := on_line T hg f
  obtain ⟨w, h1, h2⟩ := T.segmentConstruction y f p q
  exact ⟨w, col_fix T hg.1 yf gy gf (Or.inl h1), (M.D ..).1 h2⟩

omit [IsOrderedCancelAddMonoid L] in
theorem Len.rise {g : Equiv.Perm X} (hg : Refl T g) {f : X} (gf : g f = f) (t : L) :
    ∃ z, M.d f z = t ∧ ∀ w, g w = w → RightAngle T w f z := by
  obtain ⟨h, hh, hp, hf⟩ := perp_exists T hg f
  obtain ⟨z, hz, e⟩ := M.along hh hf t
  exact ⟨z, e, fun w gw => rightAngle_symm T (perp_right T hh hg hp hz hf gf gw)⟩

omit [IsOrderedCancelAddMonoid L] in
theorem Len.exR (u v : L) : ∃ a b c, RightAngle T a b c ∧ M.d a b = u ∧ M.d b c = v := by
  obtain ⟨i, _⟩ := T.lowerDimension
  obtain ⟨j, _, ij⟩ := ne_grow T i i
  obtain ⟨g, hg, gi, _⟩ := line_exists T ij
  obtain ⟨w, gw, e⟩ := M.along hg gi u
  obtain ⟨z, e', h⟩ := M.rise hg gi v
  exact ⟨w, i, z, h w gw, by rw [M.rev, e], e'⟩

/-- The hypotenuse operation on lengths. -/
noncomputable def Len.H (u v : L) : L :=
  M.d (M.exR u v).choose (M.exR u v).choose_spec.choose_spec.choose

omit [IsOrderedCancelAddMonoid L] in
theorem Len.hyp {a b c : X} (h : RightAngle T a b c) : M.d a c = M.H (M.d a b) (M.d b c) := by
  have s := (M.exR (M.d a b) (M.d b c)).choose_spec.choose_spec.choose_spec
  exact (M.D ..).1 (rightAngle_hyp_unique T h s.1 ((M.D ..).2 s.2.1.symm) ((M.D ..).2 s.2.2.symm))

omit [IsOrderedCancelAddMonoid L] in
theorem Len.comm (u v : L) : M.H u v = M.H v u := by
  obtain ⟨a, b, c, h, rfl, rfl⟩ := M.exR u v
  rw [← M.hyp h, M.rev a c, M.hyp (rightAngle_symm T h), M.rev c b, M.rev b a]

omit [IsOrderedCancelAddMonoid L] in
theorem Len.H0 (u : L) : M.H u 0 = u := by
  obtain ⟨a, b, rfl⟩ := M.surj u
  have := M.hyp (rightAngle_zero_right T a b)
  rw [M.dz] at this; exact this.symm

omit [IsOrderedCancelAddMonoid L] in
theorem Len.toHyp {s t r : Segment X} (h : M.d r.1 r.2 = M.H (M.d s.1 s.2) (M.d t.1 t.2)) :
    Hypotenuse T s t r := by
  obtain ⟨a, b, c, k, h1, h2⟩ := M.exR (M.d s.1 s.2) (M.d t.1 t.2)
  refine ⟨a, b, c, k, (M.D ..).2 h1.symm, (M.D ..).2 h2.symm, (M.D ..).2 ?_⟩
  rw [h, M.hyp k, h1, h2]

omit [IsOrderedCancelAddMonoid L] in
theorem Len.assoc (u v w : L) : M.H (M.H u v) w = M.H u (M.H v w) := by
  have seg (t : L) : ∃ s : Segment X, M.d s.1 s.2 = t := by
    obtain ⟨a, b, h⟩ := M.surj t; exact ⟨(a, b), h⟩
  obtain ⟨a, ha⟩ := seg u
  obtain ⟨b, hb⟩ := seg v
  obtain ⟨c, hc⟩ := seg w
  obtain ⟨ab, hab⟩ := seg (M.H u v)
  obtain ⟨bc, hbc⟩ := seg (M.H v w)
  obtain ⟨l, hl⟩ := seg (M.H (M.H u v) w)
  obtain ⟨r, hr⟩ := seg (M.H u (M.H v w))
  have := OMA.CC432963.assoc T (M.toHyp (s := a) (t := b) (r := ab) (by rw [ha, hb, hab]))
    (M.toHyp (s := ab) (t := c) (r := l) (by rw [hab, hc, hl]))
    (M.toHyp (s := b) (t := c) (r := bc) (by rw [hb, hc, hbc]))
    (M.toHyp (s := a) (t := bc) (r := r) (by rw [ha, hbc, hr]))
  rw [← hl, ← hr]; exact (M.D ..).1 this

omit [IsOrderedCancelAddMonoid L] in
theorem Len.swap (u v w : L) : M.H (M.H u v) w = M.H (M.H u w) v := by
  rw [M.assoc, M.comm v w, ← M.assoc]

theorem Len.leH (u v : L) : u ≤ M.H u v := by
  obtain ⟨a, b, c, h, rfl, rfl⟩ := M.exR u v
  rw [← M.hyp h]; exact M.leg h

omit [IsOrderedCancelAddMonoid L] in
theorem Len.H_eq {u x : L} (h : M.H u x = u) : x = 0 := by
  obtain ⟨a, v, c, k, rfl, rfl⟩ := M.exR u x
  rw [← M.hyp k] at h
  by_cases vc : v = c
  · subst vc; exact M.dz v
  obtain ⟨m, hm⟩ := exists_midpoint T v c
  have h1 : RightAngle T a m v := ⟨c, hm.1, hm.2, (M.D ..).2 h.symm⟩
  have h2 : RightAngle T a v m := rightAngle_symm T (rightAngle_col_left T (Ne.symm vc)
    (Or.inr (Or.inl hm.1)) (rightAngle_symm T k))
  obtain rfl := rightAngle_no_two T h2 h1
  exact (vc (T.congruenceIdentity _ _ _ (cong_symm T hm.2))).elim

/-- The segment-circle axiom in terms of lengths. -/
def Len.SC : Prop := ∀ (c p q : X) (t : L), M.d c p ≤ t → t ≤ M.d c q →
  ∃ z, T.bet p z q ∧ M.d c z = t

theorem Len.missing (S : M.SC) {u w : L} (h : u ≤ w) : ∃ x, M.H u x = w := by
  obtain ⟨c, x, y, k, rfl, e⟩ := M.exR u w
  obtain ⟨z, hz, e'⟩ := S c x y w h (by rw [M.hyp k, e, M.comm]; exact M.leH _ _)
  refine ⟨M.d x z, ?_⟩
  have k' : RightAngle T c x z := by
    by_cases yx : y = x
    · subst yx; rw [← T.betweennessIdentity _ _ hz]; exact k
    exact rightAngle_symm T (rightAngle_col_left T yx (Or.inr (Or.inl hz)) (rightAngle_symm T k))
  rw [← M.hyp k', e']

theorem Len.mono (S : M.SC) {u u' : L} (h : u ≤ u') (v : L) : M.H u v ≤ M.H u' v := by
  obtain ⟨x, rfl⟩ := M.missing S h
  rw [M.swap]; exact M.leH _ _

theorem Len.cancel (S : M.SC) {u u' v : L} (h : M.H u v ≤ M.H u' v) : u ≤ u' := by
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨x, hx⟩ := M.missing S hlt.le
  have e : M.H (M.H u' v) x = M.H u' v := by
    rw [M.swap, hx]; exact le_antisymm h (M.mono S hlt.le v)
  rw [M.H_eq e, M.H0] at hx
  exact hlt.ne hx

/-- A point between `P` and `Q` that is equidistant from `e` and `v`. -/
theorem Len.crossing {g : Equiv.Perm X} (hg : Refl T g) {P Q e v : X} (gP : g P = P) (gQ : g Q = Q)
    (gv : g v = v) (ev : e ≠ v) (hP : M.d e P ≤ M.d v P) (hQ : M.d v Q ≤ M.d e Q) :
    ∃ f, T.bet P f Q ∧ M.d e f = M.d v f := by
  by_cases eP : M.d e P = M.d v P
  · exact ⟨P, bet_refl_left T P Q, eP⟩
  by_cases eQ : M.d e Q = M.d v Q
  · exact ⟨Q, bet_refl_right T P Q, eQ⟩
  obtain ⟨s, hs, sv⟩ := bis_exists T ev.symm
  have eqd {x : X} (sx : s x = x) : M.d e x = M.d v x := by
    have := (M.D ..).1 (iso_fix T hs sx v)
    rw [sv] at this; rw [M.rev e, M.rev v, this]
  obtain ⟨x, hx, sx⟩ : Meets T s P v := by
    rcases dichotomy T hs P v with h | ⟨x, hx, sx⟩
    · exact h
    · rw [sv] at hx
      refine (eP (le_antisymm hP ?_)).elim
      calc M.d v P ≤ M.d v x + M.d x P := M.tri ..
        _ = M.d e x + M.d x P := by rw [eqd sx]
        _ = M.d e P := M.sum _ _ _ (bet_symm T hx)
  have bad (h : T.bet v x Q) : False := by
    refine eQ (le_antisymm ?_ hQ)
    calc M.d e Q ≤ M.d e x + M.d x Q := M.tri ..
      _ = M.d v x + M.d x Q := by rw [eqd sx]
      _ = M.d v Q := M.sum _ _ _ h
  rcases fix_col T hg gP gQ gv with h | h | h
  · rcases compare_inside T hx h with k | k
    · exact ⟨x, k, eqd sx⟩
    · exact (bad (bet_symm T (bet_backwards T k hx))).elim
  · exact ⟨x, bet_through T hx (bet_symm T h), eqd sx⟩
  · exact (bad (bet_through T (bet_symm T hx) h)).elim

theorem Len.chord {g : Equiv.Perm X} (hg : Refl T g) {P Q a f : X} (gP : g P = P) (gQ : g Q = Q)
    (ga : g a = a) (h : T.bet P f Q) {R : L} (hP : M.d a P ≤ R) (hQ : M.d a Q ≤ R) :
    M.d a f ≤ R := by
  rcases fix_col T hg gP gQ ga with k | k | k
  · have := M.le2 (bet_through T h k |> fun h' => h')
    rw [M.rev a f]; rw [M.rev a P] at hP; exact this.trans hP
  · rcases compare_inside T h (bet_symm T k) with j | j
    · have := M.le2 j
      rw [M.rev a f]; rw [M.rev a P] at hP; exact this.trans hP
    · exact (M.le1 (bet_backwards T j h)).trans hQ
  · exact (M.le1 (bet_inside T k h)).trans hQ

theorem Len.circle (S : M.SC) {a c r p q : X} (h1 : M.d c p ≤ M.d c r) (h2 : M.d c r ≤ M.d c q)
    (h3 : M.d a p = M.d a q) : ∃ z, M.d a z = M.d a p ∧ M.d c z = M.d c r := by
  by_cases ac : a = c
  · subst ac; exact ⟨p, rfl, le_antisymm h1 (h2.trans h3.symm.le)⟩
  obtain ⟨g, hg, ga, gc⟩ := line_exists T ac
  obtain ⟨P, gP, hP⟩ := right_foot hg p
  obtain ⟨Q, gQ, hQ⟩ := right_foot hg q
  have aP := M.hyp (hP a ga)
  have cP := M.hyp (hP c gc)
  have aQ := M.hyp (hQ a ga)
  have cQ := M.hyp (hQ c gc)
  have aP' : M.d a P ≤ M.d a p := M.leg (hP a ga)
  have aQ' : M.d a Q ≤ M.d a p := h3 ▸ M.leg (hQ a ga)
  rcases le_total (M.d c r) (M.d a p) with h | h
  · obtain ⟨δ, hδ⟩ := M.missing S h
    obtain ⟨e, ce, he⟩ := M.rise hg gc δ
    have de {w : X} (gw : g w = w) : M.d e w = M.H (M.d c w) δ := by
      rw [M.rev, M.hyp (he w gw), ce, M.rev w c]
    have ea : e ≠ a := by
      rintro rfl
      rcases rightAngle_col_eq T (he e ga) (col_triv13 T e c) with h | h <;> exact ac h
    obtain ⟨f, hf, ef⟩ := M.crossing hg gP gQ ga ea
      (M.cancel S (v := M.d P p) (by
        rw [de gP, ← aP, ← hδ, M.swap, ← cP]; exact M.mono S h1 δ))
      (M.cancel S (v := M.d Q q) (by
        rw [de gQ, ← aQ, ← h3, ← hδ, M.swap, ← cQ]; exact M.mono S h2 δ))
    have gf := bet_fix T hg.1 gP gQ hf
    have af := M.chord hg gP gQ ga hf aP' aQ'
    rw [de gf] at ef
    obtain ⟨t, ht⟩ := M.missing S (M.cancel S (v := δ) (by rw [ef, hδ]; exact af) :
      M.d c f ≤ M.d c r)
    obtain ⟨z, fz, hz⟩ := M.rise hg gf t
    refine ⟨z, ?_, ?_⟩
    · rw [M.hyp (hz a ga), fz, ← ef, M.swap, ht, hδ]
    · rw [M.hyp (hz c gc), fz, ht]
  · obtain ⟨δ, hδ⟩ := M.missing S h
    obtain ⟨e, ae, he⟩ := M.rise hg ga δ
    have de {w : X} (gw : g w = w) : M.d e w = M.H (M.d a w) δ := by
      rw [M.rev, M.hyp (he w gw), ae, M.rev w a]
    have ec : e ≠ c := by
      rintro rfl
      rcases rightAngle_col_eq T (he e gc) (col_triv13 T e a) with h | h <;> exact ac h.symm
    obtain ⟨f, hf, ef⟩ := M.crossing hg gQ gP gc ec
      (M.cancel S (v := M.d Q q) (by
        rw [de gQ, M.swap, ← aQ, ← h3, hδ, ← cQ]; exact h2))
      (M.cancel S (v := M.d P p) (by
        rw [de gP, M.swap, ← aP, hδ, ← cP]; exact h1))
    have gf := bet_fix T hg.1 gQ gP hf
    have af := M.chord hg gQ gP ga hf aQ' aP'
    rw [de gf] at ef
    obtain ⟨t, ht⟩ := M.missing S af
    obtain ⟨z, fz, hz⟩ := M.rise hg gf t
    refine ⟨z, ?_, ?_⟩
    · rw [M.hyp (hz a ga), fz, ht]
    · rw [M.hyp (hz c gc), fz, ← ef, M.swap, ht, hδ]

theorem Len.toSC (M : Len T L)
    (S : ∀ c r x y p q, T.bet c x r → T.bet c r y → T.congruent c p c x → T.congruent c q c y →
      ∃ z, T.bet p z q ∧ T.congruent c z c r) : M.SC := by
  intro c p q t h1 h2
  obtain ⟨i, j, rfl⟩ := M.surj t
  obtain ⟨r, hr, e⟩ := M.cut h2
  obtain ⟨x, hx, e'⟩ := M.cut (h1.trans e.symm.le)
  obtain ⟨z, hz, e2⟩ := S c r x q p q hx hr ((M.D ..).2 e'.symm) (cong_refl T c q)
  exact ⟨z, hz, ((M.D ..).1 e2).trans e⟩

end Lengths

theorem circle_circle {X : Type u} (T : TarskiPlane X)
    (S : ∀ c r x y p q, T.bet c x r → T.bet c r y → T.congruent c p c x → T.congruent c q c y →
      ∃ z, T.bet p z q ∧ T.congruent c z c r)
    (a c r x y p q : X) (hx : T.bet c x r) (hy : T.bet c r y) (hp : T.congruent c p c x)
    (hq : T.congruent c q c y) (h : T.congruent a p a q) :
    ∃ z, T.congruent a z a p ∧ T.congruent c z c r := by
  obtain ⟨L, d, D, rev, zero, surj⟩ := segment_quotient T
  obtain ⟨g, o, ord, nn, dz, sum⟩ := length_arithmetic T d D rev zero surj (ray_connected T)
  letI := g
  letI := o
  haveI := ord
  let M : Len T L := ⟨d, D, rev, surj, nn, dz, sum⟩
  obtain ⟨z, h1, h2⟩ := M.circle (M.toSC S) (a := a) (c := c) (r := r) (p := p) (q := q)
    (((M.D ..).1 hp).trans_le (M.le1 hx)) ((M.le1 hy).trans_eq ((M.D ..).1 hq).symm) ((M.D ..).1 h)
  exact ⟨z, (M.D ..).2 h1, (M.D ..).2 h2⟩

end OMA.CC432963

theorem OMA.solution : OMA.R_mo_432963_R1_H2_R1.H2 := by
  intro P B C _ h S _
  exact OMA.CC432963.circle_circle (X := P)
    { bet := B
      congruent := C
      congruenceReversal := h.congruenceReversal
      congruenceTransitivity := h.congruenceTransitivity
      congruenceIdentity := h.congruenceIdentity
      segmentConstruction := fun a b c d => h.segmentConstruction b c d a
      fiveSegments := fun a a' b b' c c' d d' h1 h2 h3 h4 h5 h6 h7 =>
        h.fiveSegments a b c d a' b' c' d' h7 h5 h6 h1 h2 h3 h4
      betweennessIdentity := h.betweennessIdentity
      innerPasch := h.innerPasch
      lowerDimension := by
        obtain ⟨a, b, c, h1, h2, h3⟩ := h.lowerDimension
        exact ⟨a, b, c, by rintro (h | h | h) <;> contradiction⟩
      upperDimension := h.upperDimension } S
