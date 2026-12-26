import OMAReductions.R_mo_242171_R1_H2_R1

-- Step mo-242171.R1.H2.R1.H1: hypothesis H1 of reduction mo-242171.R1.H2.R1
-- Credit: @istamenkovic

/-!
# Ordering a family of masks with uniform directed differences

The six-label question comes from @GooDgRaF's reduction in PR #269430,
which reports supporting computations. The proof here is structural
and works for every finite number of labels.

Keep only arrows between labels with incomparable column supports. The
rectangle condition makes the endpoints of every directed two-step path
incomparable as well. In the absence of a directed triangle, these arrows
form a strict partial order. Rank by predecessor counts and break ties by
the original label, as in the transitive case of reduction #371947.

Otherwise, complement all masks if needed so that the three singleton
traces on a directed triangle occur. This yields three disjoint nonempty
blocks of labels, called petals below. Each mask is constant on their
union or meets only one petal and has a fixed common trace outside.
Order the union by concatenating the recursively ordered petals, then
insert it as a block in the recursively ordered contraction.
-/

namespace UniformOrder
variable {size : ℕ}

def pattern (r : (Fin size → Bool)) (i j k : (Fin size)) : Prop := r i = true ∧ r j = false ∧ r k = false
def opposite (s : (Fin size → Bool)) (i j k : (Fin size)) : Prop := s i = false ∧ s j = true ∧ s k = true

def Tournament (D : (Fin size) → (Fin size) → Prop) :=
  ∀ i j, i ≠ j → (D i j ↔ ¬ D j i)

def Rect (F : Set (Fin size → Bool)) (D : (Fin size) → (Fin size) → Prop) :=
  ∀ r ∈ F, ∀ s ∈ F, ∀ i j k l : Fin size,
    r i = true → s i = false → r j = false → s j = true →
    r k = true → s k = false → r l = false → s l = true →
    (D i j ↔ D k l)

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

def Apart (F : Set (Fin size → Bool)) (x y : (Fin size)) : Prop :=
  (∃ r ∈ F, r x = true ∧ r y = false) ∧ (∃ r ∈ F, r y = true ∧ r x = false)

def arrow (F : Set (Fin size → Bool)) (D : (Fin size) → (Fin size) → Prop) (x y : (Fin size)) : Prop :=
  Apart F x y ∧ D x y

def Tri (F : Set (Fin size → Bool)) (D : (Fin size) → (Fin size) → Prop) (a b c : (Fin size)) : Prop :=
  arrow F D a b ∧ arrow F D b c ∧ arrow F D c a

def Singles (F : Set (Fin size → Bool)) (a b c : (Fin size)) : Prop :=
  (∃ r ∈ F, pattern r a b c) ∧ (∃ r ∈ F, pattern r b c a) ∧
  (∃ r ∈ F, pattern r c a b) ∧
  (∀ r ∈ F, ¬ opposite r a b c) ∧ (∀ r ∈ F, ¬ opposite r b c a) ∧
  (∀ r ∈ F, ¬ opposite r c a b)

def dual (F : Set (Fin size → Bool)) : Set (Fin size → Bool) := {r | (fun i => !(r i)) ∈ F}

def Ordered (F : Set (Fin size → Bool)) (U : Finset (Fin size)) (e : (Fin size) → ℕ) : Prop :=
  Set.InjOn e (U : Set (Fin size)) ∧
  ∀ r ∈ F, ∀ s ∈ F, ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, ∀ l ∈ U,
    r i = true → s i = false → r j = false → s j = true →
    r k = true → s k = false → r l = false → s l = true →
    (e i < e j ↔ e k < e l)

def Solved (F : Set (Fin size → Bool)) (U : Finset (Fin size)) := ∃ e : (Fin size) → ℕ, Ordered F U e

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

def Grouped (r : (Fin size → Bool)) (P X : Finset (Fin size)) : Prop :=
  ∀ i ∈ P, r i = true → i ∈ X

def External (r : (Fin size → Bool)) (P C : Finset (Fin size)) : Prop :=
  ∀ i ∉ P, (r i = true ↔ i ∈ C)

def Split (F : Set (Fin size → Bool)) (a b c : (Fin size)) (X Y Z C : Finset (Fin size)) : Prop :=
  a ∈ X ∧ b ∈ Y ∧ c ∈ Z ∧
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
  (let P := X ∪ Y ∪ Z
   (∀ r ∈ F, (∀ i ∈ P, r i = false) ∨ (∀ i ∈ P, r i = true) ∨
     (External r P C ∧ (Grouped r P X ∨ Grouped r P Y ∨ Grouped r P Z))) ∧
   (∃ r ∈ F, External r P C ∧ r a = true) ∧
   (∃ r ∈ F, External r P C ∧ r a = false))

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

theorem lex_pack (f g : (Fin size) → ℕ) :
    ∃ e : (Fin size) → ℕ, ∀ i j : (Fin size),
      e i < e j ↔ f i < f j ∨ (f i = f j ∧ g i < g j) := by
  let B := 1 + ∑ x, g x
  have small (i : (Fin size)) : g i < B := by
    have h : g i ≤ ∑ x, g x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold B
    omega
  let e := fun i => f i * B + g i
  have step (i j : (Fin size)) (h : f i < f j) : e i < e j := by
    calc
      e i < f i * B + B := Nat.add_lt_add_left (small i) _
      _ = (f i + 1) * B := (Nat.succ_mul _ _).symm
      _ ≤ f j * B := Nat.mul_le_mul_right B h
      _ ≤ e j := Nat.le_add_right _ _
  refine ⟨e, fun i j => ?_⟩
  rcases lt_trichotomy (f i) (f j) with h | h | h
  · exact iff_of_true (step i j h) (Or.inl h)
  · simp [e, h]
  · exact iff_of_false (not_lt_of_ge (step j i h).le) (by omega)

theorem paste (P : Finset (Fin size)) (a : (Fin size)) (f g : (Fin size) → ℕ) (U : Finset (Fin size))
    (ha : a ∈ P) (hf : Set.InjOn f (↑(insert a (U \ P)) : Set (Fin size)))
    (hg : Set.InjOn g (↑(U ∩ P) : Set (Fin size))) :
    ∃ e : (Fin size) → ℕ, Set.InjOn e (U : Set (Fin size)) ∧
      (∀ i ∈ U, ∀ j ∈ U, i ∈ P → j ∈ P → (e i < e j ↔ g i < g j)) ∧
      (∀ i ∈ U, ∀ j ∈ U, ¬ (i ∈ P ∧ j ∈ P) →
        (e i < e j ↔ f (if i ∈ P then a else i) < f (if j ∈ P then a else j))) := by
  let c := fun i => if i ∈ P then a else i
  have mem (i : (Fin size)) (hi : i ∈ U) : c i ∈ insert a (U \ P) := by
    by_cases h : i ∈ P <;> simp [c, h, hi]
  have collapse (i j : (Fin size)) (hi : i ∈ U) (hj : j ∈ U)
      (h : f (c i) = f (c j)) : i = j ∨ (i ∈ P ∧ j ∈ P) := by
    have hc := hf (mem i hi) (mem j hj) h
    by_cases hip : i ∈ P <;> by_cases hjp : j ∈ P <;> simp [c, hip, hjp] at hc ⊢
    · exact (hjp (hc ▸ ha)).elim
    · exact (hip (hc.symm ▸ ha)).elim
    · exact hc
  obtain ⟨e, he⟩ := lex_pack (fun i => f (c i)) g
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    have h₁ := he i j
    have h₂ := he j i
    have h : f (c i) = f (c j) := by omega
    rcases collapse i j hi hj h with h' | ⟨hip, hjp⟩
    · exact h'
    · exact hg (Finset.mem_inter.mpr ⟨hi, hip⟩) (Finset.mem_inter.mpr ⟨hj, hjp⟩) (by omega)
  · intro i _ j _ hip hjp
    simpa [c, hip, hjp] using he i j
  · intro i hi j hj h
    refine (he i j).trans ⟨?_, Or.inl⟩
    rintro (hlt | ⟨heq, hlt⟩)
    · exact hlt
    · exact (hlt.ne (congrArg g ((collapse i j hi hj heq).resolve_right h))).elim

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

/- On incomparable supports, two consecutive arrows force the endpoint
supports to be incomparable as well. In either putative inclusion, the
witnesses for the two edges give a rectangle with opposite orientations. -/
theorem arrow_chain_apart (F : Set (Fin size → Bool)) (D : (Fin size) → (Fin size) → Prop)
    (hD : Tournament D) (hF : Rect F D) {x y z : (Fin size)}
    (xy : arrow F D x y) (yz : arrow F D y z) : Apart F x z := by
  obtain ⟨⟨⟨r, hr, rx, ry⟩, ⟨s, hs, sy, sx⟩⟩, hxy⟩ := xy
  obtain ⟨⟨⟨u, hu, uy, uz⟩, ⟨v, hv, vz, vy⟩⟩, hyz⟩ := yz
  have nzy := (hD y z (by rintro rfl; simp [uy] at uz)).mp hyz
  constructor
  · by_cases rz : r z = false
    · exact ⟨r, hr, rx, rz⟩
    by_cases ux : u x = true
    · exact ⟨u, hu, ux, uz⟩
    exact (nzy ((hF r hr u hu x y z y rx (by simpa using ux) ry uy
      (by simpa using rz) uz ry uy).mp hxy)).elim
  · by_cases vx : v x = false
    · exact ⟨v, hv, vz, vx⟩
    by_cases sz : s z = true
    · exact ⟨s, hs, sz, sx⟩
    exact (nzy ((hF v hv s hs x y z y (by simpa using vx) sx vy sy
      vz (by simpa using sz) vy sy).mp hxy)).elim

theorem noTri_solved (F : Set (Fin size → Bool)) (D : (Fin size) → (Fin size) → Prop) (hD : Tournament D)
    (hF : Rect F D) (U : Finset (Fin size))
    (h : ¬ ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, Tri F D a b c) : Solved F U := by
  classical
  have ne {x y} (ha : Apart F x y) : x ≠ y := by
    obtain ⟨r, _, rx, ry⟩ := ha.1
    rintro rfl
    simp [rx] at ry
  have trans {x y z} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (xy : arrow F D x y) (yz : arrow F D y z) : arrow F D x z := by
    have ap := arrow_chain_apart F D hD hF xy yz
    refine ⟨ap, (hD x z (ne ap)).mpr ?_⟩
    intro zx
    exact h ⟨x, hx, y, hy, z, hz, xy, yz, ⟨ap.2, ap.1⟩, zx⟩
  let pred (x : (Fin size)) := U.filter fun y => arrow F D y x
  obtain ⟨e,he⟩ := lex_pack (fun x => (pred x).card) Fin.val
  have inc {x y} (hx : x ∈ U) (hy : y ∈ U) (xy : arrow F D x y) : e x < e y := by
    have sub : pred x ⊂ pred y := by
      constructor
      · intro z hz
        obtain ⟨hzu, hzx⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzu, trans hzu hx hy hzx xy⟩
      · intro hs
        have hxx := (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hx, xy⟩))).2
        exact ne hxx.1 rfl
    exact (he x y).mpr (.inl (Finset.card_lt_card sub))
  have iff_lt {x y} (hx : x ∈ U) (hy : y ∈ U) (a : Apart F x y) :
      e x < e y ↔ D x y := by
    constructor
    · intro lt
      apply (hD x y (ne a)).mpr
      intro yx
      exact (not_lt_of_ge lt.le) (inc hy hx ⟨⟨a.2, a.1⟩, yx⟩)
    · exact fun xy => inc hx hy ⟨a, xy⟩
  refine ⟨e, ?_, ?_⟩
  · intro x _ y _ heq
    have h1 := he x y
    have h2 := he y x
    exact Fin.ext (by omega)
  · intro r hr s hs i hi j hj k hk l hl ri si rj sj rk sk rl sl
    have apij : Apart F i j := ⟨⟨r, hr, ri, rj⟩, ⟨s, hs, sj, si⟩⟩
    have apkl : Apart F k l := ⟨⟨r, hr, rk, rl⟩, ⟨s, hs, sl, sk⟩⟩
    exact (iff_lt hi hj apij).trans ((hF r hr s hs i j k l ri si rj sj rk sk rl sl).trans
      (iff_lt hk hl apkl).symm)

/- Compress the distinct natural scores to ranks in the original label set. -/
theorem solved_univ (F : Set (Fin size → Bool)) (hs : Solved F Finset.univ) :
    ∃ e : Equiv.Perm (Fin size), Rect F (fun i j => e i < e j) := by
  obtain ⟨f, inj, rect⟩ := hs
  let pred (i : (Fin size)) := Finset.univ.filter fun j => f j < f i
  have miss (i : (Fin size)) : i ∉ pred i := by simp [pred]
  have bound (i : (Fin size)) : (pred i).card < size := by
    have h : pred i ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun sub => miss i (sub (Finset.mem_univ _))⟩
    simpa using Finset.card_lt_card h
  let rank (i : (Fin size)) : (Fin size) := ⟨(pred i).card, bound i⟩
  have mono {i j : (Fin size)} (h : f i < f j) : rank i < rank j := by
    change (pred i).card < (pred j).card
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 h⟩
    · intro hsub
      exact miss i (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have inj' : Function.Injective f := fun i j eq =>
    inj (Finset.mem_univ i) (Finset.mem_univ j) eq
  have ri : Function.Injective rank := by
    intro i j eq
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact ((mono h).ne eq).elim
    · exact inj' h
    · exact ((mono h).ne eq.symm).elim
  let e := Equiv.ofBijective rank (Finite.injective_iff_bijective.mp ri)
  have ranks (i j : (Fin size)) : e i < e j ↔ f i < f j := by
    change rank i < rank j ↔ _
    refine ⟨fun h => ?_, mono⟩
    rcases lt_trichotomy (f i) (f j) with lt | eq | gt
    · exact lt
    · exact (h.ne (congrArg rank (inj' eq))).elim
    · exact ((mono gt).not_ge h.le).elim
  refine ⟨e, ?_⟩
  intro r hr s hs i j k l ri si rj sj rk sk rl sl
  exact (ranks i j).trans ((rect r hr s hs i (Finset.mem_univ _) j (Finset.mem_univ _)
    k (Finset.mem_univ _) l (Finset.mem_univ _) ri si rj sj rk sk rl sl).trans (ranks k l).symm)

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

variable {F : Set (Fin size → Bool)} {D : (Fin size) → (Fin size) → Prop} {a b c : (Fin size)}

theorem Tri.turn (h : Tri F D a b c) : Tri F D b c a :=
  ⟨h.2.1, h.2.2, h.1⟩

theorem Singles.turn (h : Singles F a b c) : Singles F b c a :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

theorem Tri.back (ht : Tri F D a b c) (hD : Tournament D) : ¬ D a c := by
  obtain ⟨r, _, rc, ra⟩ := ht.2.2.1.1
  have hne : c ≠ a := by rintro rfl; simp [rc] at ra
  exact (hD c a hne).mp ht.2.2.2

theorem single_or_dual (hD : Tournament D) (hF : Rect F D) (ht : Tri F D a b c) :
    Singles F a b c ∨ Singles (dual F) a b c := by
  have pair (x y z : (Fin size)) (h : arrow F D x y) :
      (∃ r ∈ F, pattern r x y z) ∨ (∃ r ∈ F, opposite r y z x) := by
    obtain ⟨r,hr,hx,hy⟩ := h.1.1
    cases hz : r z
    · exact Or.inl ⟨r,hr,hx,hy,hz⟩
    · exact Or.inr ⟨r,hr,hy,hz,hx⟩
  have excl {x y z : (Fin size)} (h : Tri F D x y z) (h1 : ∃ r ∈ F, pattern r x y z)
      (h2 : ∃ r ∈ F, opposite r x y z) : False := by
    obtain ⟨r,hr,rx,ry,rz⟩ := h1
    obtain ⟨s,hs,sx,sy,sz⟩ := h2
    exact h.back hD ((hF r hr s hs x y x z rx sx ry sy rx sx rz sz).mp h.1.2)
  have e1 := excl ht
  have e2 := excl ht.turn
  have e3 := excl ht.turn.turn
  have A := pair a b c ht.1
  have B := pair b c a ht.2.1
  have C := pair c a b ht.2.2
  by_cases ha : ∃ r ∈ F, pattern r a b c
  · have hc := C.resolve_right (e1 ha)
    have hb := B.resolve_right (e3 hc)
    exact .inl ⟨ha,hb,hc,fun r hr h => e1 ha ⟨r,hr,h⟩,fun r hr h => e2 hb ⟨r,hr,h⟩,
      fun r hr h => e3 hc ⟨r,hr,h⟩⟩
  · have db := A.resolve_left ha
    have hb := fun h => e2 h db
    have dc := B.resolve_left hb
    have hc := fun h => e3 h dc
    have flip {x y z : (Fin size)} (h : ∃ r ∈ F, opposite r x y z) :
        ∃ r ∈ dual F, pattern r x y z := by
      obtain ⟨r,hr,rx,ry,rz⟩ := h
      exact ⟨fun i => !(r i), by simpa [dual] using hr, by simp [pattern,rx,ry,rz]⟩
    have forbid {x y z : (Fin size)} (h : ¬ ∃ r ∈ F, pattern r x y z) :
        ∀ r ∈ dual F, ¬ opposite r x y z := by
      rintro r hr ⟨rx,ry,rz⟩
      exact h ⟨fun i => !(r i),hr,by simp [pattern,rx,ry,rz]⟩
    exact .inr ⟨flip (C.resolve_left hc),flip db,flip dc,forbid ha,forbid hb,forbid hc⟩

/-- A label occurs on a singleton class of masks. -/
def Seen (F : Set (Fin size → Bool)) (a b c x : (Fin size)) : Prop :=
  ∃ r ∈ F, pattern r a b c ∧ r x = true

/-- Labels that are present across the three singleton classes. -/
def Shared (F : Set (Fin size → Bool)) (a b c x : (Fin size)) : Prop :=
  Seen F a b c x ∧ Seen F b c a x ∧ Seen F c a b x

/-- These labels can occur with the other two vertices absent. Their
arrows to those vertices agree with the arrows from the first vertex. -/
def Petal (F : Set (Fin size → Bool)) (D : (Fin size) → (Fin size) → Prop) (a b c x : (Fin size)) : Prop :=
  (∃ r ∈ F, r x = true ∧ r b = false ∧ r c = false) ∧
    ¬ Seen F b c a x ∧ ¬ Seen F c a b x ∧ D x b ∧ ¬ D x c

theorem petal_center (hD : Tournament D) (ht : Tri F D a b c)
    (hs : Singles F a b c) : Petal F D a b c a := by
  refine ⟨hs.1, ?_, ?_, ht.1.2, ht.back hD⟩
  · rintro ⟨r,_,⟨_,_,h⟩,e⟩; simp [h] at e
  · rintro ⟨r,_,⟨_,h,_⟩,e⟩; simp [h] at e

theorem Petal.cover {x : (Fin size)} (hx : Petal F D a b c x) (hF : Rect F D)
    {r : (Fin size → Bool)} (hr : r ∈ F) (rb : r b = true) (rc : r c = true) : r x = true := by
  obtain ⟨⟨s,hs,sx,sb,sc⟩,_,_,xb,xc⟩ := hx
  cases rx : r x with
  | true => rfl
  | false => exact (xc ((hF s hs r hr x b x c sx rx sb rb sx rx sc rc).mp xb)).elim

theorem Seen.off {x : (Fin size)} (hx : ¬ Seen F a b c x) {r : (Fin size → Bool)} (hr : r ∈ F)
    (pr : pattern r a b c) : r x = false := by
  cases h : r x with
  | false => rfl
  | true => exact (hx ⟨r,hr,pr,h⟩).elim

/-- A label on both of the last two classes occurs on the first as well. -/
theorem together {y : (Fin size)} (hD : Tournament D) (hF : Rect F D) (ht : Tri F D a b c)
    (hs : Singles F a b c) (hy : Seen F b c a y) (hz : Seen F c a b y) :
    Shared F a b c y := by
  refine ⟨?_,hy,hz⟩
  obtain ⟨s,hs',⟨sb,_,sa⟩,sy⟩ := hy
  obtain ⟨t,ht',⟨tc,ta,_⟩,ty⟩ := hz
  obtain ⟨r,hr,ra,rb,rc⟩ := hs.1
  cases ry : r y with
  | true => exact ⟨r,hr,⟨ra,rb,rc⟩,ry⟩
  | false =>
    have e := hF s hs' r hr b a y a sb rb sa ra sy ry sa ra
    have f := hF t ht' r hr c a y a tc rc ta ra ty ry ta ra
    exact (ht.turn.back hD (e.mpr (f.mp ht.2.2.2))).elim

/-- A row containing a petal label while the other two vertices
are absent has precisely the shared part outside this petal. -/
theorem petal_row {x : (Fin size)} (hD : Tournament D) (hF : Rect F D) (ht : Tri F D a b c)
    (hs : Singles F a b c) (hx : Petal F D a b c x)
    {r : (Fin size → Bool)} (hr : r ∈ F) (rx : r x = true) (rb : r b = false) (rc : r c = false) :
    ∀ y, (r y = true → Petal F D a b c y ∨ Shared F a b c y) ∧
      (Shared F a b c y → r y = true) := by
  obtain ⟨u,hu,pu⟩ := hs.2.1
  obtain ⟨v,hv,pv⟩ := hs.2.2.1
  have ux := Seen.off hx.2.1 hu pu
  have vx := Seen.off hx.2.2.1 hv pv
  have xb := hx.2.2.2.1
  have xc := hx.2.2.2.2
  intro y
  constructor
  · intro ry
    by_cases hb : Seen F b c a y
    · right
      apply together hD hF ht hs hb
      cases vy : v y with
      | true => exact ⟨v,hv,pv,vy⟩
      | false =>
        obtain ⟨s,hs',⟨sb,sc,_⟩,sy⟩ := hb
        have f := hF s hs' v hv b c y c sb pv.2.2 sc pv.1 sy vy sc pv.1
        have g := hF r hr v hv x c y c rx vx rc pv.1 ry vy rc pv.1
        exact (xc (g.mpr (f.mp ht.2.1.2))).elim
    have uy := Seen.off hb hu pu
    have hc : ¬ Seen F c a b y := by
      rintro ⟨s,hs',⟨sc,_,sb⟩,sy⟩
      have f := hF s hs' u hu c b y b sc pu.2.1 sb pu.1 sy uy sb pu.1
      have g := hF r hr u hu x b y b rx ux rb pu.1 ry uy rb pu.1
      exact ht.turn.turn.back hD (f.mpr (g.mp xb))
    have vy := Seen.off hc hv pv
    refine Or.inl ⟨⟨r,hr,ry,rb,rc⟩,hb,hc,?_,?_⟩
    · exact (hF r hr u hu x b y b rx ux rb pu.1 ry uy rb pu.1).mp xb
    · exact fun e => xc ((hF r hr v hv x c y c rx vx rc pv.1 ry vy rc pv.1).mpr e)
  · rintro ⟨_,⟨s,hs',ps,sy⟩,⟨t,ht',pt,ty⟩⟩
    cases ry : r y with
    | true => rfl
    | false =>
      have sx := Seen.off hx.2.1 hs' ps
      have tx := Seen.off hx.2.2.1 ht' pt
      have f := hF r hr s hs' x b x y rx sx rb ps.1 rx sx ry sy
      have g := hF r hr t ht' x c x y rx tx rc pt.1 rx tx ry ty
      exact (xc (g.mpr (f.mp xb))).elim

theorem group_row {P X C : Finset (Fin size)} (hD : Tournament D) (hF : Rect F D)
    (ht : Tri F D a b c) (hs : Singles F a b c)
    (sep : Disjoint P C) (sub : X ⊆ P) (memX : ∀ x, x ∈ X ↔ Petal F D a b c x)
    (memC : ∀ y, y ∈ C ↔ Shared F a b c y)
    ⦃r : (Fin size → Bool)⦄ (hr : r ∈ F) {x : (Fin size)} (hx : x ∈ X)
    (rx : r x = true) (rb : r b = false) (rc : r c = false) :
    External r P C ∧ Grouped r P X := by
  have h := petal_row hD hF ht hs ((memX x).mp hx) hr rx rb rc
  constructor
  · intro y hy
    refine ⟨fun ry => ?_,fun mem => (h y).2 ((memC y).mp mem)⟩
    exact (memC y).mpr (((h y).1 ry).resolve_left (fun g => hy (sub ((memX y).mpr g))))
  · intro y hy ry
    exact (memX y).mpr (((h y).1 ry).resolve_right
      (fun g => Finset.disjoint_left.mp sep hy ((memC y).mpr g)))

theorem split_exists (hD : Tournament D) (hF : Rect F D) (ht : Tri F D a b c)
    (hs : Singles F a b c) : ∃ X Y Z C : Finset (Fin size), Split F a b c X Y Z C := by
  classical
  let X := Finset.univ.filter (Petal F D a b c)
  let Y := Finset.univ.filter (Petal F D b c a)
  let Z := Finset.univ.filter (Petal F D c a b)
  let C := Finset.univ.filter (Shared F a b c)
  let P := X ∪ Y ∪ Z
  have mX (x : (Fin size)) : x ∈ X ↔ Petal F D a b c x := by simp [X]
  have mY (x : (Fin size)) : x ∈ Y ↔ Petal F D b c a x := by simp [Y]
  have mZ (x : (Fin size)) : x ∈ Z ↔ Petal F D c a b x := by simp [Z]
  have mP (x : (Fin size)) : x ∈ P ↔ x ∈ X ∨ x ∈ Y ∨ x ∈ Z := by simp [P]
  have mC (x : (Fin size)) : x ∈ C ↔ Shared F a b c x := by simp [C]
  have mC' (x : (Fin size)) : x ∈ C ↔ Shared F b c a x := by rw [mC]; unfold Shared; tauto
  have mC'' (x : (Fin size)) : x ∈ C ↔ Shared F c a b x := by rw [mC]; unfold Shared; tauto
  have aX := (mX a).mpr (petal_center hD ht hs)
  have bY := (mY b).mpr (petal_center hD ht.turn hs.turn)
  have cZ := (mZ c).mpr (petal_center hD ht.turn.turn hs.turn.turn)
  have XY : Disjoint X Y := Finset.disjoint_left.mpr fun {i} ix iy =>
    ((mX i).mp ix).2.2.2.2 ((mY i).mp iy).2.2.2.1
  have XZ : Disjoint X Z := Finset.disjoint_left.mpr fun {i} ix iz =>
    ((mZ i).mp iz).2.2.2.2 ((mX i).mp ix).2.2.2.1
  have YZ : Disjoint Y Z := Finset.disjoint_left.mpr fun {i} iy iz =>
    ((mY i).mp iy).2.2.2.2 ((mZ i).mp iz).2.2.2.1
  have sep : Disjoint P C := by
    apply Finset.disjoint_left.mpr
    intro i hi ci
    rcases (mP i).mp hi with h|h|h
    · exact ((mX i).mp h).2.1 ((mC i).mp ci).2.1
    · exact ((mY i).mp h).2.1 ((mC' i).mp ci).2.1
    · exact ((mZ i).mp h).2.1 ((mC'' i).mp ci).2.1
  have gx := group_row hD hF ht hs sep
    (show X ⊆ P from fun i h => (mP i).mpr (.inl h)) mX mC
  have gy := group_row hD hF ht.turn hs.turn sep
    (show Y ⊆ P from fun i h => (mP i).mpr (.inr (.inl h))) mY mC'
  have gz := group_row hD hF ht.turn.turn hs.turn.turn sep
    (show Z ⊆ P from fun i h => (mP i).mpr (.inr (.inr h))) mZ mC''
  refine ⟨X,Y,Z,C,aX,bY,cZ,XY,XZ,YZ,?_,?_,?_⟩
  · intro r hr
    by_cases full : r a = true ∧ r b = true ∧ r c = true
    · refine Or.inr (Or.inl ?_)
      intro i hi
      rcases (mP i).mp hi with h|h|h
      · exact ((mX i).mp h).cover hF hr full.2.1 full.2.2
      · exact ((mY i).mp h).cover hF hr full.2.2 full.1
      · exact ((mZ i).mp h).cover hF hr full.1 full.2.1
    by_cases empty : ∀ i ∈ P, r i = false
    · exact .inl empty
    refine Or.inr (Or.inr ?_)
    have xa (i : (Fin size)) (hi : i ∈ X) (ri : r i = true)
        (rb : r b = false) (rc : r c = false) := gx hr hi ri rb rc
    have yb (i : (Fin size)) (hi : i ∈ Y) (ri : r i = true)
        (rc : r c = false) (ra : r a = false) := gy hr hi ri rc ra
    have zc (i : (Fin size)) (hi : i ∈ Z) (ri : r i = true)
        (ra : r a = false) (rb : r b = false) := gz hr hi ri ra rb
    cases ra : r a <;> cases rb : r b <;> cases rc : r c
    · push Not at empty
      obtain ⟨i,hi,ri⟩ := empty
      have ri' : r i = true := by simpa using ri
      rcases (mP i).mp hi with h|h|h
      · exact ⟨(xa i h ri' rb rc).1, .inl (xa i h ri' rb rc).2⟩
      · exact ⟨(yb i h ri' rc ra).1, .inr (.inl (yb i h ri' rc ra).2)⟩
      · exact ⟨(zc i h ri' ra rb).1, .inr (.inr (zc i h ri' ra rb).2)⟩
    · exact ⟨(zc c cZ rc ra rb).1, .inr (.inr (zc c cZ rc ra rb).2)⟩
    · exact ⟨(yb b bY rb rc ra).1, .inr (.inl (yb b bY rb rc ra).2)⟩
    · exact (hs.2.2.2.1 r hr ⟨ra,rb,rc⟩).elim
    · exact ⟨(xa a aX ra rb rc).1, .inl (xa a aX ra rb rc).2⟩
    · exact (hs.2.2.2.2.1 r hr ⟨rb,rc,ra⟩).elim
    · exact (hs.2.2.2.2.2 r hr ⟨rc,ra,rb⟩).elim
    · exact (full ⟨ra,rb,rc⟩).elim
  · obtain ⟨r,hr,ra,rb,rc⟩ := hs.1
    exact ⟨r,hr,(gx hr aX ra rb rc).1,ra⟩
  · obtain ⟨r,hr,rb,rc,ra⟩ := hs.2.1
    exact ⟨r,hr,(gy hr bY rb rc ra).1,ra⟩

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

def Same (P : Finset (Fin size)) (a : (Fin size)) (r : (Fin size → Bool)) : Prop :=
  ∀ i ∈ P, r i = r a

def flat (P : Finset (Fin size)) (a : (Fin size)) (i : (Fin size)) := if i ∈ P then a else i

def Preserves (P : Finset (Fin size)) (a : (Fin size)) (r s r' s' : (Fin size → Bool)) : Prop :=
  ∀ i, r i ≠ s i → r' (flat P a i) = r i ∧ s' (flat P a i) = s i

def PairOrder (U : Finset (Fin size)) (e : (Fin size) → ℕ) (r s : (Fin size → Bool)) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, ∀ l ∈ U,
    r i = true → s i = false → r j = false → s j = true →
    r k = true → s k = false → r l = false → s l = true →
    (e i < e j ↔ e k < e l)

lemma flat_mem {P U : Finset (Fin size)} {a i : (Fin size)} (hi : i ∈ U) :
    flat P a i ∈ insert a (U \ P) := by
  by_cases h : i ∈ P <;> simp [flat,h,hi]

lemma Preserves.swap {P : Finset (Fin size)} {a : (Fin size)} {r s r' s' : (Fin size → Bool)}
    (h : Preserves P a r s r' s') : Preserves P a s r s' r' :=
  fun i hi => (h i (Ne.symm hi)).symm

lemma choose_mask {F : Set (Fin size → Bool)} {P C : Finset (Fin size)} {a : (Fin size)}
    (h1 : ∃ t ∈ F, External t P C ∧ t a = true)
    (h0 : ∃ t ∈ F, External t P C ∧ t a = false)
    (b : Bool) : ∃ t ∈ F, External t P C ∧ t a = b := by
  cases b
  · exact h0
  · exact h1

lemma compress_left {F : Set (Fin size → Bool)} {P C : Finset (Fin size)} {a : (Fin size)}
    {r s : (Fin size → Bool)} (hr : Same P a r) (hs : s ∈ F) (hc : Same P a s ∨ External s P C)
    (h1 : ∃ t ∈ F, External t P C ∧ t a = true)
    (h0 : ∃ t ∈ F, External t P C ∧ t a = false) :
    ∃ t ∈ F, Preserves P a r s r t := by
  rcases hc with h | h
  · refine ⟨s,hs,?_⟩
    intro i _
    by_cases hi : i ∈ P
    · simp [flat,hi,hr i hi,h i hi]
    · simp [flat,hi]
  · obtain ⟨t,ht,he,hv⟩ := choose_mask h1 h0 (! (r a))
    refine ⟨t,ht,?_⟩
    intro i hn
    by_cases hi : i ∈ P
    · rw [flat, if_pos hi, hv, ← hr i hi]
      cases hr' : r i <;> cases hs' : s i <;> simp_all only [Bool.not_true, Bool.not_false,
        ne_eq, not_true_eq_false, and_self]
    · simp only [flat, if_neg hi, true_and]
      apply Bool.eq_iff_iff.mpr
      exact (he i hi).trans (h i hi).symm

lemma lift_pair {F : Set (Fin size → Bool)} {U P : Finset (Fin size)} {a : (Fin size)}
    {e f : (Fin size) → ℕ} {r s r' s' : (Fin size → Bool)}
    (hf : Ordered F (insert a (U \ P)) f)
    (hout : ∀ i ∈ U, ∀ j ∈ U, ¬ (i ∈ P ∧ j ∈ P) →
      (e i < e j ↔ f (flat P a i) < f (flat P a j)))
    (hr' : r' ∈ F) (hs' : s' ∈ F) (h : Preserves P a r s r' s') : PairOrder U e r s := by
  have cross (i j : (Fin size)) (ri : r i = true) (si : s i = false)
      (rj : r j = false) (sj : s j = true) : ¬ (i ∈ P ∧ j ∈ P) := by
    rintro ⟨hi,hj⟩
    have h1 := (h i (by simp [ri,si])).1
    have h2 := (h j (by simp [rj,sj])).1
    simp only [flat,if_pos hi,if_pos hj,ri,rj] at h1 h2
    exact (by decide : true ≠ false) (h1.symm.trans h2)
  intro i hi j hj k hk l hl ri si rj sj rk sk rl sl
  have h1 := h i (by simp [ri,si])
  have h2 := h j (by simp [rj,sj])
  have h3 := h k (by simp [rk,sk])
  have h4 := h l (by simp [rl,sl])
  rw [hout i hi j hj (cross i j ri si rj sj), hout k hk l hl (cross k l rk sk rl sl)]
  exact hf.2 r' hr' s' hs' _ (flat_mem hi) _ (flat_mem hj) _ (flat_mem hk) _ (flat_mem hl)
    (h1.1.trans ri) (h1.2.trans si) (h2.1.trans rj) (h2.2.trans sj)
    (h3.1.trans rk) (h3.2.trans sk) (h4.1.trans rl) (h4.2.trans sl)

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

open Finset

def SingleBlock (r : (Fin size → Bool)) (P : Finset (Fin size)) (tag : (Fin size) → ℕ) : Prop :=
  ∃ n, ∀ i ∈ P, r i = true → tag i = n

theorem interior {F : Set (Fin size → Bool)} {U P : Finset (Fin size)} {a b : (Fin size)}
    (ha : a ∈ U) (hb : b ∈ U) (tag : (Fin size) → ℕ) (hab : tag a ≠ tag b)
    (ih : ∀ W : Finset (Fin size), W.card < U.card → Solved F W) :
    ∃ g : (Fin size) → ℕ, Set.InjOn g (↑(U ∩ P) : Set (Fin size)) ∧
      ∀ r ∈ F, ∀ s ∈ F, SingleBlock r P tag → SingleBlock s P tag →
        PairOrder (U ∩ P) g r s := by
  let W := fun n => (U ∩ P).filter (fun i => tag i = n)
  have mem (i : (Fin size)) (n : ℕ) (hi : i ∈ U ∩ P) (h : tag i = n) : i ∈ W n :=
    mem_filter.mpr ⟨hi,h⟩
  have hsub (n : ℕ) : W n ⊂ U := by
    constructor
    · exact (filter_subset _ _).trans inter_subset_left
    · intro h
      exact hab ((mem_filter.mp (h ha)).2.trans (mem_filter.mp (h hb)).2.symm)
  have hs (n : ℕ) : ∃ q : (Fin size) → ℕ, Ordered F (W n) q :=
    ih _ (card_lt_card (hsub n))
  choose q hq using hs
  obtain ⟨g,hg⟩ := lex_pack tag (fun i => q (tag i) i)
  refine ⟨g,?_,?_⟩
  · intro i hi j hj heq
    have h1 := hg i j
    have h2 := hg j i
    have h : tag i = tag j := by omega
    rw [h] at h1 h2
    exact (hq (tag j)).1 (mem i _ hi h) (mem j _ hj rfl) (by omega)
  · rintro r hr s hs ⟨n,hn⟩ ⟨m,hm⟩ i hi j hj k hk l hl ri si rj sj rk sk rl sl
    have i' := hn i (mem_inter.mp hi).2 ri
    have j' := hm j (mem_inter.mp hj).2 sj
    have k' := hn k (mem_inter.mp hk).2 rk
    have l' := hm l (mem_inter.mp hl).2 sl
    rw [hg,hg,i',j',k',l']
    by_cases h : n=m
    · rw [← h] at j' l' ⊢
      simpa using
        (hq n).2 r hr s hs _ (mem i n hi i') _ (mem j n hj j')
          _ (mem k n hk k') _ (mem l n hl l') ri si rj sj rk sk rl sl
    · simp [h]

theorem assemble {F : Set (Fin size → Bool)} {U P C : Finset (Fin size)} {a b : (Fin size)}
    (ha : a ∈ U) (hb : b ∈ U) (haP : a ∈ P) (hbP : b ∈ P)
    (tag : (Fin size) → ℕ) (hab : tag a ≠ tag b)
    (hclass : ∀ r ∈ F, Same P a r ∨ (External r P C ∧ SingleBlock r P tag))
    (h1 : ∃ t ∈ F, External t P C ∧ t a = true)
    (h0 : ∃ t ∈ F, External t P C ∧ t a = false)
    (ih : ∀ W : Finset (Fin size), W.card < U.card → Solved F W) : Solved F U := by
  have hsub : insert a (U \ P) ⊂ U := by
    refine ⟨insert_subset ha sdiff_subset, ?_⟩
    intro h
    have hba : b ≠ a := fun h' => hab (congrArg tag h'.symm)
    have := h hb
    simp [hba,hbP] at this
  obtain ⟨f,hf⟩ := ih _ (card_lt_card hsub)
  obtain ⟨g,hg,hg'⟩ := interior (P:=P) ha hb tag hab ih
  obtain ⟨e,he,hin,hout⟩ := paste P a f g U haP hf.1 hg
  refine ⟨e,he,?_⟩
  intro r hr s hs
  have hr' := hclass r hr
  have hs' := hclass s hs
  rcases hr' with h | ⟨hrE,hrB⟩
  · obtain ⟨t,ht,hp⟩ := compress_left h hs (hs'.imp_right And.left) h1 h0
    exact lift_pair hf hout hr ht hp
  rcases hs' with h | ⟨hsE,hsB⟩
  · obtain ⟨t,ht,hp⟩ := compress_left h hr (Or.inr hrE) h1 h0
    exact lift_pair hf hout ht hs hp.swap
  have inside (i : (Fin size)) (hne : r i ≠ s i) : i ∈ P := by
    by_contra hi
    exact hne (Bool.eq_iff_iff.mpr ((hrE i hi).trans (hsE i hi).symm))
  intro i hi j hj k hk l hl ri si rj sj rk sk rl sl
  have hi' := inside i (by simp [ri,si])
  have hj' := inside j (by simp [rj,sj])
  have hk' := inside k (by simp [rk,sk])
  have hl' := inside l (by simp [rl,sl])
  rw [hin i hi j hj hi' hj', hin k hk l hl hk' hl']
  exact hg' r hr s hs hrB hsB i (mem_inter.mpr ⟨hi,hi'⟩) j (mem_inter.mpr ⟨hj,hj'⟩)
    k (mem_inter.mpr ⟨hk,hk'⟩) l (mem_inter.mpr ⟨hl,hl'⟩) ri si rj sj rk sk rl sl

end UniformOrder

namespace UniformOrder
variable {size : ℕ}

open Finset

lemma dual_rect {F : Set (Fin size → Bool)} {D : (Fin size) → (Fin size) → Prop} (h : Rect F D) :
    Rect (dual F) D := by
  intro r hr s hs i j k l ri si rj sj rk sk rl sl
  exact h (fun x => !(s x)) hs (fun x => !(r x)) hr i j k l
    (by simp [si]) (by simp [ri]) (by simp [sj]) (by simp [rj])
    (by simp [sk]) (by simp [rk]) (by simp [sl]) (by simp [rl])

lemma dual_arrow {F : Set (Fin size → Bool)} {D : (Fin size) → (Fin size) → Prop} {x y : (Fin size)}
    (h : arrow F D x y) : arrow (dual F) D x y := by
  obtain ⟨⟨⟨r,hr,rx,ry⟩,⟨s,hs,sy,sx⟩⟩,hD⟩ := h
  exact ⟨⟨⟨fun i => !(s i),by simpa [dual] using hs,by simp [sx],by simp [sy]⟩,
    ⟨fun i => !(r i),by simpa [dual] using hr,by simp [ry],by simp [rx]⟩⟩,hD⟩

lemma undual {F : Set (Fin size → Bool)} {U : Finset (Fin size)} (h : Solved (dual F) U) :
    Solved F U := by
  obtain ⟨e,he,ho⟩ := h
  refine ⟨e,he,?_⟩
  intro r hr s hs i hi j hj k hk l hl ri si rj sj rk sk rl sl
  exact ho (fun x => !(s x)) (by simpa [dual] using hs)
    (fun x => !(r x)) (by simpa [dual] using hr) i hi j hj k hk l hl
    (by simp [si]) (by simp [ri]) (by simp [sj]) (by simp [rj])
    (by simp [sk]) (by simp [rk]) (by simp [sl]) (by simp [rl])

lemma from_split {F : Set (Fin size → Bool)} {U : Finset (Fin size)} {a b c : (Fin size)}
    (ha : a ∈ U) (hb : b ∈ U)
    (hs : ∃ X Y Z C : Finset (Fin size), Split F a b c X Y Z C)
    (ih : ∀ W : Finset (Fin size), W.card < U.card → Solved F W) : Solved F U := by
  obtain ⟨X,Y,Z,C,haX,hbY,_,hxy,hxz,hyz,hclass,h1,h0⟩ := hs
  let P := X ∪ Y ∪ Z
  let tag : (Fin size) → ℕ := fun i => if i ∈ X then 0 else if i ∈ Y then 1 else 2
  have tx (i : (Fin size)) (h : i ∈ X) : tag i = 0 := by simp [tag,h]
  have ty (i : (Fin size)) (h : i ∈ Y) : tag i = 1 := by
    simp [tag,h,disjoint_right.mp hxy h]
  have tz (i : (Fin size)) (h : i ∈ Z) : tag i = 2 := by
    simp [tag,disjoint_right.mp hxz h,disjoint_right.mp hyz h]
  have hab : tag a ≠ tag b := by rw [tx a haX, ty b hbY]; decide
  have haP : a ∈ P := by simp [P,haX]
  have hbP : b ∈ P := by simp [P,hbY]
  refine assemble ha hb haP hbP tag hab ?_ h1 h0 ih
  intro r hr
  rcases hclass r hr with empty | full | ⟨ext,group⟩
  · exact .inl (fun i hi => (empty i hi).trans (empty a haP).symm)
  · exact .inl (fun i hi => (full i hi).trans (full a haP).symm)
  · refine Or.inr ⟨ext,?_⟩
    rcases group with h|h|h
    · exact ⟨0,fun i hi ri => tx i (h i hi ri)⟩
    · exact ⟨1,fun i hi ri => ty i (h i hi ri)⟩
    · exact ⟨2,fun i hi ri => tz i (h i hi ri)⟩

/-- Induct on the number of labels under consideration. A triangle in the
incomparability orientation produces a nontrivial block. Its internal
pieces and its contraction are both strictly smaller. -/
theorem order_exists (F : Set (Fin size → Bool)) (D : (Fin size) → (Fin size) → Prop)
    (hD : Tournament D) (hF : Rect F D) (U : Finset (Fin size)) : Solved F U := by
  induction hn : U.card using Nat.strong_induction_on generalizing F U with
  | h n smaller =>
    have ih (W : Finset (Fin size)) (h : W.card < U.card)
        (G : Set (Fin size → Bool)) (hg : Rect G D) : Solved G W :=
      smaller W.card (by omega) G hg W rfl
    by_cases h : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, Tri F D a b c
    · obtain ⟨a,ha,b,hb,c,hc,ht⟩ := h
      rcases single_or_dual hD hF ht with hs | hs
      · exact from_split ha hb (split_exists hD hF ht hs) (fun W hW => ih W hW F hF)
      · have ht' : Tri (dual F) D a b c :=
          ⟨dual_arrow ht.1,dual_arrow ht.2.1,dual_arrow ht.2.2⟩
        exact undual (from_split ha hb (split_exists hD (dual_rect hF) ht' hs)
          (fun W hW => ih W hW (dual F) (dual_rect hF)))
    · exact noTri_solved F D hD hF U h

end UniformOrder

theorem UniformOrder.permutation {size : ℕ} (F : Set (Fin size → Bool))
    (D : Fin size → Fin size → Prop) (hD : UniformOrder.Tournament D)
    (hF : UniformOrder.Rect F D) :
    ∃ e : Equiv.Perm (Fin size), UniformOrder.Rect F (fun i j => e i < e j) :=
  UniformOrder.solved_univ F (UniformOrder.order_exists F D hD hF Finset.univ)

theorem OMA.solution : OMA.R_mo_242171_R1_H2_R1.H1 := by
  exact fun F D hD hF => UniformOrder.permutation F D hD hF
