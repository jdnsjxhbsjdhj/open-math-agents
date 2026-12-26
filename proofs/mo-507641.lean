import OMAStatements.S_mo_507641

-- Problem: A lambda-set of reals that is not a Q-set
-- Upstream: formal-conjectures statements/mo-507641.lean:0 (declaration OMA.S_mo_507641.main)
-- Credit: @deetilya

/-!
A scale of length 𝔟 provides both the labels on the rows and the positions of the
nonblank rows. For each suitable limit a, fix one ladder below a. On a path with
indices a and b, the first index places the rows and the second determines how
slowly we move up the ladder.

A countable sample uses only countably many labels. Restricting to those labels
leaves countably many possible infinite supports. The tag sequences separate
the sample on each such support. Conversely, given open sets covering the finite
words, we choose a and then b so that one infinite path belongs to every open set.
-/

open Set Filter Topology Cardinal

noncomputable section
namespace LambdaExample

abbrev Row := ℕ → ℕ
abbrev Board := ℕ → Row

def Below (f g : Row) : Prop := ∀ᶠ n in atTop, f n ≤ g n

def Bounded (S : Set Row) : Prop := ∃ g, ∀ f ∈ S, Below f g


theorem Below.trans {f g h : Row} (h₁ : Below f g) (h₂ : Below g h) : Below f h :=
  (h₁.and h₂).mono fun _ h => h.1.trans h.2

theorem countable_bounded {S : Set Row} (h : S.Countable) : Bounded S := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, by simp⟩
  obtain ⟨u, rfl⟩ := h.exists_eq_range hs
  refine ⟨fun n => (Finset.range (n+1)).sup (fun i => u i n), ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (eventually_ge_atTop i).mono fun n hn =>
    Finset.le_sup (f := fun j => u j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem taller (g : Row) : ∃ f : Row, StrictMono f ∧ ∀ n, g n < f n := by
  refine ⟨fun n => (Finset.range (n+1)).sup g + (n+1), ?_, ?_⟩
  · intro i j hij
    exact Nat.add_lt_add_of_le_of_lt
      (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hij.le)))
      (Nat.succ_lt_succ hij)
  · intro n
    exact lt_of_le_of_lt (Finset.le_sup (f := g) (Finset.mem_range.mpr n.lt_succ_self))
      (Nat.lt_add_of_pos_right n.succ_pos)

/-- The initial segments have size below the minimum size of an unbounded family.
The individual functions increase strictly, as do the functions in the eventual order. -/
structure Scale (I : Type) [LinearOrder I] where
  f : I → Row
  inc : ∀ i, StrictMono (f i)
  rise : ∀ {i j}, i < j → ∀ᶠ n in atTop, f i n < f j n
  escape : ∀ g, ∃ i, ¬ Below (f i) g
  small : ∀ S : Set Row, #S < #I → Bounded S
  init : ∀ i : I, #(Iio i) < #I
  big : ℵ₀ < #I


/-- At each stage dominate all earlier choices and the current enumerated function.
Including the latter guarantees that the resulting family stays unbounded. -/
theorem buildScale {I : Type} [LinearOrder I] [WellFoundedLT I]
    (u : I → Row) (hu : ¬ Bounded (range u))
    (hs : ∀ S : Set Row, #S < #I → Bounded S)
    (hi : ∀ i : I, #(Iio i) < #I) (hb : ℵ₀ < #I) :
    Nonempty (Scale I) := by
  have step : ∀ (i : I) (w : ∀ j : I, j < i → Row), ∃ f : Row,
      StrictMono f ∧ Below (u i) f ∧
      ∀ j (hj : j < i), ∀ᶠ n in atTop, w j hj n < f n := by
    intro i w
    obtain ⟨g, hg⟩ := hs (range fun j : Iio i => w j j.2)
      (mk_range_le.trans_lt (hi i))
    obtain ⟨f, hf, ht⟩ := taller (fun n => max (g n) (u i n))
    refine ⟨f, hf, Eventually.of_forall fun n => (le_max_right _ _).trans (ht n).le, ?_⟩
    intro j hj
    exact (hg (w j hj) ⟨⟨j, hj⟩, rfl⟩).mono fun n hn =>
      lt_of_le_of_lt (hn.trans (le_max_left _ _)) (ht n)
  choose stage hnext using step
  let f : I → Row := wellFounded_lt.fix (C := fun _ : I => Row) stage
  have spec (i : I) : StrictMono (f i) ∧ Below (u i) (f i) ∧
      ∀ j, j < i → ∀ᶠ n in atTop, f j n < f i n := by
    have he : f i = stage i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    rw [he]
    exact hnext i (fun j _ => f j)
  refine ⟨⟨f, fun i => (spec i).1, fun {_ j} h => (spec j).2.2 _ h, ?_, hs, hi, hb⟩⟩
  intro g
  by_contra! h
  apply hu
  refine ⟨g, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (spec i).2.1.trans (h i)

/-- Take the least cardinal of an unbounded family and use its initial ordinal. -/
theorem scale_exists : ∃ b : Cardinal.{0}, Nonempty (Scale b.ord.ToType) := by
  let C : Set Cardinal.{0} := {b | ∃ S : Set Row, ¬ Bounded S ∧ #S = b}
  have hn : C.Nonempty := by
    refine ⟨#Row, univ, ?_, mk_univ⟩
    rintro ⟨g, hg⟩
    obtain ⟨n, h⟩ := (hg (fun n => g n + 1) trivial).exists
    exact (Nat.not_succ_le_self _) h
  obtain ⟨b, ⟨S, hS, rfl⟩, hmin⟩ := wellFounded_lt.has_min C hn
  let I := (Cardinal.mk S).ord.ToType
  have hI : #I = #S := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp hI
  refine ⟨#S, buildScale (I := I) (fun i => (e i).val) ?_ ?_ ?_ ?_⟩
  · rintro ⟨g, hg⟩
    apply hS
    refine ⟨g, fun x hx => hg x ?_⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro T ht
    by_contra h
    exact hmin #T ⟨T, h, rfl⟩ (ht.trans_eq hI)
  · intro i
    apply mk_Iio_lt
    rw [hI]
    exact (Ordinal.type_toType _).symm
  · rw [hI, ← not_le]
    exact fun h => hS (countable_bounded (le_aleph0_iff_set_countable.mp h))


namespace Scale

variable {I : Type} [LinearOrder I] (s : Scale I)

theorem before {i j : I} (h : i ≤ j) : Below (s.f i) (s.f j) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact Eventually.of_forall fun _ => le_rfl
  · exact (s.rise hlt).mono fun _ hn => hn.le

theorem inj : Function.Injective s.f := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨n, hn⟩ := (s.rise hij).exists
    rw [h] at hn
    exact (lt_irrefl _ hn).elim
  · exact hij
  · obtain ⟨n, hn⟩ := (s.rise hij).exists
    rw [h] at hn
    exact (lt_irrefl _ hn).elim

include s in
theorem above {L : Set I} (hL : L.Countable) : ∃ j, ∀ i ∈ L, i < j := by
  obtain ⟨g, hg⟩ := countable_bounded (hL.image s.f)
  obtain ⟨j, hj⟩ := s.escape g
  refine ⟨j, fun i hi => lt_of_not_ge fun h => hj ?_⟩
  exact (s.before h).trans (hg _ ⟨i, hi, rfl⟩)

/-- In either coding, the strict coordinate comparisons with a fixed bound
can be read by open tests. -/
def Reads (t : I → Row) : Prop :=
  ∀ k b : ℕ, ∃ U : Set Row, IsOpen U ∧ ∀ i, t i ∈ U ↔ s.f i k < b

theorem reads_f : s.Reads s.f := by
  intro k b
  exact ⟨(fun y : Row => y k) ⁻¹' Iio b,
    (isOpen_discrete _).preimage (continuous_apply k), fun _ => Iff.rfl⟩

theorem tag_exists (i : I) (n : ℕ) : ∃ k, n < s.f i k :=
  ⟨n + 1, lt_of_lt_of_le n.lt_succ_self (s.inc i).le_apply⟩

/-- At token number n, the tag is the least k with n < fᵢ(k). -/
def tag (i : I) (n : ℕ) : ℕ := Nat.find (s.tag_exists i n)

theorem tag_le (i : I) (n k : ℕ) : s.tag i n ≤ k ↔ n < s.f i k := by
  exact ⟨fun h => lt_of_lt_of_le (Nat.find_spec (s.tag_exists i n)) ((s.inc i).monotone h),
    Nat.find_min' (s.tag_exists i n)⟩

theorem reads_tag : s.Reads s.tag := by
  intro k b
  let V (n : ℕ) : Set Row := (fun y : Row => y n) ⁻¹' Ioi k
  refine ⟨⋃ n < b, V n, isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    (isOpen_discrete _).preimage (continuous_apply n), ?_⟩
  intro i
  simp only [mem_iUnion, V, mem_preimage, mem_Ioi]
  constructor
  · rintro ⟨n, hn, ht⟩
    exact lt_of_le_of_lt (le_of_not_gt fun h => ht.not_ge ((s.tag_le i n k).mpr h)) hn
  · intro h
    exact ⟨_, h, lt_of_not_ge fun ht => lt_irrefl _ ((s.tag_le i _ k).mp ht)⟩

theorem Reads.inj {s : Scale I} {t : I → Row} (ht : s.Reads t) : Function.Injective t := by
  intro i j h
  apply s.inj
  funext k
  have he (b : ℕ) : s.f i k < b ↔ s.f j k < b := by
    obtain ⟨U, _, hu⟩ := ht k b
    rw [← hu, ← hu, h]
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((he _).mpr h))
    (le_of_not_gt fun h => lt_irrefl _ ((he _).mp h))

/-- The part strictly below j is determined by passing infinitely many tests. -/
theorem cut {t : I → Row} (ht : s.Reads t) (j : I) :
    ∃ U : Set Row, IsGδ U ∧ ∀ i, t i ∈ U ↔ i < j := by
  choose V ho hv using fun k => ht k (s.f j k)
  refine ⟨⋂ m : ℕ, ⋃ k ≥ m, V k, IsGδ.iInter_of_isOpen fun _ =>
    isOpen_iUnion fun k => isOpen_iUnion fun _ => ho k, ?_⟩
  intro i
  simp only [mem_iInter, mem_iUnion, hv]
  constructor
  · intro h
    by_contra! hij
    obtain ⟨m, hm⟩ := eventually_atTop.mp (s.before hij)
    obtain ⟨k, hk, hlt⟩ := h m
    exact hlt.not_ge (hm k hk)
  · intro hij m
    obtain ⟨k, hkm, hlt⟩ := ((eventually_ge_atTop m).and (s.rise hij)).exists
    exact ⟨k, hkm, hlt⟩

/-- All countable samples of either the labels or the tags are relative Gδ. -/
theorem separate {t : I → Row} (ht : s.Reads t) {L : Set I} (hL : L.Countable) :
    ∃ G : Set Row, IsGδ G ∧ ∀ i, t i ∈ G ↔ i ∈ L := by
  rcases L.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, IsGδ.empty, fun _ => Iff.rfl⟩
  obtain ⟨j, hj⟩ := s.above hL
  obtain ⟨U, hu, hc⟩ := s.cut ht j
  obtain ⟨d, hd⟩ := hL.exists_eq_range hn
  -- In the small initial segment, bound the first differences from the sample.
  -- The extra uniform length m takes care of finitely many exceptions at each point.
  let r (i : Iio j) (k : ℕ) := PiNat.firstDiff (t i) (t (d k)) + 1
  obtain ⟨g, hg⟩ := s.small (range r) (mk_range_le.trans_lt (s.init j))
  let V (m : ℕ) := ⋃ k : ℕ, PiNat.cylinder (t (d k)) (max (g k) m)
  have hv (m : ℕ) : IsOpen (V m) :=
    isOpen_iUnion fun k => PiNat.isOpen_cylinder (fun _ => ℕ) _ _
  refine ⟨U ∩ ⋂ m, V m, hu.inter (IsGδ.iInter_of_isOpen hv), ?_⟩
  intro i
  constructor
  · rintro ⟨hi, h⟩
    by_contra hnL
    let z : Iio j := ⟨i, (hc i).mp hi⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg _ (mem_range_self z))
    let m := (Finset.range N).sup (r z)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp h m)
    have hle : r z k ≤ max (g k) m := by
      rcases lt_or_ge k N with hlt | hge
      · exact le_max_of_le_right (Finset.le_sup (f := r z) (Finset.mem_range.mpr hlt))
      · exact le_max_of_le_left (hN k hge)
    have hne : t i ≠ t (d k) := by
      intro he
      apply hnL
      rw [hd]
      exact ⟨k, (ht.inj he).symm⟩
    exact PiNat.apply_firstDiff_ne hne (PiNat.mem_cylinder_iff.mp hk _ hle)
  · intro hi
    refine ⟨(hc i).mpr (hj i hi), mem_iInter.mpr fun m => ?_⟩
    rw [hd] at hi
    obtain ⟨k, rfl⟩ := hi
    exact mem_iUnion.mpr ⟨k, PiNat.self_mem_cylinder _ _⟩


/-- First indices are limits approached by a sequence from below. -/
def Peak (J : Type) [LinearOrder J] := {a : J //
  ∃ l : ℕ → J, StrictMono l ∧ (∀ n, l n < a) ∧ ∀ i < a, ∃ n, i < l n}

def ladder (a : Peak I) : ℕ → I := a.property.choose

theorem ladder_inc (a : Peak I) : StrictMono (ladder a) :=
  a.property.choose_spec.1

theorem ladder_lt (a : Peak I) (n : ℕ) : ladder a n < a.val :=
  a.property.choose_spec.2.1 n

theorem ladder_cofinal (a : Peak I) (i : I) (hi : i < a.val) :
    ∃ n, i < ladder a n :=
  a.property.choose_spec.2.2 i hi

/-- An entire family of tests indexed by finite sets from a proper initial segment
and one integer still has size below the bounding number. -/
theorem next_index (q : Finset I → ℕ → Row) (i : I) :
    ∃ j, i < j ∧ ∀ F : Finset I, (∀ x ∈ F, x < i) → ∀ k, ¬ Below (s.f j) (q F k) := by
  classical
  let A := Finset (Iio i) × ℕ
  have hF : #(Finset (Iio i)) < #I := by
    have h : #(Finset (Iio i)) ≤ #(List (Iio i)) :=
      mk_le_of_surjective List.toFinset_surjective
    exact (h.trans (mk_list_le_max _)).trans_lt (max_lt s.big (s.init i))
  have hA : #A < #I := by
    dsimp [A]
    rw [mk_prod, lift_id, lift_id, mk_nat]
    exact Cardinal.mul_lt_of_lt s.big.le hF s.big
  let u (p : A) := q (p.1.image Subtype.val) p.2
  obtain ⟨g, hg⟩ := s.small (range u) (mk_range_le.trans_lt hA)
  obtain ⟨j, hj⟩ := s.escape (fun n => max (s.f i n) (g n))
  refine ⟨j, lt_of_not_ge fun h => hj ((s.before h).mono fun _ hn =>
    le_max_of_le_left hn), ?_⟩
  intro F hf k h
  have hm : q F k ∈ range u := by
    refine ⟨(F.subtype (· < i), k), ?_⟩
    have he : (F.subtype (· < i)).image Subtype.val = F := by
      ext x
      simp only [Finset.mem_image, Finset.mem_subtype]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hf x hx⟩, hx, rfl⟩
    exact congrArg (fun t => q t k) he
  exact hj ((h.trans (hg _ hm)).mono fun _ hn => le_max_of_le_right hn)

section
variable [WellFoundedLT I]

/-- Choose a limit escaping all the tests based on finite sets below that limit.
The sequence d used to reach it may differ from its previously fixed ladder. -/
theorem diagonal (q : Finset I → ℕ → Row) :
    ∃ a : Peak I, ∀ F : Finset I, (∀ x ∈ F, x < a.val) →
      ∀ k, ¬ Below (s.f a.val) (q F k) := by
  classical
  choose b hlt hq using s.next_index q
  obtain ⟨i, _⟩ := s.escape 0
  let d : ℕ → I := Nat.rec i (fun _ j => b j)
  have hd : StrictMono d := strictMono_nat_of_lt_succ fun n => hlt (d n)
  let T := {a : I | ∀ n, d n < a}
  obtain ⟨j, hj⟩ := s.above (countable_range d)
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min T
    ⟨j, fun n => hj _ (mem_range_self n)⟩
  have cofinal : ∀ x < a, ∃ n, x < d n := by
    intro x hx
    by_contra! h
    apply hmin x _ hx
    exact fun n => lt_of_lt_of_le (hd n.lt_succ_self) (h (n+1))
  refine ⟨⟨a, d, hd, ha, cofinal⟩, ?_⟩
  intro F hf k h
  have hb : ∃ n, ∀ x ∈ F, x < d n := by
    clear h
    change ∀ x ∈ F, x < a at hf
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x F _ ih =>
      obtain ⟨m, hm⟩ := cofinal x (hf x (Finset.mem_insert_self _ _))
      obtain ⟨n, hn⟩ := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
      refine ⟨max m n, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hm.trans_le (hd.monotone (le_max_left _ _))
      · exact (hn y hy).trans_le (hd.monotone (le_max_right _ _))
  obtain ⟨n, hn⟩ := hb
  exact hq (d n) F hn k ((s.before (ha (n+1)).le).trans h)

/-- Countably many labels can be cofinal in only countably many first indices. -/
def limits (L : Set I) : Set (Peak I) :=
  {a | ∀ x < a.val, ∃ y ∈ L, x < y ∧ y < a.val}

/-- A cut of L is either all of L or determined by the first label outside it.
A cofinal cut determines its limit uniquely. -/
theorem countable_limits {L : Set I} (hL : L.Countable) : (limits L).Countable := by
  let cutAt (i : I) := L ∩ Iio i
  let c (a : Peak I) := cutAt a.val
  have separateCuts (a b : Peak I) (hb : b ∈ limits L) (h : a.val < b.val) :
      c a ≠ c b := by
    obtain ⟨y, hy, ha, hby⟩ := hb a.val h
    intro he
    have hmem : y ∈ c b := ⟨hy, hby⟩
    rw [← he] at hmem
    exact ha.not_ge (show y < a.val from hmem.2).le
  have hc : InjOn c (limits L) := by
    intro a ha b hb he
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (separateCuts a b hb h he).elim
    · exact Subtype.ext h
    · exact (separateCuts b a ha h he.symm).elim
  apply countable_of_injective_of_countable_image hc
  apply ((hL.image cutAt).insert L).mono
  rintro _ ⟨a, _, rfl⟩
  by_cases hn : (L ∩ Ici a.val).Nonempty
  · obtain ⟨j, ⟨hj, hle⟩, hmin⟩ := wellFounded_lt.has_min _ hn
    right
    refine ⟨j, hj, ?_⟩
    ext x
    exact ⟨fun h => ⟨h.1, lt_of_not_ge fun hs => hmin x ⟨h.1, hs⟩ h.2⟩,
      fun h => ⟨h.1, lt_of_lt_of_le h.2 hle⟩⟩
  · left
    ext x
    exact ⟨fun h => h.1, fun hx => ⟨hx, lt_of_not_ge fun he => hn ⟨x, hx, he⟩⟩⟩


end

/-- The head distinguishes the blank row from a token. The tail is its label. -/
def token (k : ℕ) (y : Row) : Row
  | 0 => k + 1
  | n + 1 => y n

def tailAt (p : ℕ) (x : Board) : Row := fun n => x p (n+1)

theorem continuous_tail (p : ℕ) : Continuous (tailAt p) :=
  continuous_pi fun n => (continuous_apply (n+1)).comp (continuous_apply p)

theorem continuous_head (p : ℕ) : Continuous (fun x : Board => x p 0) :=
  (continuous_apply 0).comp (continuous_apply p)

def alphabet (s : Scale I) (L : Set I) : Set Row :=
  insert 0 (range fun u : ℕ × L => token u.1 (s.f u.2))

theorem countable_alphabet {L : Set I} (hL : L.Countable) : (s.alphabet L).Countable := by
  have := hL.to_subtype
  exact (countable_range _).insert _

theorem token_mem {L : Set I} {i : I} (h : i ∈ L) (k : ℕ) :
    token k (s.f i) ∈ s.alphabet L :=
  Or.inr ⟨(k, ⟨i, h⟩), rfl⟩

/-- At position fₐ(n), place a token with the current tag and its ladder label. -/
def path (a : Peak I) (b : I) : Board :=
  Function.extend (s.f a.val)
    (fun n => token (s.tag b n) (s.f (ladder a (s.tag b n)))) 0

theorem path_at (a : Peak I) (b : I) (n : ℕ) :
    s.path a b (s.f a.val n) = token (s.tag b n) (s.f (ladder a (s.tag b n))) :=
  (s.inc a.val).injective.extend_apply _ _ _

theorem path_off (a : Peak I) (b : I) (p : ℕ) (hp : p ∉ range (s.f a.val)) :
    s.path a b p = 0 := Function.extend_apply' _ _ _ hp

theorem path_head (a : Peak I) (b : I) (n : ℕ) :
    s.path a b (s.f a.val n) 0 = s.tag b n + 1 := by
  rw [s.path_at]
  rfl

theorem path_tail (a : Peak I) (b : I) (n : ℕ) :
    tailAt (s.f a.val n) (s.path a b) = s.f (ladder a (s.tag b n)) := by
  funext k
  rw [tailAt, s.path_at]
  rfl

def readTags (a : Peak I) (x : Board) : Row := fun n => x (s.f a.val n) 0 - 1

theorem continuous_tags (a : Peak I) : Continuous (s.readTags a) :=
  continuous_pi fun _ =>
    (continuous_of_discreteTopology (f := fun j : ℕ => j - 1)).comp (continuous_head _)

theorem path_tags (a : Peak I) (b : I) : s.readTags a (s.path a b) = s.tag b := by
  funext n
  simp [readTags, s.path_head]

theorem path_inj (a : Peak I) : Function.Injective (s.path a) := by
  intro b c h
  apply s.reads_tag.inj
  rw [← s.path_tags a b, h, s.path_tags]

def supp (x : Board) := {p | x p 0 ≠ 0}

theorem path_support (a : Peak I) (b : I) : supp (s.path a b) = range (s.f a.val) := by
  ext p
  constructor
  · intro h
    by_contra hn
    exact h (by rw [s.path_off a b p hn]; rfl)
  · rintro ⟨n, rfl⟩
    change s.path a b (s.f a.val n) 0 ≠ 0
    rw [s.path_head]
    exact Nat.succ_ne_zero _

theorem closed_support (R : Set ℕ) : IsClosed {x : Board | supp x = R} := by
  let test (p : ℕ) : Set ℕ := {j | j ≠ 0 ↔ p ∈ R}
  have he : {x : Board | supp x = R} =
      ⋂ p, (fun x : Board => x p 0) ⁻¹' test p := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, test]
    exact Set.ext_iff
  rw [he]
  exact isClosed_iInter fun p => (isClosed_discrete _).preimage (continuous_head p)

theorem eq_of_same_support {a c : Peak I} {b : I}
    (h : supp (s.path a b) = range (s.f c.val)) : a = c := by
  rw [s.path_support] at h
  exact Subtype.ext (s.inj (((s.inc a.val).range_inj (s.inc c.val)).mp h))

/-- Finite words, followed by blank rows. -/
def words (K : Set Row) : Set Board :=
  {x | (∀ p, x p ∈ K) ∧ ∃ r : ℕ, ∀ p ≥ r, x p = 0}

def pad {K : Set Row} {r : ℕ} (w : Fin r → K) : Board :=
  fun p => if h : p < r then (w ⟨p,h⟩).val else 0

theorem pad_mem {K : Set Row} (hz : 0 ∈ K) {r : ℕ} (w : Fin r → K) :
    pad w ∈ words K := by
  refine ⟨fun p => ?_, r, fun p hp => ?_⟩
  · unfold pad
    split
    · exact Subtype.property _
    · exact hz
  · exact dif_neg (not_lt.mpr hp)

theorem countable_words {K : Set Row} (hK : K.Countable) : (words K).Countable := by
  have := hK.to_subtype
  apply (show (⋃ r : ℕ, range (@pad K r)).Countable from
    countable_iUnion fun _ => countable_range _).mono
  rintro x ⟨hx, r, hr⟩
  refine mem_iUnion.mpr ⟨r, (fun n => ⟨x n, hx _⟩), ?_⟩
  funext p
  simp only [pad]
  split
  · rfl
  · exact (hr p (by omega)).symm

def E : Set Board := words (s.alphabet univ)

/-- The desired space before embedding it in the real line. -/
def X : Set Board := s.E ∪ {x | ∃ (a : Peak I) (b : I), x = s.path a b}

theorem path_not_E (a : Peak I) (b : I) : s.path a b ∉ s.E := by
  rintro ⟨_, r, hr⟩
  have h := congrFun (hr (s.f a.val r) (s.inc a.val).le_apply) 0
  rw [s.path_head] at h
  exact Nat.succ_ne_zero _ h


theorem E_support {x : Board} (hx : x ∈ s.E) (a : Peak I) :
    supp x ≠ range (s.f a.val) := by
  obtain ⟨r, hr⟩ := hx.2
  intro he
  have h : s.f a.val r ∈ supp x := he.symm ▸ mem_range_self r
  exact h (congrFun (hr _ (s.inc a.val).le_apply) 0)

theorem legal {x : Board} (hx : x ∈ s.X) (p : ℕ) : x p ∈ s.alphabet univ := by
  rcases hx with he | ⟨a, b, rfl⟩
  · exact he.1 p
  by_cases h : p ∈ range (s.f a.val)
  · obtain ⟨n, rfl⟩ := h
    rw [s.path_at]
    exact s.token_mem (mem_univ _) _
  · rw [s.path_off a b p h]
    exact Or.inl rfl

/-- Select a countable alphabet containing every row of a sample. -/
def labels (D : Set Board) := s.f ⁻¹' (⋃ p : ℕ, tailAt p '' D)

theorem countable_labels {D : Set Board} (hd : D.Countable) : (s.labels D).Countable :=
  (countable_iUnion fun p : ℕ => hd.image (tailAt p)).preimage s.inj

def gate (G : Set Row) : Set Board :=
  ⋂ p, ({x : Board | x p 0 = 0} ∪ tailAt p ⁻¹' G)

theorem gate_gdelta {G : Set Row} (hg : IsGδ G) : IsGδ (gate G) := by
  refine IsGδ.iInter fun p => IsGδ.union ?_ (hg.preimage (continuous_tail p))
  exact ((isOpen_discrete ({0} : Set ℕ)).preimage (continuous_head p)).isGδ

theorem sample_gate {D : Set Board} (hs : D ⊆ s.X) {G : Set Row}
    (hg : ∀ i, s.f i ∈ G ↔ i ∈ s.labels D) : D ⊆ gate G := by
  intro x hx
  apply mem_iInter.mpr
  intro p
  rcases s.legal (hs hx) p with hz | ⟨⟨k,i⟩, he⟩
  · left
    change x p 0 = 0
    rw [hz]
    rfl
  · have he' : tailAt p x = s.f i := by
      funext n
      rw [tailAt, ← he]
      rfl
    right
    change tailAt p x ∈ G
    rw [he', hg]
    exact mem_iUnion.mpr ⟨p, x, hx, he'⟩

theorem gate_finite {L : Set I} (hl : L.Countable) {G : Set Row}
    (hg : ∀ i, s.f i ∈ G ↔ i ∈ L) : (s.E ∩ gate G).Countable := by
  apply (countable_words (s.countable_alphabet hl)).mono
  rintro x ⟨hx, h⟩
  refine ⟨?_, hx.2⟩
  intro p
  rcases hx.1 p with hz | ⟨⟨k,i⟩, he⟩
  · exact Or.inl hz
  · have hne : x p 0 ≠ 0 := by
      rw [← he]
      exact Nat.succ_ne_zero _
    have htail : tailAt p x ∈ G := (mem_iInter.mp h p).resolve_left hne
    have he' : tailAt p x = s.f i := by
      funext n
      rw [tailAt, ← he]
      rfl
    rw [he', hg] at htail
    rw [← he]
    exact s.token_mem htail k

theorem path_limit {L : Set I} {G : Set Row} (hg : ∀ i, s.f i ∈ G ↔ i ∈ L)
    {a : Peak I} {b : I} (h : s.path a b ∈ gate G) : a ∈ limits L := by
  intro x hx
  obtain ⟨k, hk⟩ := ladder_cofinal a x hx
  let n := s.f b k
  have hkn : k < s.tag b n :=
    lt_of_not_ge fun hv => lt_irrefl _ ((s.tag_le b n k).mp hv)
  refine ⟨ladder a (s.tag b n), ?_, hk.trans (ladder_inc a hkn), ladder_lt a _⟩
  have hn : s.path a b (s.f a.val n) 0 ≠ 0 := by
    rw [s.path_head]
    exact Nat.succ_ne_zero _
  have ht : tailAt (s.f a.val n) (s.path a b) ∈ G :=
    (mem_iInter.mp h _).resolve_left hn
  rwa [s.path_tail, hg] at ht

/-- On one closed support, read all tags. Outside that support accept every point. -/
theorem on_support {D : Set Board} (hd : D.Countable) (hs : D ⊆ s.X) (a : Peak I) :
    ∃ W : Set Board, IsGδ W ∧ D ⊆ W ∧ ∀ b, s.path a b ∈ W → s.path a b ∈ D := by
  obtain ⟨G, hg, ht⟩ := s.separate s.reads_tag (hd.preimage (s.path_inj a))
  let C := {x : Board | supp x = range (s.f a.val)}
  refine ⟨Cᶜ ∪ s.readTags a ⁻¹' G, (closed_support _).isOpen_compl.isGδ.union
    (hg.preimage (s.continuous_tags a)), ?_, ?_⟩
  · intro x hx
    by_cases he : x ∈ C
    · right
      rcases hs hx with hE | ⟨c, b, rfl⟩
      · exact (s.E_support hE a he).elim
      have heq : c = a := s.eq_of_same_support he
      subst c
      change s.readTags a (s.path a b) ∈ G
      rw [s.path_tags, ht]
      exact hx
    · exact Or.inl he
  · intro b hb
    have h : s.readTags a (s.path a b) ∈ G :=
      hb.resolve_left fun hn => hn (s.path_support a b)
    rw [s.path_tags, ht] at h
    exact h

/-- Intersect the label restriction with the tests on the remaining supports,
and delete the countably many unwanted finite words. -/
theorem lambda [WellFoundedLT I] {D : Set Board} (hd : D.Countable) (hs : D ⊆ s.X) :
    ∃ T : Set Board, IsGδ T ∧ ∀ x ∈ s.X, x ∈ T ↔ x ∈ D := by
  have hl := s.countable_labels hd
  obtain ⟨G, hg, ht⟩ := s.separate s.reads_f hl
  have hD := s.sample_gate hs ht
  have hE : ((s.E ∩ gate G) \ D).Countable :=
    (s.gate_finite hl ht).mono sdiff_subset
  choose W hw hwD hwp using s.on_support hd hs
  let V := ⋂ a ∈ limits (s.labels D), W a
  have hv : IsGδ V := IsGδ.biInter (countable_limits hl) fun a _ => hw a
  refine ⟨gate G ∩ ((s.E ∩ gate G) \ D)ᶜ ∩ V,
    ((gate_gdelta hg).inter hE.isGδ_compl).inter hv, ?_⟩
  intro x hx
  constructor
  · rintro ⟨⟨hgate, he⟩, h⟩
    rcases hx with hfin | ⟨a,b,rfl⟩
    · exact by_contra fun hn => he ⟨⟨hfin, hgate⟩, hn⟩
    · exact hwp a b (mem_iInter₂.mp h a (s.path_limit ht hgate))
  · intro hxD
    exact ⟨⟨hD hxD, fun hn => hn.2 hxD⟩, mem_iInter₂.mpr fun a _ => hwD a hxD⟩


/- Open sets containing the finite words impose bounds on the positions
of the first few tokens of any path they omit. -/

theorem open_length {U : Set Board} (ho : IsOpen U) {y : Board} (hy : y ∈ U) :
    ∃ h : ℕ, ∀ x : Board, (∀ p < h, x p = y p) → x ∈ U := by
  have hn := ho.mem_nhds hy
  rw [nhds_pi] at hn
  obtain ⟨P, t, ht, hsub⟩ := Filter.mem_pi'.mp hn
  refine ⟨P.sup id + 1, fun x hx => hsub ?_⟩
  intro p hp
  have hle : p ≤ P.sup id := Finset.le_sup (f := id) hp
  rw [hx p (Nat.lt_succ_of_le hle)]
  exact mem_of_mem_nhds (ht p)

theorem uniform_length {K : Set Row} (hf : K.Finite) (hz : 0 ∈ K)
    {U : Set Board} (ho : IsOpen U) (hw : words K ⊆ U) (r : ℕ) :
    ∃ h : ℕ, r ≤ h ∧ ∀ x : Board, (∀ p < r, x p ∈ K) →
      (∀ p, r ≤ p → p < h → x p = 0) → x ∈ U := by
  have := hf.to_subtype
  choose d hd using fun w : Fin r → K => open_length ho (hw (pad_mem hz w))
  obtain ⟨m, hm⟩ := (finite_range d).bddAbove
  refine ⟨max r m, le_max_left _ _, ?_⟩
  intro x hx hzero
  let w (p : Fin r) : K := ⟨x p, hx p p.2⟩
  apply hd w
  intro p hp
  by_cases h : p < r
  · rw [pad, dif_pos h]
  · rw [pad, dif_neg h]
    exact hzero p (le_of_not_gt h)
      (hp.trans_le ((hm (mem_range_self w)).trans (le_max_right _ _)))

/-- If x misses U and the first n tokens are allowed, token n must occur before
q(n). The token at position t(n) can itself lie outside K. -/
theorem position_bound {K : Set Row} (hf : K.Finite) (hz : 0 ∈ K)
    {U : Set Board} (ho : IsOpen U) (hw : words K ⊆ U) :
    ∃ q : Row, ∀ (t : Row) (x : Board), StrictMono t →
      (∀ p, p ∉ range t → x p = 0) → x ∉ U →
      ∀ n, (∀ j < n, x (t j) ∈ K) → t n < q n := by
  choose H hr hH using uniform_length hf hz ho hw
  let q : Row := Nat.rec (H 0) (fun _ z => H z)
  refine ⟨q, ?_⟩
  intro t x ht hoff hout
  have step (n r : ℕ) (prev : ∀ j < n, t j < r) (ok : ∀ j < n, x (t j) ∈ K) :
      t n < H r := by
    by_contra! h
    apply hout
    apply hH r x
    · intro p hp
      by_cases he : p ∈ range t
      · obtain ⟨j, rfl⟩ := he
        exact ok j (ht.lt_iff_lt.mp (hp.trans_le ((hr r).trans h)))
      · rwa [hoff p he]
    · intro p hp hp'
      apply hoff
      rintro ⟨j, rfl⟩
      exact hp.not_gt (prev j (ht.lt_iff_lt.mp (hp'.trans_le h)))
  intro n
  induction n with
  | zero => exact step 0 0 (by simp)
  | succ n ih =>
    intro ok
    have hn := ih fun j hj => ok j (Nat.lt_succ_of_lt hj)
    exact step (n+1) (q n) (fun j hj =>
      (ht.monotone (Nat.le_of_lt_succ hj)).trans_lt hn) ok

def finiteAlphabet (F : Finset I) (k : ℕ) : Set Row :=
  insert 0 (range fun u : Fin (k+1) × F => token u.1 (s.f u.2))

theorem finiteAlphabet_finite (F : Finset I) (k : ℕ) : (s.finiteAlphabet F k).Finite :=
  (finite_range _).insert _

theorem finiteAlphabet_sub (F : Finset I) (k : ℕ) :
    words (s.finiteAlphabet F k) ⊆ s.E := by
  rintro x ⟨hx, hr⟩
  refine ⟨?_, hr⟩
  intro p
  rcases hx p with h | ⟨⟨j,i⟩, he⟩
  · exact Or.inl h
  · rw [← he]
    exact s.token_mem (mem_univ i.val) j

def levels (a : Peak I) (k : ℕ) : Finset I :=
  (Finset.range (k+1)).image (ladder a)

theorem in_levels (a : Peak I) {j k : ℕ} (h : j ≤ k) : ladder a j ∈ levels a k :=
  Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩

theorem levels_lt (a : Peak I) (k : ℕ) : ∀ i ∈ levels a k, i < a.val := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact ladder_lt a j

theorem allowed (a : Peak I) (b : I) {n k : ℕ} (h : n < s.f b k) :
    s.path a b (s.f a.val n) ∈ s.finiteAlphabet (levels a k) k := by
  have ht := (s.tag_le b n k).mpr h
  rw [s.path_at]
  exact Or.inr ⟨(⟨s.tag b n, Nat.lt_succ_of_le ht⟩, ⟨_, in_levels a ht⟩), rfl⟩

/-- First choose a to escape the bounds for all finite initial pieces of its
ladder. Then choose a single b whose tags advance slowly enough for infinitely
many k. The first k + 1 open sets are handled together. -/
theorem hit [WellFoundedLT I] (U : ℕ → Set Board) (ho : ∀ m, IsOpen (U m))
    (he : ∀ m, s.E ⊆ U m) : ∃ (a : Peak I) (b : I), ∀ m, s.path a b ∈ U m := by
  let V (k : ℕ) := ⋂ m ∈ Finset.range (k+1), U m
  have hv (k : ℕ) : IsOpen (V k) := isOpen_biInter_finset fun m _ => ho m
  have hw (F : Finset I) (k : ℕ) : words (s.finiteAlphabet F k) ⊆ V k :=
    fun _ hx => mem_iInter₂.mpr fun m _ => he m (s.finiteAlphabet_sub F k hx)
  choose q hq using fun (F : Finset I) (k : ℕ) =>
    position_bound (s.finiteAlphabet_finite F k) (Or.inl rfl) (hv k) (hw F k)
  obtain ⟨a, ha⟩ := s.diagonal q
  have good (k : ℕ) : ∃ n, q (levels a k) k n < s.f a.val n := by
    by_contra! h
    exact ha _ (levels_lt a k) k (Eventually.of_forall h)
  choose N hN using good
  obtain ⟨b, hb⟩ := s.escape N
  refine ⟨a, b, ?_⟩
  intro m
  obtain ⟨k, hmk, hk⟩ := frequently_atTop.mp (not_eventually.mp hb) m
  have hV : s.path a b ∈ V k := by
    by_contra h
    have hu := hq (levels a k) k _ (s.path a b) (s.inc a.val)
      (s.path_off a b) h (N k) (fun j hj => s.allowed a b (hj.trans (lt_of_not_ge hk)))
    exact (hN k).not_ge hu.le
  exact mem_iInter₂.mp hV m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))


theorem all_countable [WellFoundedLT I] (A : Set s.X) (hc : A.Countable) : IsGδ A := by
  obtain ⟨T, ht, h⟩ := s.lambda (hc.image Subtype.val) (by
    rintro _ ⟨x, _, rfl⟩
    exact x.property)
  have he : A = (Subtype.val : s.X → Board) ⁻¹' T := by
    ext x
    change x ∈ A ↔ x.val ∈ T
    rw [h _ x.property]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, by
      rintro ⟨y, hy, he⟩
      exact Subtype.ext he ▸ hy⟩
  rw [he]
  exact ht.preimage continuous_subtype_val

theorem bad [WellFoundedLT I] : ¬ IsGδ ((Subtype.val : s.X → Board) ⁻¹' s.E) := by
  intro h
  obtain ⟨V, hv, he⟩ := h.eq_iInter_nat
  choose U hu hU using fun m => IsInducing.subtypeVal.isOpen_iff.mp (hv m)
  have hsub (m : ℕ) : s.E ⊆ U m := by
    intro x hx
    let y : s.X := ⟨x, Or.inl hx⟩
    have hy : y ∈ (Subtype.val : s.X → Board) ⁻¹' s.E := hx
    rw [he] at hy
    change y ∈ (Subtype.val : s.X → Board) ⁻¹' U m
    rw [hU]
    exact mem_iInter.mp hy m
  obtain ⟨a, b, hp⟩ := s.hit U hu hsub
  let z : s.X := ⟨s.path a b, Or.inr ⟨a, b, rfl⟩⟩
  apply s.path_not_E a b
  change z ∈ (Subtype.val : s.X → Board) ⁻¹' s.E
  rw [he]
  exact mem_iInter.mpr fun m => by rw [← hU]; exact hp m

end Scale

/-- Encode each natural by a point of the Cantor space and flatten twice. -/
theorem encode_product {Y : Type} [TopologicalSpace Y]
    {e : Y → ℕ → Bool} (he : IsEmbedding e) :
    ∃ f : (ℕ → Y) → ℕ → Bool, IsEmbedding f := by
  have h : IsEmbedding (Pi.map (fun _ : ℕ => e)) :=
    IsEmbedding.piMap (A := fun _ : ℕ => Y) (B := fun _ => ℕ → Bool) (fun _ => he)
  exact ⟨_, cantorSpaceHomeomorphNatToCantorSpace.symm.isEmbedding.comp h⟩

theorem encode_board : ∃ f : Board → ℝ, IsEmbedding f := by
  obtain ⟨_, hn⟩ := exists_topology_isEmbedding_nat (ℕ → Bool)
  obtain ⟨_, hr⟩ := encode_product hn
  obtain ⟨_, hb⟩ := encode_product hr
  exact ⟨_, IsEmbedding.subtypeVal.comp (cantorSetHomeomorphNatToBool.symm.isEmbedding.comp hb)⟩

theorem result :
    ∃ X : Set ℝ, ¬ X.Countable ∧
      (∀ A : Set X, A.Countable → IsGδ A) ∧
      ∃ B : Set X, ¬ IsGδ B := by
  obtain ⟨b, ⟨s⟩⟩ := scale_exists
  obtain ⟨f, hf⟩ := encode_board
  let X := f '' s.X
  let e : s.X ≃ₜ X := hf.homeomorphImage s.X
  have hl (A : Set X) (hc : A.Countable) : IsGδ A := by
    have h := (s.all_countable _ (hc.preimage e.injective)).preimage e.symm.continuous
    have he : e.symm ⁻¹' (e ⁻¹' A) = A := by ext x; simp
    rwa [he] at h
  let E := (Subtype.val : s.X → Board) ⁻¹' s.E
  have hn : ¬ IsGδ (e.symm ⁻¹' E) := by
    intro h
    apply s.bad
    have he : e ⁻¹' (e.symm ⁻¹' E) = E := by ext x; simp
    have h' := h.preimage e.continuous
    rwa [he] at h'
  refine ⟨X, ?_, hl, e.symm ⁻¹' E, hn⟩
  intro hc
  have := hc.to_subtype
  exact hn (hl _ (countable_univ.mono (subset_univ _)))

end LambdaExample

end

theorem OMA.solution : type_of% @OMA.S_mo_507641.main := by
  exact LambdaExample.result
