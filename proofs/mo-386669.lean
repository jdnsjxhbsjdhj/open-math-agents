import OMAStatements.S_mo_386669

noncomputable section

namespace AtomSpace

open OMA.S_mo_386669 Cardinal

variable {A I : Type} [LinearOrder I]

structure Codes (A I : Type) [LinearOrder I] where
  U : I → Type
  code : ∀ i : I, (Set A × (∀ j : Set.Iio i, Set (U j))) ↪ U i
  cluster : ∀ f : I → (∀ i, U i), ∃ g : ∀ i, U i,
      ∀ i j : I, ∃ k ≥ j, ∀ l ≤ i, f k l = g l

instance [WellFoundedLT I] : WellFoundedRelation I :=
  ⟨(· < ·),wellFounded_lt⟩

def stage (A : Type) [WellFoundedLT I] (i : I) : Type :=
  Set A × (∀ j : Set.Iio i, Set (stage A j))
termination_by i
decreasing_by exact j.2

structure Tree (C : Codes A I) where
  D : Set A
  i : I
  B : Set (C.U i)
  f : B → Tree C

variable {C : Codes A I}

def children (t : Tree C) := Set.range t.f

def look [WellFoundedLT I] (i : I) (t : Tree C) : C.U i :=
  C.code i (t.D,fun j => look j '' children t)
termination_by i
decreasing_by exact j.2

variable [WellFoundedLT I] [Nonempty I] [NoMaxOrder I]

lemma codesExist (h : IndexPrinciple I) (ha : #A < #I) : Nonempty (Codes A I) := by
  have sm (i : I) : #(stage A i) < #I := by
    induction i using WellFoundedLT.induction with
    | ind i ih => rw [stage]; exact h.size A ha i _ fun j => ih j j.2
  exact ⟨stage A,fun i => (Equiv.cast (by rw [stage])).toEmbedding,h.branch _ sm⟩

lemma same_iff (i : I) (t u : Tree C) :
    look i t = look i u ↔ t.D = u.D ∧ ∀ j < i, look j '' children t = look j '' children u := by
  rw [look,look,(C.code i).injective.eq_iff,Prod.mk.injEq,funext_iff,Subtype.forall]
  exact Iff.rfl

lemma lower {i j : I} (h : j ≤ i) {t u : Tree C} (he : look i t = look i u) :
    look j t = look j u := by
  rw [same_iff] at *
  exact ⟨he.1,fun l hl => he.2 l (hl.trans_le h)⟩

def Space (C : Codes A I) := {x : (∀ i, C.U i) // ∀ i, ∃ t : Tree C, ∀ j ≤ i, look j t = x j}

def val (x : Space C) (i : I) : C.U i := x.1 i

def pt (t : Tree C) : Space C := ⟨fun i => look i t,fun _ => ⟨t,fun _ _ => rfl⟩⟩

def rep (x : Space C) (i : I) : Tree C := (x.2 i).choose

lemma rep_val (x : Space C) {i j : I} (h : j ≤ i) : look j (rep x i) = val x j :=
  (x.2 i).choose_spec j h

lemma down {x y : Space C} {i j : I} (h : j ≤ i) (he : val x i = val y i) :
    val x j = val y j := by
  rw [← rep_val x h,← rep_val y h]
  exact lower h (by rw [rep_val x le_rfl,rep_val y le_rfl,he])

lemma separate {x y : Space C} (h : ∀ i, val x i = val y i) : x = y :=
  Subtype.ext (funext h)

def low : I := Classical.ofNonempty

def above (i : I) := (exists_gt i).choose

lemma higher (i : I) : i < above i := (exists_gt i).choose_spec

lemma limit (f : I → Space C) : ∃ x : Space C, ∀ i j, ∃ k ≥ j, val (f k) i = val x i := by
  obtain ⟨g,hg⟩ := C.cluster fun i => (f i).1
  refine ⟨⟨g,fun i => ?_⟩,fun i j => (hg i j).imp fun k h => ⟨h.1,h.2 i le_rfl⟩⟩
  obtain ⟨k,_,hk⟩ := hg i i
  exact ⟨rep (f k) i,fun j hj => (rep_val _ hj).trans (hk j hj)⟩

def leaf (D : Set A) : Tree C := ⟨D,low,∅,fun q => False.elim q.2⟩

instance : Nonempty (Space C) := ⟨pt (leaf ∅)⟩

lemma atomLimit (C : Codes A I) (f : I → A) : ∃ a : A, ∀ j, ∃ k ≥ j, f k = a := by
  obtain ⟨x,hx⟩ := limit fun k => pt (leaf (C := C) {f k})
  obtain ⟨m,_,hm⟩ := hx low low
  refine ⟨f m,fun j => ?_⟩
  obtain ⟨k,hk,he⟩ := hx low j
  exact ⟨k,hk,Set.singleton_injective ((same_iff _ _ _).1 (he.trans hm.symm)).1⟩

def atoms (x : Space C) := (rep x low).D

def part (x : Space C) (i : I) := look i '' children (rep x (above i))

lemma labels_rep (x : Space C) (i : I) : (rep x i).D = atoms x :=
  ((same_iff _ _ _).1 ((rep_val x (min_le_left i low)).trans (rep_val x (min_le_right _ _)).symm)).1

lemma part_rep (x : Space C) {j i : I} (h : j < i) : look j '' children (rep x i) = part x j :=
  ((same_iff _ _ _).1 ((rep_val x (min_le_left i (above j))).trans
    (rep_val x (min_le_right _ _)).symm)).2 j (lt_min h (higher j))

lemma val_eq (x y : Space C) (i : I) :
    val x i = val y i ↔ atoms x = atoms y ∧ ∀ j < i, part x j = part y j := by
  rw [← rep_val x le_rfl,← rep_val y le_rfl,same_iff,labels_rep,labels_rep]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [part_rep x hj,part_rep y hj]

def env (C : Codes A I) : Universe A (Space C) where
  atm a x := a ∈ atoms x
  mem y x := ∀ i, val y i ∈ part x i

lemma realize_part {x : Space C} {i : I} {a : C.U i} (ha : a ∈ part x i) :
    ∃ y, (env C).mem y x ∧ val y i = a := by
  choose t ht he using fun j => part_rep x ((le_max_left i j).trans_lt (higher _)) ▸ ha
  obtain ⟨y,hy⟩ := limit fun j => pt (t j)
  refine ⟨y,fun j => ?_,?_⟩
  · obtain ⟨k,hk,h⟩ := hy j j
    exact h ▸ part_rep x ((le_max_of_le_right hk).trans_lt (higher _)) ▸ ⟨t k,ht k,rfl⟩
  · obtain ⟨k,_,h⟩ := hy i i
    exact h.symm.trans (he k)

lemma extensional (x y : Space C) (ha : ∀ a, (env C).atm a x ↔ (env C).atm a y)
    (he : ∀ z, (env C).mem z x ↔ (env C).mem z y) : x = y :=
  separate fun i => (val_eq x y i).2 ⟨Set.ext ha,fun j _ => Set.ext fun a =>
    ⟨fun h => let ⟨z,hz,e⟩ := realize_part h; e ▸ (he z).1 hz j,
      fun h => let ⟨z,hz,e⟩ := realize_part h; e ▸ (he z).2 hz j⟩⟩

def proj (F : Set (Space C)) (i : I) := (fun x => val x i) '' F

def enc (D : Set A) (F : Set (Space C)) (i : I) := C.code i (D,fun j => proj F j)

lemma approx (D : Set A) (F : Set (Space C)) (i : I) : ∃ t, ∀ j ≤ i, look j t = enc D F j := by
  choose x hx hv using fun v : proj F i => v.2
  let f := fun v => rep (x v) i
  have ha (l : I) (hl : l ≤ i) : look l '' Set.range f = proj F l := by
    ext a
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨x v,hx v,(rep_val _ hl).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨f ⟨val y i,y,hy,rfl⟩,⟨_,rfl⟩,(rep_val _ hl).trans (down hl (hv _))⟩
  refine ⟨⟨D,i,proj F i,f⟩,fun j hj => ?_⟩
  rw [look,enc]
  exact congrArg (C.code j) (Prod.ext rfl (funext fun l => ha l (l.2.le.trans hj)))

def hull (D : Set A) (F : Set (Space C)) : Space C := ⟨enc D F,approx D F⟩

lemma pieces (D : Set A) (F : Set (Space C)) (i : I) :
    atoms (hull D F) = D ∧ ∀ j < i, part (hull D F) j = proj F j := by
  have he : look i (rep (hull D F) i) = enc D F i := rep_val _ le_rfl
  rw [look,enc,(C.code i).injective.eq_iff,Prod.mk.injEq,labels_rep] at he
  exact ⟨he.1,fun j hj => (part_rep _ hj).symm.trans (congrFun he.2 ⟨j,hj⟩)⟩

lemma in_hull (D : Set A) (F : Set (Space C)) (z : Space C) :
    (env C).mem z (hull D F) ↔ ∀ i, ∃ y ∈ F, val y i = val z i :=
  forall_congr' fun i => (pieces D F (above i)).2 i (higher i) ▸ Iff.rfl

def Agree (i : I) (x y : ℕ → Space C) := ∀ n, val (x n) i = val (y n) i

lemma weaken {i j : I} (h : i ≤ j) {x y : ℕ → Space C} (he : Agree j x y) : Agree i x y :=
  fun n => down h (he n)

lemma modify {i : I} {x y : ℕ → Space C} (he : Agree i x y) {u v : Space C}
    (hu : val u i = val v i) (k : ℕ) : Agree i (Function.update x k u) (Function.update y k v) :=
  fun l => by by_cases h : l = k <;> simp [h, hu, he l]

lemma posClosed {p : Pred A (Space C)} (hp : Positive (env C) p) {a x}
    (h : ∀ i, ∃ y, Agree i y x ∧ p a y) : p a x := by
  induction hp generalizing a x with
  | pure => exact (h low).choose_spec.2
  | eq j k => exact separate fun i => let ⟨y,hy,he⟩ := h i; (hy j).symm.trans (he ▸ hy k)
  | atom j k => exact let ⟨y,hy,he⟩ := h low; ((val_eq _ _ _).1 (hy k)).1.subset he
  | member j k =>
    intro i
    obtain ⟨y,hy,he⟩ := h (above i)
    exact ((val_eq _ _ _).1 (hy k)).2 i (higher i) ▸ down (higher i).le (hy j) ▸ he i
  | conj _ _ ih ig =>
    exact ⟨ih fun i => (h i).imp fun _ h => ⟨h.1,h.2.1⟩,ig fun i => (h i).imp fun _ h => ⟨h.1,h.2.2⟩⟩
  | disj _ _ ih ig =>
    refine (em _).imp ih fun hn => ig fun i => ?_
    obtain ⟨j,hj⟩ := not_forall.1 hn
    obtain ⟨y,hy,he⟩ := h (max i j)
    exact ⟨y,weaken (le_max_left _ _) hy,he.resolve_left fun hp => hj ⟨y,weaken (le_max_right _ _) hy,hp⟩⟩
  | allS j _ ih => exact fun z => ih fun i => let ⟨y,hy,he⟩ := h i; ⟨_,modify hy (u := z) rfl j,he z⟩
  | allA j _ ih => exact fun b => ih fun i => (h i).imp fun _ h => ⟨h.1,h.2 b⟩
  | exS j _ ih =>
    choose y hy z hz using h
    obtain ⟨w,hw⟩ := limit z
    exact ⟨w,ih fun i => let ⟨k,hk,he⟩ := hw i i; ⟨_,modify (weaken hk (hy k)) he j,hz k⟩⟩
  | exA j _ ih =>
    choose y hy b hb using h
    obtain ⟨u,hu⟩ := atomLimit C b
    exact ⟨u,ih fun i => let ⟨k,hk,he⟩ := hu i; ⟨_,weaken hk (hy k),he ▸ hb k⟩⟩
  | boundedS j k _ ih =>
    refine fun z hz => ih fun i => ?_
    obtain ⟨y,hy,he⟩ := h (above i)
    obtain ⟨w,hw,hv⟩ := realize_part (((val_eq _ _ _).1 (hy k)).2 i (higher i) ▸ hz i)
    exact ⟨_,modify (weaken (higher i).le hy) hv j,he w hw⟩
  | boundedA j k _ ih =>
    refine fun b hb => ih fun i => ?_
    obtain ⟨y,hy,he⟩ := h i
    exact ⟨_,hy,he b (((val_eq _ _ _).1 (hy k)).1.symm.subset hb)⟩

lemma full : Superstructure (env C) := by
  refine ⟨extensional,fun D p hp a x j => ⟨hull D {y | p a (Function.update x j y)},
    Set.ext_iff.1 (pieces _ _ low).1,fun z => ?_⟩,fun D F => ⟨hull D F,Set.ext_iff.1 (pieces _ _ low).1,
    fun z hz => (in_hull D F z).2 fun _ => ⟨z,hz,rfl⟩,
    fun u hu z hz i => let ⟨y,hy,he⟩ := (in_hull D F z).1 hz i; he ▸ hu y hy i⟩⟩
  rw [in_hull]
  refine ⟨fun hz => posClosed hp fun i => ?_,fun hz i => ⟨z,hz,rfl⟩⟩
  obtain ⟨y,hy,he⟩ := hz i
  exact ⟨_,modify (x := x) (y := x) (fun _ => rfl) he j,hy⟩

end AtomSpace

theorem OMA.solution : type_of% @OMA.S_mo_386669.main := by
  intro I _ _ _ _ h A ha
  obtain ⟨C⟩ := AtomSpace.codesExist h ha
  exact ⟨AtomSpace.Space C,inferInstance,AtomSpace.env C,AtomSpace.full⟩
