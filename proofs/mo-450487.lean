import OMAStatements.S_mo_450487

namespace OMA.P_mo_450487

open OMA.S_mo_450487 Cardinal Set

abbrev Or : Type 1 := Ordinal.{0}

lemma club_points (l : Or) : ∃ (I : Type) (c : I → Or), #I = l.cof ∧ (∀ i, c i < l) ∧
    ∀ x < l, ∃ i, x ≤ c i := by
  obtain ⟨s, hs, hs'⟩ := Order.exists_cof_eq l.ToType
  rw [Ordinal.cof_toType] at hs'
  refine ⟨s, fun i => (Ordinal.ToType.mk.symm i.1).1, hs', fun i => (Ordinal.ToType.mk.symm i.1).2, ?_⟩
  intro x hx
  obtain ⟨d, hd, had⟩ := hs (Ordinal.ToType.mk ⟨x, hx⟩)
  refine ⟨⟨d, hd⟩, ?_⟩
  have := (Ordinal.ToType.mk.symm.monotone had)
  rw [OrderIso.symm_apply_apply] at this
  exact this

/-! ### Order types -/

open Classical in
/-- The order type of the members of A below x. -/
noncomputable def col (A : Set Or) (x : Or) : Or :=
  ⨆ u : Iio x, if u.1 ∈ A then col A u.1 + 1 else 0
termination_by x
decreasing_by exact u.2

lemma lt_col {A : Set Or} {x b : Or} : b < col A x ↔ ∃ u < x, u ∈ A ∧ b ≤ col A u := by
  rw [col, Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with h
    · exact ⟨u.1, u.2, h, Order.lt_add_one_iff.1 hu⟩
    · exact absurd hu (not_lt.2 zero_le)
  · rintro ⟨u, hu, h, h'⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [if_pos h]; exact Order.lt_add_one_iff.2 h'

lemma col_lt {A : Set Or} {u x : Or} (h : u < x) (hu : u ∈ A) : col A u < col A x :=
  lt_col.2 ⟨u, h, hu, le_rfl⟩

lemma col_surj {A : Set Or} (x : Or) : ∀ b < col A x, ∃ u < x, u ∈ A ∧ col A u = b := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro b hb
    obtain ⟨u, hu, hA, h⟩ := lt_col.1 hb
    rcases h.eq_or_lt with h | h
    · exact ⟨u, hu, hA, h.symm⟩
    · obtain ⟨w, hw, hA', h'⟩ := ih u hu b h
      exact ⟨w, hw.trans hu, hA', h'⟩

lemma col_congr {A B : Set Or} (x : Or) (h : ∀ u < x, (u ∈ A ↔ u ∈ B)) : col A x = col B x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_lt_iff fun b => ?_
    rw [lt_col, lt_col]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [h u hu, ih u hu fun w hw => h w (hw.trans hu)]

lemma col_le (A : Set Or) (x : Or) : col A x ≤ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨u, hu, -, h⟩ := lt_col.1 hb
    exact (h.trans (ih u hu)).trans_lt hu

/-! ### Saturated ideals are precipitous -/

section Prec
variable {lam : Cardinal.{0}} {J : Set (Set Or)} (hl : ℵ₀ < lam) (hJ : CompleteIdeal lam J)
include hl hJ

lemma union2 {X Y : Set Or} (hX : X ∈ J) (hY : Y ∈ J) : X ∪ Y ∈ J := by
  have := hJ.union {X, Y} (by rintro Z (rfl | rfl) <;> assumption) (by
    refine lt_of_lt_of_le (Cardinal.lt_aleph0_iff_finite.2 (Set.toFinite _)) ?_
    rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]; exact hl.le)
  rwa [sUnion_pair] at this

omit hl in
/-- The members of an antichain can be made disjoint by removing null sets. -/
lemma disjointify (hs : Saturated lam J) {S : Set Or} {W : Set (Set Or)} (hW : MaxAntichain J S W) :
    ∃ N : Set Or → Set Or, (∀ X ∈ W, N X ∈ J) ∧ ∀ X ∈ W, ∀ Y ∈ W, ∀ a, a ∈ X \ N X → a ∈ Y \ N Y → X = Y := by
  classical
  have h1 : #W ≤ #(Iio lam.ord) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    exact hs W (fun X hX => (hW.sub X hX).2) hW.anti
  obtain ⟨g⟩ := Cardinal.le_def _ _ |>.1 h1
  refine ⟨fun X => ⋃₀ {Z | ∃ Y : W, ∃ h : X ∈ W, g Y < g ⟨X, h⟩ ∧ Z = X ∩ Y.1}, ?_, ?_⟩
  · intro X hX
    refine hJ.union _ ?_ ?_
    · rintro Z ⟨Y, _, h2, rfl⟩
      refine hW.anti X hX Y.1 Y.2 ?_
      rintro rfl
      exact lt_irrefl _ h2
    · have h2 : #{Z | ∃ Y : W, ∃ h : X ∈ W, g Y < g ⟨X, h⟩ ∧ Z = X ∩ Y.1} ≤ #(Iio (g ⟨X, hX⟩).1) := by
        have h3 : ∀ Z : {Z | ∃ Y : W, ∃ h : X ∈ W, g Y < g ⟨X, h⟩ ∧ Z = X ∩ Y.1}, ∃ Y : W,
            g Y < g ⟨X, hX⟩ ∧ Z.1 = X ∩ Y.1 := by
          rintro ⟨Z, Y, _, h2, h3⟩; exact ⟨Y, h2, h3⟩
        choose Y hY1 hY2 using h3
        refine mk_le_of_injective (f := fun Z => (⟨(g (Y Z)).1, hY1 Z⟩ : Iio (g ⟨X, hX⟩).1)) ?_
        intro Z Z' hZ
        have h4 : g (Y Z) = g (Y Z') := Subtype.ext (congrArg (fun z : Iio (g ⟨X, hX⟩).1 => z.1) hZ)
        exact Subtype.ext (by rw [hY2, hY2, g.injective h4])
      refine h2.trans_lt ?_
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
      exact Cardinal.lt_ord.1 (g ⟨X, hX⟩).2
  · have key : ∀ X (hX : X ∈ W) Y (hY : Y ∈ W) a, a ∈ X → a ∈ Y →
        a ∉ ⋃₀ {Z | ∃ Y : W, ∃ h : X ∈ W, g Y < g ⟨X, h⟩ ∧ Z = X ∩ Y.1} → ¬ g ⟨Y, hY⟩ < g ⟨X, hX⟩ := by
      intro X hX Y hY a h2 h3 h4 h5
      exact h4 ⟨X ∩ Y, ⟨⟨Y, hY⟩, hX, h5, rfl⟩, h2, h3⟩
    rintro X hX Y hY a ⟨h2, h3⟩ ⟨h4, h5⟩
    have h6 := le_antisymm (not_lt.1 (key X hX Y hY a h2 h4 h3)) (not_lt.1 (key Y hY X hX a h4 h2 h5))
    exact congrArg Subtype.val (g.injective h6)

theorem saturated_precipitous (hs : Saturated lam J) : Precipitous J := by
  classical
  intro S hS W hW href
  choose N hN1 hN2 using fun n => disjointify hJ hs (hW n)
  have hpar : ∀ n X, ∃ Y, X ∈ W (n + 1) → Y ∈ W n ∧ X ⊆ Y := by
    intro n X
    by_cases h : X ∈ W (n + 1)
    · obtain ⟨Y, h1, h2⟩ := href n X h; exact ⟨Y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose par hpar using hpar
  -- points lying in a good member of the partition n + 1
  set U : ℕ → Set Or := fun n => {a | ∃ X ∈ W (n + 1), a ∈ X \ N (n + 1) X ∧ a ∉ N n (par n X)} with hU
  have hU1 : ∀ n, S \ U n ∈ J := by
    intro n
    by_contra hcon
    obtain ⟨X, hX, h1⟩ := (hW (n + 1)).max _ sdiff_subset hcon
    refine h1 (hJ.subset _ (union2 hl hJ (hN1 (n + 1) X hX) (hN1 n (par n X) (hpar n X hX).1)) _ ?_)
    rintro a ⟨⟨_, h2⟩, h3⟩
    by_contra h4
    exact h2 ⟨X, hX, ⟨h3, fun h => h4 (Or.inl h)⟩, fun h => h4 (Or.inr h)⟩
  obtain ⟨a, haS, haU⟩ : ∃ a ∈ S, ∀ n, a ∈ U n := by
    by_contra hcon
    push Not at hcon
    refine hS (hJ.subset _ (hJ.union (range fun n => S \ U n) ?_ ?_) _ ?_)
    · rintro _ ⟨n, rfl⟩; exact hU1 n
    · refine lt_of_le_of_lt (Cardinal.le_aleph0_iff_set_countable.2 (countable_range _)) ?_
      rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt]; exact hl
    · intro a ha
      obtain ⟨n, hn⟩ := hcon a ha
      exact ⟨S \ U n, ⟨n, rfl⟩, ha, hn⟩
  choose X hX1 hX2 hX3 using haU
  -- the member of W n containing a
  have hstep : ∀ n, par (n + 1) (X (n + 1)) = X n := by
    intro n
    obtain ⟨h1, h2⟩ := hpar (n + 1) _ (hX1 (n + 1))
    exact hN2 (n + 1) _ h1 _ (hX1 n) a ⟨h2 (hX2 (n + 1)).1, hX3 (n + 1)⟩ (hX2 n)
  refine ⟨fun n => par n (X n), fun n => (hpar n _ (hX1 n)).1, fun n => ?_, a, ?_⟩
  · change par (n + 1) (X (n + 1)) ⊆ par n (X n)
    rw [hstep]; exact (hpar n _ (hX1 n)).2
  · exact mem_iInter.2 fun n => (hpar n _ (hX1 n)).2 (hX2 n).1

end Prec

/-! ### Closed unbounded sets -/

/-- Fewer than cof d ordinals below d are bounded. -/
lemma bdd {d : Or} (Y : Set Or) (h : #Y < Cardinal.lift.{1} d.cof) (hY : ∀ y ∈ Y, y < d) :
    ∃ b < d, ∀ y ∈ Y, y < b := by
  by_contra hcon
  push Not at hcon
  refine absurd h (not_lt.2 ?_)
  rw [Ordinal.lift_cof, ← Ordinal.cof_Iio]
  refine (Order.cof_le (s := {x : Iio d | x.1 ∈ Y}) ?_).trans ?_
  · intro x
    obtain ⟨y, hy, h1⟩ := hcon x.1 x.2
    exact ⟨⟨y, hY y hy⟩, hy, h1⟩
  · refine mk_le_of_injective (f := fun x => (⟨x.1.1, x.2⟩ : Y)) ?_
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Y => z.1) hxy))

lemma lim_of {d : Or} (h : ℵ₀ < d.cof) : Order.IsSuccLimit d := Ordinal.one_lt_cof_iff.1 (one_lt_aleph0.trans h)

/-- Iterating a step function countably many times below d. -/
lemma iterate {d : Or} (h : ℵ₀ < d.cof) (Q : Or → Or → Prop) (hQ : ∀ x < d, ∃ y < d, x < y ∧ Q x y) {x : Or}
    (hx : x < d) : ∃ m < d, x < m ∧ ∀ a < m, ∃ b c, a ≤ b ∧ b < c ∧ c < m ∧ Q b c := by
  have hstep : ∀ a : Iio d, ∃ b : Iio d, a.1 < b.1 ∧ Q a.1 b.1 := by
    intro a
    obtain ⟨y, hy, h1⟩ := hQ a.1 a.2
    exact ⟨⟨y, hy⟩, h1⟩
  choose nx hnx1 hnx2 using hstep
  let u : ℕ → Iio d := fun k => Nat.rec ⟨x, hx⟩ (fun _ a => nx a) k
  have hu : ∀ k, u (k + 1) = nx (u k) := fun k => rfl
  have hum : ∀ k, (u k).1 < ⨆ k, (u k).1 := fun k =>
    lt_of_lt_of_le (by rw [hu]; exact hnx1 (u k)) (Ordinal.le_iSup (fun k => (u k).1) (k + 1))
  refine ⟨⨆ k, (u k).1, Ordinal.iSup_lt_of_lt_cof (lt_of_le_of_lt mk_le_aleph0 h) fun k => (u k).2, hum 0, ?_⟩
  intro a ha
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 ha
  exact ⟨(u k).1, (u (k + 1)).1, hk.le, by rw [hu]; exact hnx1 _, hum (k + 1), by rw [hu]; exact hnx2 _⟩

/-- Closure points of a monotone relation. -/
def Cl (d : Or) (K : Or → Or → Prop) : Set Or := {m | m < d ∧ ∀ x < m, ∃ y < m, K x y}

lemma cl_club {d : Or} (h : ℵ₀ < d.cof) (K : Or → Or → Prop) (hK1 : ∀ x < d, ∃ y < d, K x y)
    (hK2 : ∀ x x' y y', x' ≤ x → y ≤ y' → K x y → K x' y') : ClubIn d (Cl d K) := by
  refine ⟨fun m hm => hm.1, fun x hx => ?_, fun x hx _ hlim => ⟨hx, fun y hy => ?_⟩⟩
  · obtain ⟨m, hm, hxm, h1⟩ := iterate h K (fun x hx => by
      obtain ⟨y, hy, h1⟩ := hK1 x hx
      exact ⟨max y (x + 1), max_lt hy ((lim_of h).add_one_lt hx), lt_of_lt_of_le (lt_add_one x) (le_max_right _ _),
        hK2 _ _ _ _ le_rfl (le_max_left _ _) h1⟩) hx
    refine ⟨m, ⟨hm, fun a ha => ?_⟩, hxm⟩
    obtain ⟨b, c, h2, _, h3, h4⟩ := h1 a ha
    exact ⟨c, h3, hK2 _ _ _ _ h2 le_rfl h4⟩
  · obtain ⟨z, hz, h1, h2⟩ := hlim y hy
    obtain ⟨w, hw, h3⟩ := hz.2 y h1
    exact ⟨w, hw.trans h2, h3⟩

/-- The intersection of fewer than cof d closed unbounded sets. -/
lemma inter_club {d : Or} (h : ℵ₀ < d.cof) {I : Type 1} [Nonempty I] (hI : #I < Cardinal.lift.{1} d.cof) (C : I → Set Or)
    (hC : ∀ i, ClubIn d (C i)) : ClubIn d (⋂ i, C i) := by
  refine ⟨fun x hx => (hC (Classical.arbitrary I)).1 (mem_iInter.1 hx _), fun x hx => ?_, fun x hx h0 hlim => ?_⟩
  · obtain ⟨m, hm, hxm, h1⟩ := iterate h (fun x y => ∀ i, ∃ z ∈ C i, x < z ∧ z < y) (fun x hx => by
      choose z hz1 hz2 using fun i => (hC i).2.1 x hx
      obtain ⟨b, hb, h1⟩ := bdd (range z) (mk_range_le.trans_lt hI) (by
        rintro _ ⟨i, rfl⟩; exact (hC i).1 (hz1 i))
      exact ⟨b, hb, (hz2 (Classical.arbitrary I)).trans (h1 _ ⟨_, rfl⟩), fun i => ⟨z i, hz1 i, hz2 i, h1 _ ⟨i, rfl⟩⟩⟩) hx
    refine ⟨m, mem_iInter.2 fun i => (hC i).2.2 m hm ((zero_le.trans_lt hxm).ne') fun a ha => ?_, hxm⟩
    obtain ⟨b, c, h2, _, h3, h4⟩ := h1 a ha
    obtain ⟨z, hz, h5, h6⟩ := h4 i
    exact ⟨z, hz, h2.trans_lt h5, h6.trans h3⟩
  · refine mem_iInter.2 fun i => (hC i).2.2 x hx h0 fun y hy => ?_
    obtain ⟨z, hz, h1⟩ := hlim y hy
    exact ⟨z, mem_iInter.1 hz i, h1⟩

lemma tail_club {d : Or} (h : ℵ₀ < d.cof) {b : Or} (hb : b < d) : ClubIn d {x | b < x ∧ x < d} := by
  refine ⟨fun x hx => hx.2, fun x hx => ?_, fun x hx h0 hlim => ?_⟩
  · refine ⟨max b x + 1, ⟨?_, (lim_of h).add_one_lt (max_lt hb hx)⟩, ?_⟩
    · exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  · obtain ⟨z, hz, _, h2⟩ := hlim 0 (pos_iff_ne_zero.2 h0)
    exact ⟨hz.1.trans h2, hx⟩

lemma inter2 {d : Or} (h : ℵ₀ < d.cof) {C C' : Set Or} (hC : ClubIn d C) (hC' : ClubIn d C') : ClubIn d (C ∩ C') := by
  have h1 := inter_club h (I := ULift.{1} Bool) (lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) (by
    rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]; exact h.le))
    (fun i => if i.down then C else C') (by rintro ⟨_ | _⟩ <;> simpa)
  have h2 : (⋂ i : ULift.{1} Bool, if i.down then C else C') = C ∩ C' := by
    ext x
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro h; exact ⟨by simpa using h ⟨true⟩, by simpa using h ⟨false⟩⟩
    · rintro ⟨h, h'⟩ ⟨_ | _⟩ <;> simpa
  rwa [h2] at h1

/-! ### Transfinite iteration and cardinalities -/

/-- Iteration of nx along the ordinals. -/
noncomputable def sq (nx : Or → Or) (v : Or) : Or := ⨆ u : Iio v, (nx (sq nx u.1) + 1)
termination_by v
decreasing_by exact u.2

lemma lt_sq {nx : Or → Or} {v x : Or} : x < sq nx v ↔ ∃ u < v, x ≤ nx (sq nx u) := by
  rw [sq, Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u.1, u.2, Order.lt_add_one_iff.1 hu⟩
  · rintro ⟨u, hu, h⟩; exact ⟨⟨u, hu⟩, Order.lt_add_one_iff.2 h⟩

lemma sq_gt {nx : Or → Or} {u v : Or} (h : u < v) : nx (sq nx u) < sq nx v := lt_sq.2 ⟨u, h, le_rfl⟩

lemma sq_lt {nx : Or → Or} {d : Or} (hd : Order.IsSuccLimit d) (h : ∀ x < d, nx x < d) (v : Or) :
    v.card < d.cof → sq nx v < d := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro hv
    obtain ⟨b, hb, h1⟩ := bdd (d := d) ((fun u => nx (sq nx u)) '' Iio v) (by
        refine mk_image_le.trans_lt ?_
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]; exact hv) (by
        rintro _ ⟨u, hu, rfl⟩
        exact h _ (ih u hu ((Ordinal.card_le_card (le_of_lt hu)).trans_lt hv)))
    refine lt_of_le_of_lt (le_of_forall_lt fun x hx => ?_) hb
    obtain ⟨u, hu, h2⟩ := lt_sq.1 hx
    exact h2.trans_lt (h1 _ ⟨u, hu, rfl⟩)

lemma emb {a b : Or} (h : a.card ≤ b.card) : ∃ e : Or → Or, InjOn e (Iio a) ∧ ∀ z < a, e z < b := by
  classical
  have h1 : #(Iio a) ≤ #(Iio b) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le]; exact h
  obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h1
  refine ⟨fun x => if h : x < a then (g ⟨x, h⟩).1 else 0, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_Iio] at hx hy
    simp only [hx, hy, dif_pos] at hxy
    exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
  · intro x hx
    simp only [hx, dif_pos]
    exact (g ⟨x, hx⟩).2

lemma card_Iic {x : Or} {q : Cardinal.{0}} (hq : ℵ₀ ≤ q) (h : x.card ≤ q) : #(Iic x) ≤ Cardinal.lift.{1} q := by
  have h1 : (Iic x : Set Or) = insert x (Iio x) := by ext z; simp [le_iff_eq_or_lt]
  rw [h1]
  refine (Cardinal.mk_insert_le).trans ?_
  rw [Cardinal.mk_Iio_ordinal]
  have hq' : ℵ₀ ≤ Cardinal.lift.{1} q := by
    rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]; exact hq
  exact Cardinal.add_le_of_le hq' (Cardinal.lift_le.2 h) (one_le_aleph0.trans hq')

lemma card_sq {W V : Set Or} {q : Cardinal.{0}} (hq : ℵ₀ ≤ q) (h : #W ≤ Cardinal.lift.{1} q)
    (h' : #V ≤ Cardinal.lift.{1} q) : #(W × V) ≤ Cardinal.lift.{1} q := by
  have hq' : ℵ₀ ≤ Cardinal.lift.{1} q := by
    rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]; exact hq
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' h h').trans (Cardinal.mul_eq_self hq').le

/-! ### The functions f_n -/

/-- y bounds the transfer below a between e n and the earlier injections. -/
def K (e : Or → Or → Or) (n a y : Or) : Prop :=
  ∀ x < n, e n x ≤ a → ∀ z < x, (e n z ≤ a → e x z < y) ∧ (e x z ≤ a → e n z < y)

noncomputable def F (e : Or → Or → Or) (x v : Or) : Or := col {z | z < x ∧ e x z < v} x

lemma K_mono (e : Or → Or → Or) (n : Or) : ∀ x x' y y', x' ≤ x → y ≤ y' → K e n x y → K e n x' y' := by
  intro a a' y y' ha hy h x hx hle z hz
  have := h x hx (hle.trans ha) z hz
  exact ⟨fun h' => (this.1 (h'.trans ha)).trans_le hy, fun h' => (this.2 (h'.trans ha)).trans_le hy⟩

lemma F_ne {e : Or → Or → Or} {n d m x x' : Or} (hm : m ∈ Cl d (K e n)) (hx' : x' < n) (hx : x < x')
    (h3 : e n x < m) (h4 : e n x' < m) : F e x m ≠ F e x' m := by
  intro heq
  have key : ∀ y < n, e n y < m → col {z | z < y ∧ e y z < m} y = col {z | e n z < m} y := by
    intro y hy hym
    refine col_congr _ fun u hu => ?_
    constructor
    · rintro ⟨_, h5⟩
      obtain ⟨b, hb, h6⟩ := hm.2 (max (e n y) (e y u)) (max_lt hym h5)
      exact ((h6 y hy (le_max_left _ _) u hu).2 (le_max_right _ _)).trans hb
    · intro h5
      obtain ⟨b, hb, h6⟩ := hm.2 (max (e n y) (e n u)) (max_lt hym h5)
      exact ⟨hu, ((h6 y hy (le_max_left _ _) u hu).1 (le_max_right _ _)).trans hb⟩
  rw [F, F, key x (hx.trans hx') h3, key x' hx' h4] at heq
  exact absurd heq (col_lt hx h3).ne

section Main
variable {k : Cardinal.{0}} (hk : ℵ₀ ≤ k)
include hk

lemma cofL : (Order.succ k).ord.cof = Order.succ k := (Cardinal.isRegular_succ hk).cof_ord

lemma uncL : ℵ₀ < (Order.succ k).ord.cof := by rw [cofL hk]; exact Order.lt_succ_of_le hk

omit hk in
lemma cardL {x : Or} (hx : x < (Order.succ k).ord) : x.card ≤ k := Order.lt_succ_iff.1 (Cardinal.lt_ord.1 hx)

lemma small_bdd (Y : Set Or) (h : #Y ≤ Cardinal.lift.{1} k) (hY : ∀ y ∈ Y, y < (Order.succ k).ord) :
    ∃ b < (Order.succ k).ord, ∀ y ∈ Y, y < b :=
  bdd Y (h.trans_lt (by rw [cofL hk, Cardinal.lift_lt]; exact Order.lt_succ k)) hY

lemma K_ex {e : Or → Or → Or} {t : Or} (he : ∀ n < t, InjOn (e n) (Iio n) ∧ ∀ z < n, e n z < (Order.succ k).ord)
    {n : Or} (hn : n < t) : ∀ a < (Order.succ k).ord, ∃ y < (Order.succ k).ord, K e n a y := by
  intro a ha
  have hs := card_sq hk (card_Iic hk (cardL ha)) (card_Iic hk (cardL ha))
  obtain ⟨b1, hb1, h1⟩ := small_bdd hk {w | ∃ x z, x < n ∧ z < x ∧ e n x ≤ a ∧ e n z ≤ a ∧ w = e x z} (by
    refine le_trans ?_ hs
    have h1 : ∀ w : {w | ∃ x z, x < n ∧ z < x ∧ e n x ≤ a ∧ e n z ≤ a ∧ w = e x z}, ∃ x z, x < n ∧ z < x ∧
      e n x ≤ a ∧ e n z ≤ a ∧ w.1 = e x z := fun w => w.2
    choose x z h2 h3 h4 h5 h6 using h1
    refine mk_le_of_injective (f := fun w => (⟨e n (x w), h4 w⟩, ⟨e n (z w), h5 w⟩)) fun w w' hw => ?_
    have a1 : e n (x w) = e n (x w') := congrArg (fun p : Iic a × Iic a => p.1.1) hw
    have a2 : e n (z w) = e n (z w') := congrArg (fun p : Iic a × Iic a => p.2.1) hw
    have a3 := (he n hn).1 (h2 w) (h2 w') a1
    have a4 := (he n hn).1 ((h3 w).trans (h2 w)) ((h3 w').trans (h2 w')) a2
    exact Subtype.ext (by rw [h6, h6, a3, a4])) (by
    rintro w ⟨x, z, h2, h3, _, _, rfl⟩
    exact (he x (h2.trans hn)).2 z h3)
  obtain ⟨b2, hb2, h2⟩ := small_bdd hk {w | ∃ x z, x < n ∧ z < x ∧ e n x ≤ a ∧ e x z ≤ a ∧ w = e n z} (by
    refine le_trans ?_ hs
    have h1 : ∀ w : {w | ∃ x z, x < n ∧ z < x ∧ e n x ≤ a ∧ e x z ≤ a ∧ w = e n z}, ∃ x z, x < n ∧ z < x ∧
      e n x ≤ a ∧ e x z ≤ a ∧ w.1 = e n z := fun w => w.2
    choose x z h2 h3 h4 h5 h6 using h1
    refine mk_le_of_injective (f := fun w => (⟨e n (x w), h4 w⟩, ⟨e (x w) (z w), h5 w⟩)) fun w w' hw => ?_
    have a1 : e n (x w) = e n (x w') := congrArg (fun p : Iic a × Iic a => p.1.1) hw
    have a2 : e (x w) (z w) = e (x w') (z w') := congrArg (fun p : Iic a × Iic a => p.2.1) hw
    have a3 := (he n hn).1 (h2 w) (h2 w') a1
    have h3w := h3 w
    rw [a3] at a2 h3w
    have a4 := (he _ ((h2 w').trans hn)).1 h3w (h3 w') a2
    exact Subtype.ext (by rw [h6, h6, a4])) (by
    rintro w ⟨x, z, h2, h3, _, _, rfl⟩
    exact (he n hn).2 z (h3.trans h2))
  refine ⟨max b1 b2, max_lt hb1 hb2, fun x hx hle z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (h1 _ ⟨x, z, hx, hz, hle, h, rfl⟩).trans_le (le_max_left _ _)
  · exact (h2 _ ⟨x, z, hx, hz, hle, h, rfl⟩).trans_le (le_max_right _ _)

omit hk in
lemma F_lt {e : Or → Or → Or} {t : Or} (he : ∀ n < t, InjOn (e n) (Iio n) ∧ ∀ z < n, e n z < (Order.succ k).ord)
    {x v : Or} (hx : x < t) (hv : v < (Order.succ k).ord) : F e x v < (Order.succ k).ord := by
  have h1 : #(Iio (F e x v)) ≤ #(Iio v) := by
    choose u hu1 hu2 hu3 using fun b : Iio (F e x v) => col_surj x b.1 b.2
    refine mk_le_of_injective (f := fun b => ⟨e x (u b), (hu2 b).2⟩) fun b b' hb => ?_
    have h2 := (he x hx).1 (hu1 b) (hu1 b') (congrArg (fun z : Iio v => z.1) hb)
    exact Subtype.ext (by rw [← hu3 b, ← hu3 b', h2])
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at h1
  exact Cardinal.lt_ord.2 (h1.trans_lt (Cardinal.lt_ord.1 hv))

/-- Points of large cofinality in closed unbounded sets. -/
lemma cof_point (hs : k.ord.cof < k) {C : Set Or} (hC : ClubIn (Order.succ k).ord C) :
    ∃ a ∈ C, k.ord.cof < a.cof := by
  classical
  have h0 : ℵ₀ ≤ k.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (Cardinal.isSuccLimit_ord hk))
  set q := Order.succ k.ord.cof with hq
  have hqk : q ≤ k := Order.succ_le_of_lt hs
  have hqr : q.IsRegular := Cardinal.isRegular_succ h0
  have hql : Order.IsSuccLimit q.ord := Cardinal.isSuccLimit_ord hqr.aleph0_le
  have h1 : ∀ x, ∃ y, x < (Order.succ k).ord → y ∈ C ∧ x < y := by
    intro x
    by_cases hx : x < (Order.succ k).ord
    · obtain ⟨y, hy, h⟩ := hC.2.1 x hx; exact ⟨y, fun _ => ⟨hy, h⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose nx hnx using h1
  have hsl : ∀ v ≤ q.ord, sq nx v < (Order.succ k).ord := fun v hv =>
    sq_lt (lim_of (uncL hk)) (fun x hx => hC.1 (hnx x hx).1) v (by
      rw [cofL hk]
      refine lt_of_le_of_lt (Ordinal.card_le_card hv) ?_
      rw [Cardinal.card_ord]; exact Order.lt_succ_of_le hqk)
  have hstep : ∀ u < q.ord, sq nx u < nx (sq nx u) := fun u hu => (hnx _ (hsl u hu.le)).2
  refine ⟨sq nx q.ord, hC.2.2 _ (hsl _ le_rfl) ?_ ?_, ?_⟩
  · exact (zero_le.trans_lt (sq_gt (nx := nx) hql.bot_lt)).ne'
  · intro x hx
    obtain ⟨u, hu, h2⟩ := lt_sq.1 hx
    have hu1 := hql.add_one_lt hu
    exact ⟨nx (sq nx (u + 1)), (hnx _ (hsl _ hu1.le)).1,
      h2.trans_lt ((sq_gt (lt_add_one u)).trans (hstep _ hu1)), sq_gt hu1⟩
  · by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨I, c, hI, hc1, hc2⟩ := club_points (sq nx q.ord)
    choose u hu1 hu2 using fun i => lt_sq.1 (hc1 i)
    have h2 : (⨆ i, u i) < q.ord := Ordinal.iSup_lt_of_lt_cof (by
      rw [hI, hqr.cof_ord]; exact Order.lt_succ_of_le hcon) hu1
    have h3 := hql.add_one_lt h2
    obtain ⟨i, hi⟩ := hc2 (sq nx ((⨆ i, u i) + 1)) ((hstep _ h3).trans (sq_gt h3))
    exact absurd (hi.trans (hu2 i)) (not_le.2 (sq_gt (Order.lt_add_one_iff.2 (Ordinal.le_iSup u i))))

theorem part2 (hs : k.ord.cof < k) :
    ∃ A : Ordinal.{0} → Set Ordinal.{0},
        (∀ x < (Order.succ (Order.succ k)).ord, A x ⊆ Set.Iio (Order.succ k).ord ∧ StatIn (Order.succ k).ord (A x)) ∧
        ∀ x < (Order.succ (Order.succ k)).ord, ∀ y < (Order.succ (Order.succ k)).ord, x ≠ y →
          ¬ StatIn (Order.succ k).ord (A x ∩ A y) := by
  classical
  by_contra hsat
  have hk1 : ℵ₀ ≤ Order.succ k := hk.trans (Order.le_succ k)
  have hcL := cofL hk
  have hcT := cofL hk1
  have huL := uncL hk
  have huT := uncL hk1
  have h0 : ℵ₀ ≤ k.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (Cardinal.isSuccLimit_ord hk))
  set L : Or := (Order.succ k).ord with hL
  set T : Or := (Order.succ (Order.succ k)).ord with hT
  have hLlim := lim_of huL
  have hTlim := lim_of huT
  -- injections
  have hemb : ∀ n : Or, ∃ e : Or → Or, n < T → InjOn e (Iio n) ∧ ∀ z < n, e z < L := by
    intro n
    by_cases hn : n < T
    · obtain ⟨e, he⟩ := emb (a := n) (b := L) (by rw [hL, Cardinal.card_ord]; exact cardL hn)
      exact ⟨e, fun _ => he⟩
    · exact ⟨id, fun h => (hn h).elim⟩
  choose e he using hemb
  have hemb' : ∀ a : Or, ∃ r : Or → Or, a < L → InjOn r (Iio a) ∧ ∀ z < a, r z < k.ord := by
    intro n
    by_cases hn : n < L
    · obtain ⟨e, he⟩ := emb (a := n) (b := k.ord) (by rw [Cardinal.card_ord]; exact cardL hn)
      exact ⟨e, fun _ => he⟩
    · exact ⟨id, fun h => (hn h).elim⟩
  choose r hr using hemb'
  obtain ⟨I, c, hI, hc1, hc2⟩ := club_points k.ord
  have : Nonempty I := by
    obtain ⟨i, _⟩ := hc2 0 (Cardinal.isSuccLimit_ord hk).bot_lt
    exact ⟨i⟩
  -- the pieces
  set E : Or → I → Or → Set Or := fun x i a => {v | v < a ∧ F e x v < a ∧ r a v ≤ c i ∧ r a (F e x v) ≤ c i} with hE
  set S : Or → I → Set Or := fun x i => {a | a < L ∧ k.ord.cof < a.cof ∧ StatIn a (E x i a)} with hS
  have hIL : #(ULift.{1} I) < Cardinal.lift.{1} L.cof := by
    rw [Cardinal.mk_uLift, Cardinal.lift_lt, hI, hcL]; exact Order.lt_succ_of_le hs.le
  have hpick : ∀ x, ∃ i, x < T → StatIn L (S x i) := by
    intro x
    by_cases hx : x < T
    swap
    · exact ⟨Classical.arbitrary I, fun h => (hx h).elim⟩
    by_contra hcon
    have hcon' : ∀ i, ∃ C, ClubIn L C ∧ ∀ a ∈ C, a ∉ S x i := by
      intro i
      by_contra h1
      refine hcon ⟨i, fun _ C hC => ?_⟩
      by_contra h2
      exact h1 ⟨C, hC, fun a ha h3 => h2 ⟨a, ha, h3⟩⟩
    choose C hC1 hC2 using hcon'
    have h1 := inter_club huL hIL (fun i => C i.down) fun i => hC1 i.down
    have h2 : ClubIn L (Cl L fun v y => ∀ v' ≤ v, F e x v' < y) := by
      refine cl_club huL _ (fun v hv => ?_) fun v v' y y' hv hy h w hw => (h w (hw.trans hv)).trans_le hy
      obtain ⟨b, hb, h3⟩ := small_bdd hk (F e x '' Iic v) (mk_image_le.trans (card_Iic hk (cardL hv))) (by
        rintro _ ⟨w, hw, rfl⟩
        exact F_lt he hx (lt_of_le_of_lt hw hv))
      exact ⟨b, hb, fun w hw => h3 _ ⟨w, hw, rfl⟩⟩
    obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ := cof_point hk hs (inter2 huL h1 h2)
    have haL : a < L := ha2.1
    have hac : ℵ₀ < a.cof := h0.trans_lt ha3
    have h3 : ∀ i, ∃ D, ClubIn a D ∧ ∀ v ∈ D, v ∉ E x i a := by
      intro i
      by_contra h4
      refine hC2 i a (mem_iInter.1 ha1 ⟨i⟩) ⟨haL, ha3, fun D hD => ?_⟩
      by_contra h5
      exact h4 ⟨D, hD, fun v hv h6 => h5 ⟨v, hv, h6⟩⟩
    choose D hD1 hD2 using h3
    have h4 := inter_club hac (I := ULift.{1} I) (by rw [Cardinal.mk_uLift, Cardinal.lift_lt, hI]; exact ha3)
      (fun i => D i.down) fun i => hD1 i.down
    obtain ⟨v, hv, _⟩ := h4.2.1 0 (lim_of hac).bot_lt
    have hva : v < a := h4.1 hv
    obtain ⟨y, hy, h5⟩ := ha2.2 v hva
    have hFa : F e x v < a := (h5 v le_rfl).trans hy
    obtain ⟨i, hi⟩ := hc2 (max (r a v) (r a (F e x v))) (max_lt ((hr a haL).2 v hva) ((hr a haL).2 _ hFa))
    exact hD2 i v (mem_iInter.1 hv ⟨i⟩) ⟨hva, hFa, (le_max_left _ _).trans hi, (le_max_right _ _).trans hi⟩
  choose ii hii using hpick
  obtain ⟨i0, hi0⟩ : ∃ i0, ∀ z < T, ∃ x < T, z ≤ x ∧ ii x = i0 := by
    by_contra hcon
    push Not at hcon
    choose b hb1 hb2 using hcon
    have h1 : (⨆ i, b i) < T := Ordinal.iSup_lt_of_lt_cof (by
      rw [hI, hcT]; exact Order.lt_succ_of_le (hs.le.trans (Order.le_succ k))) hb1
    exact hb2 (ii (⨆ i, b i)) _ h1 (Ordinal.le_iSup b _) rfl
  -- one step of the exhaustion
  set N : Or → Or → Set Or := fun z n => {a | ∃ y, y < T ∧ ii y = i0 ∧ z ≤ y ∧ y < n ∧ e n y < a ∧ a ∈ S y i0} with hN
  have hA : ∀ z, ∃ n, z < T → n < T ∧ ∀ x < T, ii x = i0 → z ≤ x → ¬ StatIn L (S x i0 \ N z n) := by
    intro z
    by_cases hz : z < T
    swap
    · exact ⟨0, fun h => (hz h).elim⟩
    by_contra hcon
    have h1 : ∀ n, ∃ x, n < T → x < T ∧ ii x = i0 ∧ z ≤ x ∧ StatIn L (S x i0 \ N z n) := by
      intro n
      by_cases hn : n < T
      · by_contra h2
        refine hcon ⟨n, fun _ => ⟨hn, fun x hx h3 h4 h5 => h2 ⟨x, fun _ => ⟨hx, h3, h4, h5⟩⟩⟩⟩
      · exact ⟨0, fun h => (hn h).elim⟩
    choose X hX using h1
    have hg : ∀ v < T, sq X v < T := fun v hv => sq_lt hTlim (fun x hx => (hX x hx).1) v (by
      rw [hcT]; exact Cardinal.lt_ord.1 hv)
    have hdis : ∀ v v', v < v' → v' < T → ¬ StatIn L
        ((S (X (sq X v)) i0 \ N z (sq X v)) ∩ (S (X (sq X v')) i0 \ N z (sq X v'))) := by
      intro v v' hvv hv' hst
      obtain ⟨h2, h3, h4, _⟩ := hX _ (hg v (hvv.trans hv'))
      have h5 := sq_gt (nx := X) hvv
      obtain ⟨a, ⟨ha1, _⟩, ⟨ha2, _⟩, _, ha3⟩ := hst _ (tail_club huL ((he _ (hg v' hv')).2 _ h5))
      exact ha3 ⟨_, h2, h3, h4, h5, ha1, ha2⟩
    refine hsat ⟨fun v => S (X (sq X v)) i0 \ N z (sq X v), fun v hv => ⟨fun a ha => ha.1.1, (hX _ (hg v hv)).2.2.2⟩, ?_⟩
    intro v hv v' hv' hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact hdis v v' h2 hv'
    · intro h3
      rw [inter_comm] at h3
      exact hdis v' v h2 hv h3
  choose nn hnn using hA
  -- the length of the iteration
  set q : Cardinal.{0} := max (c i0).card ℵ₀ with hq
  have hq0 : ℵ₀ ≤ q := le_max_right _ _
  have hqk : q < k := max_lt (Cardinal.lt_ord.1 (hc1 i0)) (h0.trans_lt hs)
  set m : Or := (Order.succ q).ord with hm
  have hmc : m.card = Order.succ q := Cardinal.card_ord _
  have hmk : m.card ≤ k := by rw [hmc]; exact Order.succ_le_of_lt hqk
  set G : Or → Or := sq fun x => max (nn x) x with hG
  have hGT : ∀ v ≤ m, G v < T := fun v hv => sq_lt hTlim (fun x hx => max_lt (hnn x hx).1 hx) v (by
    rw [hcT]
    exact lt_of_le_of_lt ((Ordinal.card_le_card hv).trans hmk) (Order.lt_succ_of_le (Order.le_succ k)))
  have hGn : ∀ u v, u < v → nn (G u) < G v := fun u v h =>
    lt_of_le_of_lt (le_max_left _ _) (sq_gt (nx := fun x => max (nn x) x) h)
  obtain ⟨x0, hx0, hx1, hx2⟩ := hi0 (G m) (hGT m le_rfl)
  have hD : ∀ u : Iio m, ∃ C, ClubIn L C ∧ ∀ a ∈ C, a ∈ S x0 i0 → a ∈ N (G u.1) (nn (G u.1)) := by
    intro u
    have hu : u.1 < m := u.2
    have h1 := (hnn (G u.1) (hGT _ hu.le)).2 x0 hx0 hx2 ((le_max_right _ _).trans
      ((sq_gt (nx := fun x => max (nn x) x) hu).le.trans hx1))
    by_contra h2
    refine h1 fun C hC => ?_
    by_contra h3
    refine h2 ⟨C, hC, fun a ha ha' => ?_⟩
    by_contra h4
    exact h3 ⟨a, ha, ha', h4⟩
  choose C hC1 hC2 using hD
  have hm0 : 0 < m := (Cardinal.isSuccLimit_ord (hq0.trans (Order.le_succ q))).bot_lt
  have : Nonempty (Iio m) := ⟨⟨0, hm0⟩⟩
  have hmI : #(Iio m) ≤ Cardinal.lift.{1} k := by rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le]; exact hmk
  have h1 := inter_club huL (hmI.trans_lt (by rw [hcL, Cardinal.lift_lt]; exact Order.lt_succ k)) C hC1
  obtain ⟨b, hb, hb1⟩ := small_bdd hk ((fun u => e (G m) (nn (G u))) '' Iio m) (mk_image_le.trans hmI) (by
    rintro _ ⟨u, hu, rfl⟩
    exact (he _ (hGT m le_rfl)).2 _ (hGn u m hu))
  have h2 := cl_club huL _ (K_ex hk he (hGT m le_rfl)) (K_mono e (G m))
  have hst := hii x0 hx0
  rw [hx2] at hst
  obtain ⟨a, ⟨⟨ha1, ha2⟩, ha3, _⟩, ha4⟩ := hst _ (inter2 huL (inter2 huL h1 h2) (tail_club huL hb))
  have haL : a < L := ha2.1
  have hac : ℵ₀ < a.cof := h0.trans_lt ha4.2.1
  have hsel : ∀ u : Iio m, ∃ y v, G u.1 ≤ y ∧ y < nn (G u.1) ∧ e (G m) y < v ∧ v ∈ Cl a (K e (G m)) ∧ v ∈ E y i0 a := by
    intro u
    obtain ⟨y, _, _, h3, h4, h5, h6⟩ := hC2 u a (mem_iInter.1 ha1 u) ha4
    have h7 : e (G m) (nn (G u.1)) < a := (hb1 _ ⟨u.1, u.2, rfl⟩).trans ha3
    have h8 : e (G m) y < a := by
      obtain ⟨w, hw, h9⟩ := ha2.2 _ (max_lt h7 h5)
      exact ((h9 _ (hGn u.1 m u.2) (le_max_left _ _) y h4).2 (le_max_right _ _)).trans hw
    obtain ⟨v, ⟨h9, h10⟩, h11⟩ := h6.2.2 _ (inter2 hac (cl_club hac _ ha2.2 (K_mono e (G m))) (tail_club hac h8))
    exact ⟨y, v, h3, h4, h10.1, h9, h11⟩
  choose y v hy1 hy2 hv1 hv2 hv3 using hsel
  set W : Set Or := {w | w < a ∧ r a w ≤ c i0} with hW
  have hWc : #W ≤ Cardinal.lift.{1} q := by
    refine le_trans ?_ (card_Iic hq0 (le_max_left _ _))
    refine mk_le_of_injective (f := fun w => (⟨r a w.1, w.2.2⟩ : Iic (c i0))) fun w w' h => ?_
    exact Subtype.ext ((hr a haL).1 w.2.1 w'.2.1 (congrArg (fun z : Iic (c i0) => z.1) h))
  have hfin : #(Iio m) ≤ #(W × W) := by
    refine mk_le_of_injective (f := fun u => (⟨v u, (hv3 u).1, (hv3 u).2.2.1⟩, ⟨F e (y u) (v u), (hv3 u).2.1, (hv3 u).2.2.2⟩)) ?_
    have key : ∀ u u' : Iio m, u.1 < u'.1 → v u = v u' → F e (y u) (v u) ≠ F e (y u') (v u') := by
      intro u u' h h3
      have h4 : y u < y u' := (hy2 u).trans ((hGn _ _ h).trans_le (hy1 u'))
      have h5 := hv1 u
      rw [h3] at h5 ⊢
      exact F_ne (hv2 u') ((hy2 u').trans (hGn _ _ u'.2)) h4 h5 (hv1 u')
    intro u u' huu
    have a1 : v u = v u' := congrArg (fun p : W × W => p.1.1) huu
    have a2 : F e (y u) (v u) = F e (y u') (v u') := congrArg (fun p : W × W => p.2.1) huu
    rcases lt_trichotomy u.1 u'.1 with h | h | h
    · exact (key u u' h a1 a2).elim
    · exact Subtype.ext h
    · exact (key u' u h a1.symm a2.symm).elim
  have h3 := hfin.trans (card_sq hq0 hWc hWc)
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le, hmc] at h3
  exact absurd (Order.lt_succ q) (not_lt.2 h3)

end Main

theorem main :
    (∀ (lam : Cardinal.{0}) (J : Set (Set Ordinal.{0})), ℵ₀ < lam → CompleteIdeal lam J → Saturated lam J →
      Precipitous J) ∧
    (∀ k : Cardinal.{0}, ℵ₀ ≤ k → k.ord.cof < k →
      ∃ A : Ordinal.{0} → Set Ordinal.{0},
        (∀ x < (Order.succ (Order.succ k)).ord, A x ⊆ Set.Iio (Order.succ k).ord ∧ StatIn (Order.succ k).ord (A x)) ∧
        ∀ x < (Order.succ (Order.succ k)).ord, ∀ y < (Order.succ (Order.succ k)).ord, x ≠ y →
          ¬ StatIn (Order.succ k).ord (A x ∩ A y)) :=
  ⟨fun _ _ hl hJ hs => saturated_precipitous hl hJ hs, fun _ hk hs => part2 hk hs⟩

end OMA.P_mo_450487

theorem OMA.solution : type_of% @OMA.S_mo_450487.main := by
  exact OMA.P_mo_450487.main
