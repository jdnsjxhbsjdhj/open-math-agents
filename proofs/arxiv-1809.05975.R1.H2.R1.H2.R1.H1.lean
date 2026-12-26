-- Credit: @bigdegenenergy
import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
We use tripods twice. At a three-separation they give a rooted triangle
on either side. In the bipartite minor they let us move the interior
of any of the nine links to either end. The two-bridge argument follows
the idea of Theorem 2.9 in Norin's Math 599 notes.
-/

namespace Wagner

open OMA.S_arxiv_1809_05975

variable {V : Type} {G : SimpleGraph V} {A B D T U : Set V} {x y z : V}

def E (G : SimpleGraph V) (A B : Set V) :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

lemma E.rev (h : E G A B) : E G B A := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  exact ⟨b, hb, a, ha, e.symm⟩

lemma E.big (h : E G A B) (a : A ⊆ D) (b : B ⊆ T) : E G D T := by
  obtain ⟨u, hu, v, hv, e⟩ := h
  exact ⟨u, a hu, v, b hv, e⟩

def ClosedOn (G : SimpleGraph V) (A : Set V) (p : V → Prop) :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → G.Adj x y → p x → p y

structure C (G : SimpleGraph V) (A : Set V) : Prop where
  ne : A.Nonempty
  spread : ∀ {p : V → Prop}, ClosedOn G A p →
    ∀ ⦃x y⦄, x ∈ A → y ∈ A → p x → p y

lemma ClosedOn.sub {p : V → Prop} (h : ClosedOn G A p) (s : B ⊆ A) :
    ClosedOn G B p := fun _ _ a b => h (s a) (s b)

lemma one (G : SimpleGraph V) (x : V) : C G {x} := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro p _ a b (rfl : a = x) (rfl : b = a) h
  exact h

lemma C.join (a : C G A) (b : C G B) (e : E G A B) : C G (A ∪ B) := by
  obtain ⟨u, hu, v, hv, huv⟩ := e
  refine ⟨⟨u, Or.inl hu⟩, ?_⟩
  intro p hp x y hx hy h
  have l := @a.spread p (hp.sub Set.subset_union_left)
  have r := @b.spread p (hp.sub Set.subset_union_right)
  have pu : p u := hx.elim (fun hx => l hx hu h)
    (fun hx => hp (Or.inr hv) (Or.inl hu) huv.symm (r hx hv h))
  exact hy.elim (fun hy => l hu hy pu)
    (fun hy => r hv hy (hp (Or.inl hu) (Or.inr hv) huv pu))

lemma C.glue (a : C G A) (b : C G B) (ha : x ∈ A) (hb : x ∈ B) :
    C G (A ∪ B) := by
  refine ⟨⟨x, Or.inl ha⟩, ?_⟩
  intro p hp u v hu hv h
  have l := @a.spread p (hp.sub Set.subset_union_left)
  have r := @b.spread p (hp.sub Set.subset_union_right)
  have hx := hu.elim (fun t => l t ha h) (fun t => r t hb h)
  exact hv.elim (fun t => l ha t hx) (fun t => r hb t hx)

lemma ofConn (h : (G.induce A).Connected) : C G A := by
  obtain ⟨⟨x, hx⟩⟩ := h.nonempty
  refine ⟨⟨x, hx⟩, ?_⟩
  intro p hp u v hu hv
  suffices ∀ {i j : A}, (G.induce A).Walk i j → p i.val → p j.val by
    exact this (h ⟨u, hu⟩ ⟨v, hv⟩).some
  intro i j w
  induction w with
  | nil => exact id
  | @cons i j k e _ ih => exact fun hi => ih (hp i.property j.property e hi)

lemma C.conn (a : C G A) : (G.induce A).Connected := by
  obtain ⟨x, hx⟩ := a.ne
  have : Nonempty A := ⟨⟨x, hx⟩⟩
  refine ⟨?_⟩
  intro u v
  let p : V → Prop := fun y => ∃ hy : y ∈ A, (G.induce A).Reachable u ⟨y, hy⟩
  have cl : ClosedOn G A p := by
    rintro i j hi hj e ⟨_, r⟩
    exact ⟨hj, r.trans (SimpleGraph.Adj.reachable e)⟩
  exact (a.spread cl u.property v.property ⟨_, .refl _⟩).choose_spec

def part (G : SimpleGraph V) (A : Set V) (x : V) : Set V :=
  {y | y ∈ A ∧ ∀ p : V → Prop, ClosedOn G A p → p x → p y}

lemma root (G : SimpleGraph V) (h : x ∈ A) : x ∈ part G A x :=
  ⟨h, fun _ _ t => t⟩

lemma step (h : y ∈ part G A x) (hz : z ∈ A) (e : G.Adj y z) : z ∈ part G A x :=
  ⟨hz, fun p cl t => cl h.1 hz e (h.2 p cl t)⟩

lemma component (h : x ∈ A) (G : SimpleGraph V) : C G (part G A x) := by
  refine ⟨⟨x, root _ h⟩, ?_⟩
  intro p cl i j hi hj pi
  have px : p x := by
    by_contra n
    apply hi.2 (fun v => v ∈ part G A x → ¬ p v) _ (fun _ => n) hi pi
    intro u v hu hv e t m pv
    exact t (step m hu e.symm) (cl m (step m hu e.symm) e.symm pv)
  apply hj.2 (fun v => v ∈ part G A x → p v) _ (fun _ => px) hj
  intro u v hu hv e t m
  exact cl (step m hu e.symm) m e (t (step m hu e.symm))

lemma C.exit (a : C G A) (hx : x ∈ A) (hy : y ∈ A)
    (h : x ∈ B) (n : y ∉ B) : E G B (A \ B) := by
  by_contra no
  apply n (a.spread (p := fun v => v ∈ B) _ hx hy h)
  intro i j _ hj e t
  by_contra m
  exact no ⟨i, t, j, ⟨hj, m⟩, e⟩

abbrev I := Fin 3

def Arm (G : SimpleGraph V) (x t : V) (U : Set V) :=
  (U = ∅ ∧ t = x) ∨ (C G U ∧ E G {x} U ∧ t ∈ U)

lemma armPart (a : C G A) (hx : x ∈ A) (ht : y ∈ A) :
    Arm G x y (part G (A \ {x}) y) := by
  by_cases h : y = x
  · refine Or.inl ⟨Set.eq_empty_of_forall_notMem ?_, h⟩
    intro v hv
    exact hv.1.2 (hv.2 (fun u => u = x) (fun _ _ hi _ _ eq => (hi.2 eq).elim) h)
  have m : y ∈ A \ {x} := ⟨ht, h⟩
  obtain ⟨u, hu, v, hv, e⟩ := a.exit ht hx (root G m) (fun q => q.1.2 rfl)
  have eq : v = x := by
    by_contra n
    exact hv.2 (step hu ⟨hv.1, n⟩ e)
  exact .inr ⟨component m G, ⟨v, eq, u, hu, e.symm⟩, root _ m⟩

structure Fan (G : SimpleGraph V) (A : Set V) (t : I → V) (x : V)
    (U : I → Set V) : Prop where
  center : x ∈ A
  arm : ∀ i, Arm G x (t i) (U i)
  sub : ∀ i, U i ⊆ A \ {x}
  sep : ∀ i j, i ≠ j → Disjoint (U i) (U j)

lemma tripod [Fintype V] (a : C G A) (t : I → V) (ht : ∀ i, t i ∈ A) :
    ∃ x U, Fan G A t x U := by
  classical
  let s : Finset (Set V) := Finset.univ.filter fun X =>
    X ⊆ A ∧ C G X ∧ t 0 ∈ X ∧ t 1 ∈ X
  have ha : A ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.Subset.rfl, a, ht 0, ht 1⟩
  obtain ⟨P, hp, mn⟩ := Finset.exists_min_image s Set.ncard ⟨_, ha⟩
  obtain ⟨ps, cp, t0, t1⟩ := (Finset.mem_filter.mp hp).2
  let W := part G (A \ P) (t 2)
  obtain ⟨x, hx, wx⟩ : ∃ x ∈ P, Arm G x (t 2) W := by
    by_cases h : t 2 ∈ P
    · refine ⟨_, h, Or.inl ⟨Set.eq_empty_of_forall_notMem ?_, rfl⟩⟩
      intro v hv
      exact hv.1.2 (hv.2 (fun u => u ∈ P) (fun _ _ hi _ _ hi' => (hi.2 hi').elim) h)
    have m : t 2 ∈ A \ P := ⟨ht 2, h⟩
    obtain ⟨u, hu, v, hv, e⟩ := a.exit (ht 2) (ht 0) (root G m) (fun q => q.1.2 t0)
    have eq : v ∈ P := by
      by_contra n
      exact hv.2 (step hu ⟨hv.1, n⟩ e)
    exact ⟨_, eq, Or.inr ⟨component m _, ⟨v, rfl, u, hu, e.symm⟩, root _ m⟩⟩
  let L := part G (P \ {x}) (t 0)
  let R := part G (P \ {x}) (t 1)
  have lr : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro z hl hr
    have i : t 0 ∈ P \ {x} := ⟨t0, fun e =>
      hl.1.2 (hl.2 (fun u => u ∈ ({x} : Set V)) (fun _ _ hu _ _ m => (hu.2 m).elim) e)⟩
    have j : t 1 ∈ L := by
      by_contra n
      exact hr.2 (fun u => u ∉ L) (fun _ _ hu _ e q m => q (step m hu e.symm)) n hl
    have lsub : L ⊆ P := fun _ h => h.1.1
    have lt : L ⊂ P := ⟨lsub, fun sub => (sub hx).1.2 rfl⟩
    have ls : L ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lsub.trans ps, component i _, root _ i, j⟩
    exact (Set.ncard_lt_ncard lt (Set.toFinite _)).not_ge (mn _ ls)
  have lw : Disjoint L W := Set.disjoint_left.mpr fun _ h q => q.1.2 h.1.1
  have rw' : Disjoint R W := Set.disjoint_left.mpr fun _ h q => q.1.2 h.1.1
  refine ⟨x, ![L, R, W], ps hx, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact armPart cp hx t0
    · exact armPart cp hx t1
    · exact wx
  · intro i
    fin_cases i
    · exact fun _ h => ⟨ps h.1.1, h.1.2⟩
    · exact fun _ h => ⟨ps h.1.1, h.1.2⟩
    · exact fun _ h => ⟨h.1.1, fun e => h.1.2 ((show _ = x from e).symm ▸ hx)⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact lr | exact lr.symm | exact lw | exact lw.symm | exact rw' | exact rw'.symm

-- A side of a separation with boundary S.
structure Side (G : SimpleGraph V) (S A : Set V) : Prop where
  ne : A.Nonempty
  out : ∃ v, v ∉ A ∧ v ∉ S
  away : ∀ ⦃v⦄, v ∈ A → v ∉ S
  wall : ∀ ⦃v w⦄, v ∈ A → G.Adj v w → w ∈ A ∨ w ∈ S

def Strong (G : SimpleGraph V) (k : ℕ) :=
  ∀ (S : Finset V) (A : Set V), S.card ≤ k → Side G S A → False

lemma Side.cross {S : Finset V} (h : Side G S A)
    (f : ∀ (X Y : Set V), X.Nonempty → Y.Nonempty → Disjoint X Y →
      Disjoint X (S : Set V) → Disjoint Y (S : Set V) →
      (∀ v : V, v ∈ X ∨ v ∈ Y ∨ v ∈ S) → E G X Y) : False := by
  obtain ⟨z, hz, nz⟩ := h.out
  obtain ⟨x, hx, y, hy, e⟩ := f A {v | v ∉ A ∧ v ∉ S} h.ne ⟨z, hz, nz⟩
    (Set.disjoint_left.mpr fun _ t m => m.1 t)
    (Set.disjoint_left.mpr fun _ t => h.away t)
    (Set.disjoint_left.mpr fun _ t => t.2) (by
      intro v
      by_cases t : v ∈ A
      · exact .inl t
      by_cases m : v ∈ S
      · exact .inr (.inr m)
      exact .inr (.inl ⟨t, m⟩))
  exact (h.wall hx e).elim hy.1 hy.2

variable {S : Finset V} {s : I → V}

lemma Side.touches (h : Side G S A) (h3 : Strong G 2) (sz : S.card = 3)
    (hx : x ∈ A) (hy : y ∈ S) : E G (part G A x) {y} := by
  classical
  by_contra no
  obtain ⟨z, hz, nz⟩ := h.out
  apply h3 (S.erase y) (part G A x) (by rw [Finset.card_erase_of_mem hy, sz])
  refine ⟨⟨x, root _ hx⟩, ⟨z, fun m => hz m.1, fun m => nz (Finset.mem_of_mem_erase m)⟩,
    fun _ m t => h.away m.1 (Finset.mem_of_mem_erase t), ?_⟩
  intro i j hi e
  rcases h.wall hi.1 e with m | m
  · exact .inl (step hi m e)
  · exact .inr (Finset.mem_erase.mpr ⟨fun eq => no ⟨_, hi, _, eq, e⟩, m⟩)

structure Spokes (G : SimpleGraph V) (A : Set V) (s : I → V) (x : V)
    (W : I → Set V) : Prop where
  conn : ∀ i, C G (W i)
  hit : ∀ i, E G {x} (W i)
  mem : ∀ i, s i ∈ W i
  loc : ∀ i, W i ⊆ (A \ {x}) ∪ {s i}
  sep : ∀ i j, i ≠ j → Disjoint (W i) (W j)

lemma Side.spokes [Fintype V] (h : Side G S A) (h3 : Strong G 2) (sz : S.card = 3)
    (inj : Function.Injective s) (hs : ∀ i, s i ∈ S) :
    ∃ x ∈ A, ∃ W, Spokes G A s x W := by
  obtain ⟨a, ha⟩ := h.ne
  have ex : ∀ i, ∃ t ∈ part G A a, G.Adj t (s i) := by
    intro i
    obtain ⟨t, m, u, (rfl : u = s i), e⟩ := h.touches h3 sz ha (hs i)
    exact ⟨t, m, e⟩
  choose t mt et using ex
  obtain ⟨x, U, f⟩ := tripod (component ha G) t mt
  have d : ∀ i j, s i ∉ U j := fun i j m => h.away (f.sub j m).1.1 (hs i)
  refine ⟨x, f.center.1, fun i => U i ∪ {s i}, ?_, ?_, fun _ => Or.inr rfl, ?_, ?_⟩
  · intro i
    rcases f.arm i with ⟨q, _⟩ | ⟨c, _, m⟩
    · rw [q, Set.empty_union]
      exact one _ _
    exact c.join (one _ _) ⟨_, m, _, rfl, et i⟩
  · intro i
    rcases f.arm i with ⟨_, q⟩ | ⟨_, e, _⟩
    · exact ⟨_, q, _, Or.inr rfl, et i⟩
    exact e.big Set.Subset.rfl Set.subset_union_left
  · intro i v m
    exact m.imp (fun t => ⟨(f.sub _ t).1.1, (f.sub _ t).2⟩) id
  · intro i j n
    apply Set.disjoint_left.mpr
    intro v hi hj
    rcases hi with hi | (rfl : v = s i)
    · rcases hj with hj | (rfl : v = s j)
      · exact Set.disjoint_left.mp (f.sep _ _ n) hi hj
      exact d _ _ hi
    exact hj.elim (d _ _) (fun e => n (inj e))

lemma Spokes.extend [Fintype V] {W : I → Set V} (p : Spokes G A s x W) (hx : x ∈ A)
    (h : Side G S A) (h3 : Strong G 2) (hs : ∀ i, s i ∈ S)
    (cov : ∀ v ∈ S, ∃ i, s i = v) :
    ∃ R, Spokes G A s x R ∧ ∀ v ∈ A, v ≠ x → ∃ i, v ∈ R i := by
  classical
  let allW := Finset.univ.filter (Spokes G A s x)
  obtain ⟨R, hr, mx⟩ := Finset.exists_max_image allW (fun R => (⋃ i, R i).ncard)
    ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩⟩
  have q := (Finset.mem_filter.mp hr).2
  refine ⟨R, q, ?_⟩
  let D := {v | v ∈ A ∧ v ≠ x ∧ v ∉ ⋃ i, R i}
  intro v hv nv
  by_contra n
  have m : v ∈ D := ⟨hv, nv, fun t => n (Set.mem_iUnion.mp t)⟩
  have ex : ∃ u ∈ D, ∃ i, E G {u} (R i) := by
    by_contra no
    have sx := h.away hx
    apply h3 {x} D (by simp)
    refine ⟨⟨v, m⟩, ⟨s 0, fun t => h.away t.1 (hs _), ?_⟩,
      fun u t e => t.2.1 (Finset.mem_singleton.mp e), ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_singleton]
      exact fun e => sx (e ▸ hs 0)
    intro u w hu e
    have miss : w ∉ ⋃ i, R i := by
      intro t
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp t
      exact no ⟨_, hu, i, _, rfl, _, hi, e⟩
    by_cases eq : w = x
    · exact .inr (Finset.mem_singleton.mpr eq)
    rcases h.wall hu.1 e with t | t
    · exact .inl ⟨t, eq, miss⟩
    obtain ⟨i, rfl⟩ := cov _ t
    exact (miss (Set.mem_iUnion.mpr ⟨_, q.mem i⟩)).elim
  obtain ⟨u, hu, i, e⟩ := ex
  let F : I → Set V := fun j => if j = i then R j ∪ {u} else R j
  have inc : ∀ j, R j ⊆ F j := by
    intro j
    dsimp [F]
    split
    · exact Set.subset_union_left
    exact Set.Subset.rfl
  have casesF : ∀ j w, w ∈ F j → w ∈ R j ∨ w = u ∧ j = i := by
    intro j w
    dsimp [F]
    split
    · exact fun t => t.imp id (fun m => ⟨m, by assumption⟩)
    exact Or.inl
  have good : Spokes G A s x F := by
    refine ⟨?_, fun j => (q.hit j).big Set.Subset.rfl (inc j), fun j => inc _ (q.mem j), ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simp only [F, if_true]
        exact (q.conn i).join (one _ _) e.rev
      simpa only [F, if_neg hj] using q.conn j
    · intro j w hw
      rcases casesF _ _ hw with t | ⟨rfl, _⟩
      · exact q.loc j t
      exact Or.inl ⟨hu.1, hu.2.1⟩
    intro j k n
    apply Set.disjoint_left.mpr
    intro w hj hk
    rcases casesF _ _ hj with a | ⟨a, b⟩ <;> rcases casesF _ _ hk with c | ⟨c, d⟩
    · exact Set.disjoint_left.mp (q.sep _ _ n) a c
    · exact hu.2.2 (c ▸ Set.mem_iUnion.mpr ⟨_, a⟩)
    · exact hu.2.2 (a ▸ Set.mem_iUnion.mpr ⟨_, c⟩)
    · exact n (b.trans d.symm)
  have lt : (⋃ j, R j) ⊂ ⋃ j, F j := by
    refine ⟨Set.iUnion_mono inc, fun sub => hu.2.2 (sub (Set.mem_iUnion.mpr ⟨i, ?_⟩))⟩
    simp [F]
  exact (Set.ncard_lt_ncard lt (Set.toFinite _)).not_ge
    (mx F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩))

def High (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :=
  ∀ v : V, 4 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card

lemma Spokes.extra [Fintype V] [DecidableRel G.Adj] (hd : High G)
    (h : Side G S A) (h3 : Strong G 2) (sz : S.card = 3)
    (hs : ∀ i, s i ∈ S) (full : ∀ v ∈ S, ∃ i, s i = v) {W : I → Set V} (p : Spokes G A s x W) (hx : x ∈ A)
    (cov : ∀ v ∈ A, v ≠ x → ∃ i, v ∈ W i) :
    ∃ i j, i ≠ j ∧ E G (W i) (W j) := by
  classical
  obtain ⟨v, hv, nv⟩ : ∃ v ∈ A, v ≠ x := by
    by_contra n
    have sub : Finset.univ.filter (fun u => G.Adj x u) ⊆ S := by
      intro u t
      have e := (Finset.mem_filter.mp t).2
      exact (h.wall hx e).resolve_left fun m => n ⟨_, m, e.ne.symm⟩
    exact (show ¬ 4 ≤ 3 by decide) (sz ▸ (hd x).trans (Finset.card_le_card sub))
  obtain ⟨i, hi⟩ := cov v hv nv
  by_contra no
  obtain ⟨z, hz, nz⟩ := h.out
  apply h3 {x, s i} (A ∩ W i)
    ((Finset.card_insert_le _ _).trans (by simp))
  refine ⟨⟨v, hv, hi⟩, ⟨z, fun m => hz m.1, ?_⟩, ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hz hx
    · exact nz (hs i)
  · intro u hu t
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at t
    have m := h.away hu.1
    rcases p.loc i hu.2 with a | (rfl : u = s i)
    · exact t.elim a.2 (fun e => m (e.symm ▸ hs i))
    exact m (hs _)
  intro u w hu e
  by_cases eq : w = x
  · exact Or.inr (by simp [eq])
  have same : ∀ j, w ∈ W j → i = j := fun j m =>
    Classical.byContradiction fun n => no ⟨i, j, n, u, hu.2, w, m, e⟩
  rcases h.wall hu.1 e with t | t
  · obtain ⟨j, m⟩ := cov w t eq
    exact Or.inl ⟨t, (same j m).symm ▸ m⟩
  obtain ⟨j, rfl⟩ := full w t
  have r := same j (p.mem j)
  exact Or.inr (by simp [r])

lemma third (i j : I) : ∃ k : I, k ≠ i ∧ k ≠ j := by
  exact (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j

lemma three {i j k : I} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (l : I) : l = i ∨ l = j ∨ l = k := by
  exact (by decide : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j →
    l = i ∨ l = j ∨ l = k) i j k l ij ki kj

structure Triangle (G : SimpleGraph V) (S A : Set V) (R : V → Set V) : Prop where
  conn : ∀ v, C G (R v)
  mem : ∀ v, v ∈ R v
  loc : ∀ v w, w ∈ R v → w = v ∨ (w ∈ A ∧ v ∈ S)
  sep : ∀ v w, v ∉ A → w ∉ A → v ≠ w → Disjoint (R v) (R w)
  adj : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → E G (R v) (R w)

lemma rooted [Fintype V] [DecidableRel G.Adj] (hd : High G)
    (h : Side G S A) (h3 : Strong G 2) (sz : S.card = 3) :
    ∃ R, Triangle G S A R := by
  classical
  let b : I ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans sz)).symm
  let s : I → V := fun i => (b i).val
  have inj : Function.Injective s := Subtype.val_injective.comp b.injective
  have hs : ∀ i, s i ∈ S := fun i => (b i).property
  have cov : ∀ v ∈ S, ∃ i, s i = v := fun v t =>
    ⟨b.symm ⟨v, t⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩
  obtain ⟨x, hx, U, p⟩ := h.spokes h3 sz inj hs
  obtain ⟨W, q, cover⟩ := p.extend hx h h3 hs cov
  obtain ⟨i, j, ij, e⟩ := q.extra hd h h3 sz hs cov hx cover
  obtain ⟨k, ki, kj⟩ := third i j
  let F := fun l => if l = k then W l ∪ {x} else W l
  have sub : ∀ l, W l ⊆ F l := by
    intro l
    dsimp [F]
    split
    · exact Set.subset_union_left
    exact Set.Subset.rfl
  have loc : ∀ l v, v ∈ F l → v = s l ∨ v ∈ A := by
    intro l v m
    have aux : v ∈ W l → v = s l ∨ v ∈ A :=
      fun t => (q.loc l t).elim (fun a => Or.inr a.1) Or.inl
    dsimp [F] at m
    split at m
    · exact m.elim aux (fun eq => Or.inr ((show v = x from eq).symm ▸ hx))
    exact aux m
  have miss : ∀ l, x ∉ W l := fun l t =>
    (q.loc l t).elim (fun a => a.2 rfl) (fun eq => h.away hx ((show x = s l from eq).symm ▸ hs l))
  have sep : ∀ l m, l ≠ m → Disjoint (F l) (F m) := by
    intro l m n
    have d := q.sep l m n
    dsimp [F]
    split <;> split
    · exact (n (by exact (show l = k by assumption).trans (show m = k by assumption).symm)).elim
    · exact Disjoint.union_left d (Set.disjoint_singleton_left.mpr (miss m))
    · exact Disjoint.union_right d (Set.disjoint_singleton_right.mpr (miss l))
    exact d
  have ed : ∀ l m, l ≠ m → E G (F l) (F m) := by
    have inc : ({x} : Set V) ⊆ F k := by simp [F]
    intro l m n
    by_cases a : l = k
    · subst l
      exact (q.hit m).big inc (sub _)
    by_cases c : m = k
    · subst m
      exact (q.hit l).rev.big (sub _) inc
    apply E.big _ (sub _) (sub _)
    rcases three ij ki kj l with rfl | rfl | rfl <;>
      rcases three ij ki kj m with rfl | rfl | rfl <;> first | contradiction | exact e | exact e.rev
  let R : V → Set V := fun v => if m : v ∈ S then F (b.symm ⟨v, m⟩) else {v}
  have rs : ∀ l, R (s l) = F l := by
    intro l
    simp only [R, dif_pos (hs l)]
    exact congrArg F (b.symm_apply_apply l)
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases m : v ∈ S
    · obtain ⟨l, rfl⟩ := cov _ m
      rw [rs]
      dsimp [F]
      split
      · exact (q.conn _).join (one _ _) (q.hit _).rev
      exact q.conn _
    simpa only [R, dif_neg m] using one G v
  · intro v
    by_cases m : v ∈ S
    · obtain ⟨l, rfl⟩ := cov _ m
      rw [rs]
      exact sub _ (q.mem _)
    simp [R, m]
  · intro v w t
    by_cases m : v ∈ S
    · obtain ⟨l, rfl⟩ := cov _ m
      rw [rs] at t
      exact (loc l w t).imp id (fun a => ⟨a, m⟩)
    simp only [R, dif_neg m] at t
    exact .inl t
  · intro v w av aw n
    by_cases mv : v ∈ S
    · obtain ⟨l, rfl⟩ := cov _ mv
      rw [rs]
      by_cases mw : w ∈ S
      · obtain ⟨m, rfl⟩ := cov _ mw
        rw [rs]
        exact sep _ _ (fun r => n (congrArg s r))
      simp only [R, dif_neg mw, Set.disjoint_singleton_right]
      exact fun t => (loc l w t).elim n.symm (fun a => aw a)
    rw [show R v = {v} by simp [R, mv], Set.disjoint_singleton_left]
    by_cases mw : w ∈ S
    · obtain ⟨m, rfl⟩ := cov _ mw
      rw [rs]
      exact fun t => (loc m v t).elim n (fun a => av a)
    simp [R, mw, n]
  · intro v mv w mw n
    obtain ⟨l, rfl⟩ := cov _ mv
    obtain ⟨m, rfl⟩ := cov _ mw
    rw [rs, rs]
    exact ed _ _ (fun r => n (congrArg s r))

-- Image of a connected set under replacement of vertices by bags.
def bags (F : V → Set V) (X : Set V) : Set V := {w | ∃ v ∈ X, w ∈ F v}

variable {H : SimpleGraph V}

lemma C.bagsConn (h : C H A) (F : V → Set V) (c : ∀ v, C G (F v))
    (e : ∀ u ∈ A, ∀ v ∈ A, H.Adj u v → F u = F v ∨ E G (F u) (F v)) :
    C G (bags F A) := by
  obtain ⟨v, hv⟩ := h.ne
  obtain ⟨w, hw⟩ := (c v).ne
  refine ⟨⟨w, v, hv, hw⟩, ?_⟩
  rintro p cl i j ⟨a, ha, ai⟩ ⟨b, hb, bj⟩ pi
  let q : V → Prop := fun u => ∀ t ∈ F u, p t
  have fill : ∀ u ∈ A, ∀ t ∈ F u, p t → q u :=
    fun u hu _ ht pt _ hs => (c u).spread (cl.sub (fun _ m => ⟨u, hu, m⟩)) ht hs pt
  suffices ClosedOn H A q from h.spread this ha hb (fill _ ha _ ai pi) j bj
  intro u t hu ht adj qu
  rcases e _ hu _ ht adj with eq | ⟨l, hl, r, hr, lr⟩
  · unfold q at *
    rwa [← eq]
  exact fill _ ht _ hr (cl ⟨_, hu, hl⟩ ⟨_, ht, hr⟩ lr (qu _ hl))

structure Model (H : SimpleGraph V) (X : Fin 5 → Set V) : Prop where
  c : ∀ i, C H (X i)
  d : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  e : ∀ i j, i ≠ j → E H (X i) (X j)

lemma Model.done {X : Fin 5 → Set V} (m : Model G X) : HasCompleteMinor G 5 :=
  ⟨X, fun i => ⟨(m.c i).ne, (m.c i).conn⟩, m.d, m.e⟩

lemma Model.move {X : Fin 5 → Set V} (m : Model H X) (h : Side H S A)
    {k : Fin 5} (free : ∀ u ∈ X k, u ∉ A ∧ u ∉ S) (i : Fin 5) :
    ∃ f : V → V, ∀ u ∈ X i, f u ∈ X i ∧ f u ∉ A ∧
      (u ∈ A → f u ∈ S) ∧ (u ∉ A → f u = u) := by
  classical
  by_cases t : ∃ v ∈ X i, v ∈ S
  · obtain ⟨v, hv, sv⟩ := t
    refine ⟨fun u => if u ∈ A then v else u, ?_⟩
    intro u hu
    dsimp
    split
    · exact ⟨hv, fun a => h.away a sv, fun _ => sv, fun n => (n (by assumption)).elim⟩
    · exact ⟨hu, by assumption, fun a => False.elim (by contradiction), fun _ => rfl⟩
  have ex : ∃ u ∈ X i, u ∉ A := by
    by_cases eq : i = k
    · subst i
      obtain ⟨u, hu⟩ := (m.c k).ne
      exact ⟨u, hu, (free _ hu).1⟩
    obtain ⟨u, hu, v, hv, e⟩ := m.e i k eq
    exact ⟨u, hu, fun a => (h.wall a e).elim (free _ hv).1 (free _ hv).2⟩
  obtain ⟨u, hu, nu⟩ := ex
  have out : ClosedOn H (X i) (fun v => v ∉ A) := fun v w hv _ e nv aw =>
    (h.wall aw e.symm).elim nv (fun sv => t ⟨v, hv, sv⟩)
  exact ⟨id, fun v hv => ⟨hv, (m.c i).spread out hu hv nu,
    fun a => ((m.c i).spread out hu hv nu a).elim, fun _ => rfl⟩⟩

lemma Model.project [Fintype V] [DecidableRel G.Adj] {X : Fin 5 → Set V} (m : Model H X)
    (hd : High G) (h3 : Strong G 2) (sz : S.card = 3)
    (edges : ∀ ⦃u v⦄, H.Adj u v → G.Adj u v ∨ (u ∈ S ∧ v ∈ S))
    (h : Side G S A) {k : Fin 5} (free : ∀ u ∈ X k, u ∉ A ∧ u ∉ S) :
    HasCompleteMinor G 5 := by
  have h' : Side H S A := ⟨h.ne, h.out, h.away, fun _ _ a e =>
    (edges e).elim (h.wall a) (fun t => Or.inr t.2)⟩
  obtain ⟨R, r⟩ := rooted hd h h3 sz
  choose f hf using m.move h' free
  let F := fun i u => R (f i u)
  have keep : ∀ i u, u ∈ X i → u ∈ A ∨ u ∈ S → f i u ∈ S := by
    intro i u hu a
    by_cases b : u ∈ A
    · exact (hf i u hu).2.2.1 b
    rw [(hf i u hu).2.2.2 b]
    exact a.resolve_left b
  have link : ∀ i u, u ∈ X i → ∀ j v, v ∈ X j → H.Adj u v →
      f i u ≠ f j v → E G (F i u) (F j v) := by
    intro i u hu j v hv e n
    by_cases a : u ∈ A
    · exact r.adj _ (keep _ _ hu (.inl a)) _ (keep _ _ hv (h'.wall a e)) n
    by_cases b : v ∈ A
    · exact r.adj _ (keep _ _ hu (h'.wall b e.symm)) _ (keep _ _ hv (.inl b)) n
    rcases edges e with g | ⟨l, t⟩
    · unfold F
      rw [(hf i u hu).2.2.2 a, (hf j v hv).2.2.2 b]
      exact ⟨_, r.mem _, _, r.mem _, g⟩
    exact r.adj _ (keep _ _ hu (.inr l)) _ (keep _ _ hv (.inr t)) n
  have diff : ∀ i j, i ≠ j → ∀ u ∈ X i, ∀ v ∈ X j, f i u ≠ f j v :=
    fun i j n u hu v hv eq => Set.disjoint_left.mp (m.d _ _ n)
      (hf i u hu).1 (eq.symm ▸ (hf j v hv).1)
  apply Model.done (X := fun i => bags (F i) (X i))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply (m.c i).bagsConn _ (fun _ => r.conn _)
    intro u hu v hv e
    by_cases eq : f i u = f i v
    · exact .inl (congrArg R eq)
    exact .inr (link _ _ hu _ _ hv e eq)
  · intro i j n
    apply Set.disjoint_left.mpr
    rintro z ⟨u, hu, a⟩ ⟨v, hv, b⟩
    exact Set.disjoint_left.mp (r.sep _ _ (hf i u hu).2.1 (hf j v hv).2.1
      (diff _ _ n _ hu _ hv)) a b
  intro i j n
  obtain ⟨u, hu, v, hv, e⟩ := m.e _ _ n
  exact (link _ _ hu _ _ hv e (diff _ _ n _ hu _ hv)).big
    (fun _ a => ⟨_, hu, a⟩) (fun _ b => ⟨_, hv, b⟩)

lemma four [Fintype V] [DecidableRel G.Adj] (hn : ¬ HasCompleteMinor G 5)
    (hm : ∀ u v, u ≠ v → ¬ G.Adj u v →
      HasCompleteMinor (G ⊔ SimpleGraph.edge u v) 5)
    (hd : High G) (h3 : Strong G 2)
    (hk : ∀ S : Finset V, ∀ A, S.card ≤ 3 → G.IsClique (S : Set V) → Side G S A → False) :
    Strong G 3 := by
  classical
  intro S A le h
  by_cases sm : S.card ≤ 2
  · exact h3 _ _ sm h
  have sz : S.card = 3 := by omega
  apply hk _ _ le _ h
  intro u hu v hv n
  by_contra na
  let H := G ⊔ SimpleGraph.edge u v
  obtain ⟨X, hc, d, e⟩ := hm u v n na
  have m : Model H X := ⟨fun i => ofConn (hc i).2, d, e⟩
  have edges : ∀ ⦃a b⦄, H.Adj a b → G.Adj a b ∨ (a ∈ S ∧ b ∈ S) := by
    intro a b ab
    rcases (SimpleGraph.sup_adj _ _ _ _).mp ab with g | t
    · exact Or.inl g
    rcases ((SimpleGraph.edge_adj _ _ _ _).mp t).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨hu, hv⟩
    exact Or.inr ⟨hv, hu⟩
  obtain ⟨k, free⟩ : ∃ i, ∀ v ∈ X i, v ∉ S := by
    by_contra no
    push Not at no
    choose f hf sf using no
    let g : Fin 5 → ↥S := fun i => ⟨f i, sf i⟩
    have inj : Function.Injective g := by
      intro i j eq
      have a : f i = f j := congrArg Subtype.val eq
      by_contra ij
      exact Set.disjoint_left.mp (d _ _ ij) (hf i) (a.symm ▸ hf j)
    have := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin, Fintype.card_coe, sz] at this
    omega
  apply hn
  by_cases z : ∃ v ∈ X k, v ∈ A
  · obtain ⟨v, t, a⟩ := z
    let B := {w | w ∉ A ∧ w ∉ S}
    have b : Side G S B := by
      obtain ⟨w, nw, sw⟩ := h.out
      refine ⟨⟨w, nw, sw⟩, ⟨v, fun m => m.1 a, h.away a⟩, fun _ q => q.2, ?_⟩
      intro i j hi g
      by_cases sj : j ∈ S
      · exact .inr sj
      exact .inl ⟨fun x => (h.wall x g.symm).elim hi.1 hi.2, sj⟩
    have cl : ClosedOn H (X k) (fun w => w ∈ A) := by
      intro i j _ hj g ai
      rcases edges g with r | r
      · exact (h.wall ai r).resolve_right (free _ hj)
      exact (free _ hj r.2).elim
    exact m.project hd h3 sz edges b (k := k)
      (fun w hw => ⟨fun q => q.1 ((m.c k).spread cl t hw a), free _ hw⟩)
  exact m.project hd h3 sz edges h (k := k) (fun w hw => ⟨fun a => z ⟨_, hw, a⟩, free _ hw⟩)

-- A link records its interior. An empty interior means a direct edge.
def Link (G : SimpleGraph V) (A U B : Set V) :=
  (U = ∅ ∧ E G A B) ∨ (C G U ∧ E G A U ∧ E G U B)

lemma Link.rev (h : Link G A U B) : Link G B U A :=
  h.imp (fun t => ⟨t.1, t.2.rev⟩) (fun t => ⟨t.1, t.2.2.rev, t.2.1.rev⟩)

lemma Link.big {L R : Set V} (h : Link G A U B) (l : A ⊆ L) (r : B ⊆ R) :
    Link G L U R := h.imp (fun t => ⟨t.1, t.2.big l r⟩)
      (fun t => ⟨t.1, t.2.1.big l Set.Subset.rfl, t.2.2.big Set.Subset.rfl r⟩)

lemma Link.take (h : Link G A U B) (a : C G A) : C G (A ∪ U) := by
  rcases h with ⟨rfl, _⟩ | ⟨c, e, _⟩
  · rwa [Set.union_empty]
  exact a.join c e

lemma Link.edge (h : Link G A U B) : E G (A ∪ U) B := by
  rcases h with ⟨_, e⟩ | ⟨_, _, e⟩
  · exact e.big Set.subset_union_left Set.Subset.rfl
  exact e.big Set.subset_union_right Set.Subset.rfl

lemma armsLink {t u : V} (a : Arm G x t D) (b : Arm G y u T) (e : G.Adj t u) :
    Link G {x} (D ∪ T) {y} := by
  rcases a with ⟨rfl, rfl⟩ | ⟨ca, ea, ma⟩ <;>
    rcases b with ⟨rfl, rfl⟩ | ⟨cb, eb, mb⟩
  · exact .inl ⟨Set.empty_union _, _, rfl, _, rfl, e⟩
  · rw [Set.empty_union]
    exact .inr ⟨cb, ⟨_, rfl, _, mb, e⟩, eb.rev⟩
  · rw [Set.union_empty]
    exact .inr ⟨ca, ea, _, ma, _, rfl, e⟩
  exact .inr ⟨ca.join cb ⟨_, ma, _, mb, e⟩, ea.big Set.Subset.rfl Set.subset_union_left,
    eb.rev.big Set.subset_union_right Set.Subset.rfl⟩

structure Net (G : SimpleGraph V) (a b : I → V) (L : I → I → Set V) : Prop where
  path : ∀ i j, Link G {a i} (L i j) {b j}
  ai : Function.Injective a
  bi : Function.Injective b
  ab : ∀ i j, a i ≠ b j
  left : ∀ k i j, a k ∉ L i j
  right : ∀ k i j, b k ∉ L i j
  apart : ∀ i j k l, i ≠ k ∨ j ≠ l → Disjoint (L i j) (L k l)

variable {a b : I → V} {L : I → I → Set V}

lemma Net.flip (g : Net G a b L) : Net G b a (fun i j => L j i) :=
  ⟨fun i j => (g.path j i).rev, g.bi, g.ai, fun i j => (g.ab j i).symm,
    fun k i j => g.right k j i, fun k i j => g.left k j i,
    fun _ _ _ _ n => g.apart _ _ _ _ n.symm⟩

lemma Fan.avoid {X : I → Set V} {t : I → I → V} {U : I → I → Set V}
    (f : ∀ i, Fan G (X i) (t i) (a i) (U i))
    (dx : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (k i j : I) : a k ∉ U i j := by
  intro m
  have n := (f i).sub _ m
  by_cases e : k = i
  · exact n.2 (congrArg a e)
  exact Set.disjoint_left.mp (dx k i e) (f k).center n.1

lemma Fan.distinct {X : I → Set V} {t : I → I → V} {U : I → I → Set V}
    (f : ∀ i, Fan G (X i) (t i) (a i) (U i))
    (dx : ∀ i j, i ≠ j → Disjoint (X i) (X j)) : Function.Injective a := by
  intro i j e
  by_contra n
  exact Set.disjoint_left.mp (dx i j n) (f i).center (e.symm ▸ (f j).center)

lemma Fan.separate {X : I → Set V} {t : I → I → V} {U : I → I → Set V}
    (f : ∀ i, Fan G (X i) (t i) (a i) (U i))
    (dx : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (i j k l : I)
    (n : i ≠ k ∨ j ≠ l) : Disjoint (U i j) (U k l) := by
  by_cases e : i = k
  · subst k
    exact (f i).sep _ _ (n.resolve_left (not_not.mpr rfl))
  exact (dx _ _ e).mono (fun _ m => ((f i).sub j m).1) (fun _ m => ((f k).sub l m).1)

lemma makeNet [Fintype V] (X Y : I → Set V)
    (cx : ∀ i, C G (X i)) (cy : ∀ i, C G (Y i))
    (dx : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (dy : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (d : ∀ i j, Disjoint (X i) (Y j)) (e : ∀ i j, E G (X i) (Y j)) :
    ∃ a b L, Net G a b L := by
  unfold E at e
  choose t mt u mu adj using e
  choose a U f using fun i => tripod (cx i) (t i) (mt i)
  choose b W g using fun j => tripod (cy j) (fun i => u i j) (fun i => mu i j)
  have sep : ∀ i j k l, Disjoint (U i j) (W k l) := fun i j k l =>
    (d i k).mono (fun _ m => ((f i).sub j m).1) (fun _ m => ((g k).sub l m).1)
  refine ⟨a, b, fun i j => U i j ∪ W j i, fun i j =>
    armsLink ((f i).arm j) ((g j).arm i) (adj i j),
    Fan.distinct f dx, Fan.distinct g dy, ?_, ?_, ?_, ?_⟩
  · intro i j eq
    exact Set.disjoint_left.mp (d i j) (f i).center (eq.symm ▸ (g j).center)
  · intro k i j m
    exact m.elim (Fan.avoid f dx k i j)
      (fun t => Set.disjoint_left.mp (d k j) (f k).center ((g j).sub i t).1)
  · intro k i j m
    exact m.elim (fun t => Set.disjoint_left.mp (d i k) ((f i).sub j t).1 (g k).center)
      (Fan.avoid g dy k j i)
  · intro i j k l n
    exact Disjoint.union_left
      (Disjoint.union_right (Fan.separate f dx i j k l n) (sep i j l k))
      (Disjoint.union_right (sep k l j i).symm (Fan.separate g dy j i l k n.symm))

def slot (a : I → V) (L : I → I → Set V) (i j : I) := {a i} ∪ L i j

structure Bare (a b : I → V) (L : I → I → Set V) (P : Set V) : Prop where
  l : ∀ i, a i ∉ P
  r : ∀ i, b i ∉ P
  d : ∀ i j, Disjoint (L i j) P

lemma Bare.flip {P : Set V} (h : Bare b a (fun i j => L j i) P) : Bare a b L P :=
  ⟨h.r, h.l, fun i j => h.d j i⟩

lemma Net.bridge (g : Net G a b L) (h : Strong G 3) (i : I) :
    ∃ j p r P, i ≠ j ∧ Bare a b L P ∧ Link G (slot a L i p) P (slot a L j r) := by
  classical
  let S := Finset.univ.image b
  let R : I → Set V := fun k => {v | ∃ l, v ∈ slot a L k l}
  let O : Set V := {v | v ∉ S ∧ ∀ k, v ∉ R k}
  let D := R i ∪ O
  let A := part G D (a i)
  have center : ∀ k, a k ∈ R k := fun k => ⟨0, Or.inl rfl⟩
  have ns : ∀ k, a k ∉ S := by
    intro k t
    obtain ⟨l, _, e⟩ := Finset.mem_image.mp t
    exact g.ab _ _ e.symm
  have ai : a i ∈ D := .inl (center i)
  obtain ⟨j, n, u, hu, v, hv, e⟩ : ∃ j, i ≠ j ∧ E G A (R j) := by
    by_contra no
    obtain ⟨k, ki, _⟩ := third i i
    apply h S A (Finset.card_image_le.trans (by simp [I]))
    refine ⟨⟨_, root _ ai⟩, ⟨a k, ?_, ns _⟩, ?_, ?_⟩
    · intro t
      rcases t.1 with ⟨l, q⟩ | o
      · exact q.elim (fun eq => ki (g.ai eq)) (g.left _ _ _)
      exact o.2 k (center _)
    · intro v t m
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp m
      rcases t.1 with ⟨j, q⟩ | o
      · exact q.elim (fun eq => g.ab _ _ (Eq.symm eq)) (g.right _ _ _)
      exact o.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    intro u v tu e
    by_cases sv : v ∈ S
    · exact .inr sv
    apply Or.inl
    refine step tu ?_ e
    by_cases m : v ∈ R i
    · exact Or.inl m
    exact Or.inr ⟨sv, fun k q => no ⟨k, fun eq => m (eq.symm ▸ q), _, tu, _, q, e⟩⟩
  obtain ⟨r, hr⟩ := hv
  have bare : ∀ P ⊆ O, Bare a b L P := fun _ sub =>
    ⟨fun k m => (sub m).2 k (center k),
     fun k m => (sub m).1 (Finset.mem_image_of_mem _ (Finset.mem_univ k)),
     fun k l => Set.disjoint_left.mpr fun _ q m => (sub m).2 k ⟨l, Or.inr q⟩⟩
  rcases hu.1 with ⟨p, hp⟩ | o
  · exact ⟨j, p, r, ∅, n, bare _ (Set.empty_subset _), Or.inl ⟨rfl, _, hp, _, hr, e⟩⟩
  let P := part G O u
  have ca : C G A := component ai G
  obtain ⟨w, hw, z, hz, wz⟩ := ca.exit hu (root _ ai) (root G o)
    (fun q => q.1.2 i (center i))
  obtain ⟨p, hp⟩ := hz.1.1.resolve_right (fun m => hz.2 (step hw m wz))
  exact ⟨j, p, r, P, n, bare P (fun _ m => m.1), Or.inr
    ⟨component o _, ⟨_, hp, _, hw, wz.symm⟩, _, root _ o, _, hr, e⟩⟩


-- Five explicit bags suffice. Here J and K denote the third row and
-- second column, respectively.
variable {J K F P Q : Set V}

lemma five (ca : C G A) (cb : C G B) (cj : C G J) (cd : C G D) (ck : C G K)
    (dAB : Disjoint A B)
    (dAJ : Disjoint A J)
    (dAD : Disjoint A D)
    (dAK : Disjoint A K)
    (dBJ : Disjoint B J)
    (dBD : Disjoint B D)
    (dBK : Disjoint B K)
    (dJD : Disjoint J D)
    (dJK : Disjoint J K)
    (dDK : Disjoint D K)
    (eAB : E G A B)
    (eAJ : E G A J)
    (eAD : E G A D)
    (eAK : E G A K)
    (eBJ : E G B J)
    (eBD : E G B D)
    (eBK : E G B K)
    (eJD : E G J D)
    (eJK : E G J K)
    (eDK : E G D K) :
    HasCompleteMinor G 5 := by
  apply Model.done (X := ![A, B, J, D, K])
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ca
    · exact cb
    · exact cj
    · exact cd
    · exact ck
  · intro i j n
    fin_cases i <;> fin_cases j
    · exact (n rfl).elim
    · exact dAB
    · exact dAJ
    · exact dAD
    · exact dAK
    · exact dAB.symm
    · exact (n rfl).elim
    · exact dBJ
    · exact dBD
    · exact dBK
    · exact dAJ.symm
    · exact dBJ.symm
    · exact (n rfl).elim
    · exact dJD
    · exact dJK
    · exact dAD.symm
    · exact dBD.symm
    · exact dJD.symm
    · exact (n rfl).elim
    · exact dDK
    · exact dAK.symm
    · exact dBK.symm
    · exact dJK.symm
    · exact dDK.symm
    · exact (n rfl).elim
  · intro i j n
    fin_cases i <;> fin_cases j
    · exact (n rfl).elim
    · exact eAB
    · exact eAJ
    · exact eAD
    · exact eAK
    · exact eAB.rev
    · exact (n rfl).elim
    · exact eBJ
    · exact eBD
    · exact eBK
    · exact eAJ.rev
    · exact eBJ.rev
    · exact (n rfl).elim
    · exact eJD
    · exact eJK
    · exact eAD.rev
    · exact eBD.rev
    · exact eJD.rev
    · exact (n rfl).elim
    · exact eDK
    · exact eAK.rev
    · exact eBK.rev
    · exact eJK.rev
    · exact eDK.rev
    · exact (n rfl).elim

structure Six (G : SimpleGraph V) (A B J D K F : Set V) : Prop where
  cA : C G A
  cB : C G B
  cJ : C G J
  cD : C G D
  cK : C G K
  cF : C G F
  dAB : Disjoint A B
  dAJ : Disjoint A J
  dAD : Disjoint A D
  dAK : Disjoint A K
  dAF : Disjoint A F
  dBJ : Disjoint B J
  dBD : Disjoint B D
  dBK : Disjoint B K
  dBF : Disjoint B F
  dJD : Disjoint J D
  dJK : Disjoint J K
  dJF : Disjoint J F
  dDK : Disjoint D K
  dDF : Disjoint D F
  dKF : Disjoint K F
  eAD : E G A D
  eAF : E G A F
  eBD : E G B D
  eBK : E G B K
  eBF : E G B F
  eJD : E G J D
  eJK : E G J K
  eJF : E G J F

structure Clear (A B J D K F T : Set V) : Prop where
  dA : Disjoint A T
  dB : Disjoint B T
  dJ : Disjoint J T
  dD : Disjoint D T
  dK : Disjoint K T
  dF : Disjoint F T

lemma Clear.add (t : Clear A B J D K F T) (p : Clear A B J D K F P) :
    Clear A B J D K F (T ∪ P) :=
  ⟨Disjoint.union_right t.dA p.dA,
   Disjoint.union_right t.dB p.dB,
   Disjoint.union_right t.dJ p.dJ,
   Disjoint.union_right t.dD p.dD,
   Disjoint.union_right t.dK p.dK,
   Disjoint.union_right t.dF p.dF⟩

lemma E.lft (e : E G A B) (T : Set V) : E G (A ∪ T) B :=
  e.big Set.subset_union_left Set.Subset.rfl

lemma E.rgt (e : E G A B) (T : Set V) : E G (T ∪ A) B :=
  e.big Set.subset_union_right Set.Subset.rfl

lemma Six.meet (s : Six G A B J D K F) (t : Clear A B J D K F T)
    (ct : C G T) (ea : E G A T) (eb : E G B T) (ed : E G D T) (ek : E G K T) :
    HasCompleteMinor G 5 := by
  -- The five bags are AF, JK, B, D and the connected crossing.
  apply five (s.cA.join s.cF s.eAF) (s.cJ.join s.cK s.eJK) s.cB s.cD ct
  · exact Disjoint.union_left (Disjoint.union_right s.dAJ s.dAK)
      (Disjoint.union_right s.dJF.symm s.dKF.symm)
  · exact Disjoint.union_left s.dAB s.dBF.symm
  · exact Disjoint.union_left s.dAD s.dDF.symm
  · exact Disjoint.union_left t.dA t.dF
  · exact Disjoint.union_left s.dBJ.symm s.dBK.symm
  · exact Disjoint.union_left s.dJD s.dDK.symm
  · exact Disjoint.union_left t.dJ t.dK
  · exact s.dBD
  · exact t.dB
  · exact t.dD
  · exact (s.eJF.lft K).rev.rgt A
  · exact s.eBF.rev.rgt A
  · exact s.eAD.lft F
  · exact ea.lft F
  · exact s.eBK.rev.rgt J
  · exact s.eJD.lft K
  · exact ek.rgt J
  · exact s.eBD
  · exact eb
  · exact ed

lemma Six.split (s : Six G A B J D K F) {Y Z : Set V}
    (cy : C G Y) (cz : C G Z) (ay : A ⊆ Y) (kz : K ⊆ Z)
    (yz : Disjoint Y Z) (yb : Disjoint Y B) (yj : Disjoint Y J)
    (yd : Disjoint Y D) (yf : Disjoint Y F)
    (zb : Disjoint Z B) (zj : Disjoint Z J) (zd : Disjoint Z D) (zf : Disjoint Z F)
    (eyz : E G Y Z) (eyb : E G Y B) (ezd : E G Z D) : HasCompleteMinor G 5 := by
  -- Here the remaining row and column can be contracted together.
  apply five cy s.cB s.cD cz (s.cJ.join s.cF s.eJF)
  · exact yb
  · exact yd
  · exact yz
  · exact Disjoint.union_right yj yf
  · exact s.dBD
  · exact zb.symm
  · exact Disjoint.union_right s.dBJ s.dBF
  · exact zd.symm
  · exact Disjoint.union_right s.dJD.symm s.dDF
  · exact Disjoint.union_right zj zf
  · exact eyb
  · exact s.eAD.big ay Set.Subset.rfl
  · exact eyz
  · exact s.eAF.big ay Set.subset_union_right
  · exact s.eBD
  · exact s.eBK.big Set.Subset.rfl kz
  · exact s.eBF.big Set.Subset.rfl Set.subset_union_right
  · exact ezd.rev
  · exact s.eJD.rev.big Set.Subset.rfl Set.subset_union_left
  · exact s.eJK.rev.big kz Set.subset_union_left

lemma Link.trim (h : Link G (A ∪ T) P B) (t : Link G A T K) :
    ∃ U, Link G A U B ∧ (U = P ∨ U = T ∪ P) := by
  rcases t with ⟨rfl, _⟩ | ⟨ct, at', _⟩
  · rw [Set.union_empty] at h
    exact ⟨_, h, Or.inl rfl⟩
  rcases h with ⟨rfl, u, hu, v, hv, e⟩ | ⟨cp, ⟨u, hu, v, hv, e⟩, pb⟩
  · rcases hu with a | m
    · exact ⟨∅, Or.inl ⟨rfl, _, a, _, hv, e⟩, Or.inl rfl⟩
    exact ⟨T, Or.inr ⟨ct, at', _, m, _, hv, e⟩, Or.inr (Set.union_empty _).symm⟩
  rcases hu with a | m
  · exact ⟨P, Or.inr ⟨cp, ⟨_, a, _, hv, e⟩, pb⟩, Or.inl rfl⟩
  exact ⟨T ∪ P, Or.inr ⟨ct.join cp ⟨_, m, _, hv, e⟩,
    at'.big Set.Subset.rfl Set.subset_union_left, pb.rgt T⟩, Or.inr rfl⟩

lemma Six.bridges (s : Six G A B J D K F) (t : Link G A T K)
    (dt : Clear A B J D K F T) (dp : Clear A B J D K F P) (dq : Clear A B J D K F Q)
    (tq : Disjoint T Q) (p : Link G (A ∪ T) P B) (q : Link G (K ∪ T) Q D) :
    HasCompleteMinor G 5 := by
  obtain ⟨U, l, lu⟩ := p.trim t
  obtain ⟨W, r, rw'⟩ := q.trim t.rev
  have du : Clear A B J D K F U := by
    rcases lu with rfl | rfl
    · exact dp
    exact dt.add dp
  have dw : Clear A B J D K F W := by
    rcases rw' with rfl | rfl
    · exact dq
    exact dt.add dq
  by_cases sep : Disjoint U W
  · have sep' : Disjoint (A ∪ U) (K ∪ W) :=
      Disjoint.union_left (Disjoint.union_right s.dAK dw.dA)
        (Disjoint.union_right du.dK.symm sep)
    obtain ⟨Y, cy, sub, bound, yz, eyz⟩ : ∃ Y, C G Y ∧ A ∪ U ⊆ Y ∧ Y ⊆ (A ∪ U) ∪ T ∧
        Disjoint Y (K ∪ W) ∧ E G Y (K ∪ W) := by
      rcases rw' with hW | hW
      · subst W
        have t' := t.big (show A ⊆ A ∪ U from Set.subset_union_left)
          (show K ⊆ K ∪ Q from Set.subset_union_left)
        exact ⟨_, t'.take (l.take s.cA), Set.subset_union_left, Set.Subset.rfl,
          Disjoint.union_left sep' (Disjoint.union_right dt.dK.symm tq), t'.edge⟩
      subst W
      exact ⟨_, l.take s.cA, Set.Subset.rfl, Set.subset_union_left, sep',
        t.rev.edge.rev.big Set.subset_union_left
          (Set.union_subset_union Set.Subset.rfl Set.subset_union_left)⟩
    apply s.split cy (r.take s.cK) (Set.subset_union_left.trans sub)
      Set.subset_union_left yz
    · exact (Disjoint.union_left (Disjoint.union_left s.dAB du.dB.symm) dt.dB.symm).mono_left bound
    · exact (Disjoint.union_left (Disjoint.union_left s.dAJ du.dJ.symm) dt.dJ.symm).mono_left bound
    · exact (Disjoint.union_left (Disjoint.union_left s.dAD du.dD.symm) dt.dD.symm).mono_left bound
    · exact (Disjoint.union_left (Disjoint.union_left s.dAF du.dF.symm) dt.dF.symm).mono_left bound
    · exact Disjoint.union_left s.dBK.symm dw.dB.symm
    · exact Disjoint.union_left s.dJK.symm dw.dJ.symm
    · exact Disjoint.union_left s.dDK.symm dw.dD.symm
    · exact Disjoint.union_left s.dKF dw.dF.symm
    · exact eyz
    · exact l.edge.big sub Set.Subset.rfl
    exact r.edge
  rw [Set.not_disjoint_iff] at sep
  obtain ⟨x, hx, hy⟩ := sep
  rcases l with ⟨rfl, _⟩ | ⟨cu, au, ub⟩
  · exact (Set.notMem_empty _ hx).elim
  rcases r with ⟨rfl, _⟩ | ⟨cw, kw, wd⟩
  · exact (Set.notMem_empty _ hy).elim
  exact s.meet (du.add dw) (cu.glue cw hx hy)
    (au.big Set.Subset.rfl Set.subset_union_left)
    (ub.rev.big Set.Subset.rfl Set.subset_union_left)
    (wd.rev.big Set.Subset.rfl Set.subset_union_right)
    (kw.big Set.Subset.rfl Set.subset_union_right)

-- Give the d-column all three interiors, and the e-column the l-e
-- interior. The remaining interiors except i-e go to their rows.
lemma Net.blocks (g : Net G a b L) {i j l d e f : I}
    (ij : i ≠ j) (li : l ≠ i) (lj : l ≠ j) (de : d ≠ e) (fd : f ≠ d) (fe : f ≠ e) :
    Six G ({a i} ∪ L i f)
      ({a j} ∪ L j e ∪ L j f)
      ({a l} ∪ L l f)
      ({b d} ∪ L i d ∪ L j d ∪ L l d)
      ({b e} ∪ L l e)
      ({b f}) := by
  constructor
  · exact ((g.path i f).take (one G (a i)))
  · exact ((g.path j f).big (show {a j} ⊆ ({a j} ∪ L j e) from Set.subset_union_left) Set.Subset.rfl |>.take
        ((g.path j e).take (one G (a j))))
  · exact ((g.path l f).take (one G (a l)))
  · exact ((g.path l d).rev.big (show {b d} ⊆ ({b d} ∪ L i d ∪ L j d) from (Set.Subset.trans Set.subset_union_left Set.subset_union_left)) Set.Subset.rfl |>.take
        ((g.path j d).rev.big (show {b d} ⊆ ({b d} ∪ L i d) from Set.subset_union_left) Set.Subset.rfl |>.take
          ((g.path i d).rev.take (one G (b d)))))
  · exact ((g.path l e).rev.take (one G (b e)))
  · exact (one G (b f))
  · exact (Disjoint.union_left
        (Disjoint.union_right
          (Disjoint.union_right
            (Set.disjoint_singleton.mpr (g.ai.ne ij))
            (Set.disjoint_singleton_left.mpr (g.left i j e)))
          (Set.disjoint_singleton_left.mpr (g.left i j f)))
        (Disjoint.union_right
          (Disjoint.union_right
            (Set.disjoint_singleton_right.mpr (g.left j i f))
            (g.apart i f j e (Or.inl ij)))
          (g.apart i f j f (Or.inl ij))))
  · exact (Disjoint.union_left
        (Disjoint.union_right
          (Set.disjoint_singleton.mpr (g.ai.ne li.symm))
          (Set.disjoint_singleton_left.mpr (g.left i l f)))
        (Disjoint.union_right
          (Set.disjoint_singleton_right.mpr (g.left l i f))
          (g.apart i f l f (Or.inl li.symm))))
  · exact (Disjoint.union_left
        (Disjoint.union_right
          (Disjoint.union_right
            (Disjoint.union_right
              (Set.disjoint_singleton.mpr (g.ab i d))
              (Set.disjoint_singleton_left.mpr (g.left i i d)))
            (Set.disjoint_singleton_left.mpr (g.left i j d)))
          (Set.disjoint_singleton_left.mpr (g.left i l d)))
        (Disjoint.union_right
          (Disjoint.union_right
            (Disjoint.union_right
              (Set.disjoint_singleton_right.mpr (g.right d i f))
              (g.apart i f i d (Or.inr fd)))
            (g.apart i f j d (Or.inl ij)))
          (g.apart i f l d (Or.inl li.symm))))
  · exact (Disjoint.union_left
        (Disjoint.union_right
          (Set.disjoint_singleton.mpr (g.ab i e))
          (Set.disjoint_singleton_left.mpr (g.left i l e)))
        (Disjoint.union_right
          (Set.disjoint_singleton_right.mpr (g.right e i f))
          (g.apart i f l e (Or.inl li.symm))))
  · exact (Disjoint.union_left (Set.disjoint_singleton.mpr (g.ab i f)) (Set.disjoint_singleton_right.mpr (g.right f i f)))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_right
            (Set.disjoint_singleton.mpr (g.ai.ne lj.symm))
            (Set.disjoint_singleton_left.mpr (g.left j l f)))
          (Disjoint.union_right
            (Set.disjoint_singleton_right.mpr (g.left l j e))
            (g.apart j e l f (Or.inl lj.symm))))
        (Disjoint.union_right
          (Set.disjoint_singleton_right.mpr (g.left l j f))
          (g.apart j f l f (Or.inl lj.symm))))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_right
            (Disjoint.union_right
              (Disjoint.union_right
                (Set.disjoint_singleton.mpr (g.ab j d))
                (Set.disjoint_singleton_left.mpr (g.left j i d)))
              (Set.disjoint_singleton_left.mpr (g.left j j d)))
            (Set.disjoint_singleton_left.mpr (g.left j l d)))
          (Disjoint.union_right
            (Disjoint.union_right
              (Disjoint.union_right
                (Set.disjoint_singleton_right.mpr (g.right d j e))
                (g.apart j e i d (Or.inl ij.symm)))
              (g.apart j e j d (Or.inr de.symm)))
            (g.apart j e l d (Or.inl lj.symm))))
        (Disjoint.union_right
          (Disjoint.union_right
            (Disjoint.union_right
              (Set.disjoint_singleton_right.mpr (g.right d j f))
              (g.apart j f i d (Or.inl ij.symm)))
            (g.apart j f j d (Or.inr fd)))
          (g.apart j f l d (Or.inl lj.symm))))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_right
            (Set.disjoint_singleton.mpr (g.ab j e))
            (Set.disjoint_singleton_left.mpr (g.left j l e)))
          (Disjoint.union_right
            (Set.disjoint_singleton_right.mpr (g.right e j e))
            (g.apart j e l e (Or.inl lj.symm))))
        (Disjoint.union_right
          (Set.disjoint_singleton_right.mpr (g.right e j f))
          (g.apart j f l e (Or.inl lj.symm))))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Set.disjoint_singleton.mpr (g.ab j f))
          (Set.disjoint_singleton_right.mpr (g.right f j e)))
        (Set.disjoint_singleton_right.mpr (g.right f j f)))
  · exact (Disjoint.union_left
        (Disjoint.union_right
          (Disjoint.union_right
            (Disjoint.union_right
              (Set.disjoint_singleton.mpr (g.ab l d))
              (Set.disjoint_singleton_left.mpr (g.left l i d)))
            (Set.disjoint_singleton_left.mpr (g.left l j d)))
          (Set.disjoint_singleton_left.mpr (g.left l l d)))
        (Disjoint.union_right
          (Disjoint.union_right
            (Disjoint.union_right
              (Set.disjoint_singleton_right.mpr (g.right d l f))
              (g.apart l f i d (Or.inl li)))
            (g.apart l f j d (Or.inl lj)))
          (g.apart l f l d (Or.inr fd))))
  · exact (Disjoint.union_left
        (Disjoint.union_right
          (Set.disjoint_singleton.mpr (g.ab l e))
          (Set.disjoint_singleton_left.mpr (g.left l l e)))
        (Disjoint.union_right
          (Set.disjoint_singleton_right.mpr (g.right e l f))
          (g.apart l f l e (Or.inr fe))))
  · exact (Disjoint.union_left (Set.disjoint_singleton.mpr (g.ab l f)) (Set.disjoint_singleton_right.mpr (g.right f l f)))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left
            (Disjoint.union_right
              (Set.disjoint_singleton.mpr (g.bi.ne de))
              (Set.disjoint_singleton_left.mpr (g.right d l e)))
            (Disjoint.union_right
              (Set.disjoint_singleton_right.mpr (g.right e i d))
              (g.apart i d l e (Or.inl li.symm))))
          (Disjoint.union_right
            (Set.disjoint_singleton_right.mpr (g.right e j d))
            (g.apart j d l e (Or.inl lj.symm))))
        (Disjoint.union_right
          (Set.disjoint_singleton_right.mpr (g.right e l d))
          (g.apart l d l e (Or.inr de))))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left
            (Set.disjoint_singleton.mpr (g.bi.ne fd.symm))
            (Set.disjoint_singleton_right.mpr (g.right f i d)))
          (Set.disjoint_singleton_right.mpr (g.right f j d)))
        (Set.disjoint_singleton_right.mpr (g.right f l d)))
  · exact (Disjoint.union_left
        (Set.disjoint_singleton.mpr (g.bi.ne fe.symm))
        (Set.disjoint_singleton_right.mpr (g.right f l e)))
  · exact (g.path i d).rev.edge.rev.big (fun _ h => Or.inl (h)) (fun _ h => h.elim (fun h => Or.inl
          (Or.inl (Or.inl (h)))) (fun h => Or.inl (Or.inl (Or.inr h))))
  · exact (g.path i f).edge.big (fun _ h => h.elim (fun h => Or.inl (h)) (fun h => Or.inr h)) (fun _ h => h)
  · exact (g.path j d).rev.edge.rev.big (fun _ h => Or.inl (Or.inl (h))) (fun _ h => h.elim
        (fun h => Or.inl (Or.inl (Or.inl (h)))) (fun h => Or.inl (Or.inr h)))
  · exact (g.path j e).edge.big (fun _ h => h.elim (fun h => Or.inl (Or.inl (h))) (fun h => Or.inl
          (Or.inr h))) (fun _ h => Or.inl (h))
  · exact (g.path j f).edge.big (fun _ h => h.elim (fun h => Or.inl (Or.inl (h))) (fun h => Or.inr h)) (fun _ h => h)
  · exact (g.path l d).rev.edge.rev.big (fun _ h => Or.inl (h)) (fun _ h => h.elim (fun h => Or.inl
          (Or.inl (Or.inl (h)))) (fun h => Or.inr h))
  · exact (g.path l e).rev.edge.rev.big (fun _ h => Or.inl (h)) (fun _ h => h.elim (fun h => Or.inl (h)) (fun h => Or.inr h))
  · exact (g.path l f).edge.big (fun _ h => h.elim (fun h => Or.inl (h)) (fun h => Or.inr h)) (fun _ h => h)

lemma Net.middle (g : Net G a b L) {i j l d e f : I}
    (ij : i ≠ j) (li : l ≠ i) (_lj : l ≠ j) (de : d ≠ e) (_fd : f ≠ d) (fe : f ≠ e) :
    Clear ({a i} ∪ L i f)
      ({a j} ∪ L j e ∪ L j f)
      ({a l} ∪ L l f)
      ({b d} ∪ L i d ∪ L j d ∪ L l d)
      ({b e} ∪ L l e)
      ({b f}) (L i e) := by
  constructor
  · exact (Disjoint.union_left (Set.disjoint_singleton_left.mpr (g.left i i e)) (g.apart i f i e (Or.inr fe)))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Set.disjoint_singleton_left.mpr (g.left j i e))
          (g.apart j e i e (Or.inl ij.symm)))
        (g.apart j f i e (Or.inl ij.symm)))
  · exact (Disjoint.union_left (Set.disjoint_singleton_left.mpr (g.left l i e)) (g.apart l f i e (Or.inl li)))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left
            (Set.disjoint_singleton_left.mpr (g.right d i e))
            (g.apart i d i e (Or.inr de)))
          (g.apart j d i e (Or.inl ij.symm)))
        (g.apart l d i e (Or.inl li)))
  · exact (Disjoint.union_left (Set.disjoint_singleton_left.mpr (g.right e i e)) (g.apart l e i e (Or.inl li)))
  · exact (Set.disjoint_singleton_left.mpr (g.right f i e))

lemma Bare.clear (h : Bare a b L P) (i j l d e f : I) :
    Clear ({a i} ∪ L i f)
      ({a j} ∪ L j e ∪ L j f)
      ({a l} ∪ L l f)
      ({b d} ∪ L i d ∪ L j d ∪ L l d)
      ({b e} ∪ L l e)
      ({b f}) P := by
  constructor
  · exact (Disjoint.union_left (Set.disjoint_singleton_left.mpr (h.l i)) (h.d i f))
  · exact (Disjoint.union_left (Disjoint.union_left (Set.disjoint_singleton_left.mpr (h.l j)) (h.d j e)) (h.d j f))
  · exact (Disjoint.union_left (Set.disjoint_singleton_left.mpr (h.l l)) (h.d l f))
  · exact (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left
            (Set.disjoint_singleton_left.mpr (h.r d)) (h.d i d)) (h.d j d)) (h.d l d))
  · exact (Disjoint.union_left (Set.disjoint_singleton_left.mpr (h.r e)) (h.d l e))
  · exact (Set.disjoint_singleton_left.mpr (h.r f))

lemma Net.assemble (g : Net G a b L) {i j l d e f : I}
    (ij : i ≠ j) (li : l ≠ i) (lj : l ≠ j) (de : d ≠ e) (fd : f ≠ d) (fe : f ≠ e)
    {p r u w : I} (dp : d ≠ p) (dr : d ≠ r) (wj : w ≠ j)
    (hp : Bare a b L P) (hq : Bare a b L Q)
    (row : Link G (slot a L i p) P (slot a L j r))
    (col : Link G (slot b (fun x y => L y x) d u) Q (slot b (fun x y => L y x) e w)) :
    HasCompleteMinor G 5 := by
  apply (g.blocks ij li lj de fd fe).bridges
    ((g.path i e).big Set.subset_union_left Set.subset_union_left)
    (g.middle ij li lj de fd fe) (hp.clear i j l d e f) (hq.clear i j l d e f) (hq.d i e)
  · apply row.big
    · intro z hz
      rcases hz with a' | m
      · exact Or.inl (Or.inl a')
      rcases three de fd fe p with h | h | h
      · exact (dp h.symm).elim
      · exact Or.inr (h ▸ m)
      exact Or.inl (Or.inr (h ▸ m))
    intro z hz
    rcases hz with a' | m
    · exact Or.inl (Or.inl a')
    rcases three de fd fe r with h | h | h
    · exact (dr h.symm).elim
    · exact Or.inl (Or.inr (h ▸ m))
    exact Or.inr (h ▸ m)
  apply col.rev.big
  · intro z hz
    rcases hz with b' | m
    · exact Or.inl (Or.inl b')
    rcases three ij li lj w with h | h | h
    · exact Or.inr (h ▸ m)
    · exact (wj h).elim
    exact Or.inl (Or.inr (h ▸ m))
  intro z hz
  rcases hz with b' | m
  · exact Or.inl (Or.inl (Or.inl b'))
  rcases three ij li lj u with h | h | h
  · exact Or.inl (Or.inl (Or.inr (h ▸ m)))
  · exact Or.inl (Or.inr (h ▸ m))
  exact Or.inr (h ▸ m)

lemma Net.complete (g : Net G a b L) (h : Strong G 3) : HasCompleteMinor G 5 := by
  obtain ⟨j, p, r, P, ij, hp, row⟩ := g.bridge h 0
  obtain ⟨l, li, lj⟩ := third 0 j
  -- Choose a column avoided by both ends of the first bridge.
  obtain ⟨d, dp, dr⟩ := third p r
  obtain ⟨e, u, w, Q, de, hq, col⟩ := g.flip.bridge h d
  obtain ⟨f, fd, fe⟩ := third d e
  by_cases wj : w = j
  · have wi : w ≠ 0 := fun eq => ij (eq.symm.trans wj)
    exact g.assemble ij.symm lj li de fd fe dr dp wi hp (Bare.flip hq) row.rev col
  exact g.assemble ij li lj de fd fe dp dr wj hp (Bare.flip hq) row col

end Wagner

open Wagner in
theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ hn hm _ hd h3 hk hmodel
  have h : Strong G 3 := four hn hm hd
    (fun S _ le side => side.cross (fun A B => h3 S A B le))
    (fun S _ le cl side => side.cross (fun A B => hk S A B le cl))
  obtain ⟨X, Y, cx, cy, dx, dy, d, e⟩ := hmodel
  obtain ⟨a, b, L, g⟩ := makeNet (G := G) X Y (fun i => ofConn (cx i).2)
    (fun i => ofConn (cy i).2) dx dy d e
  exact hn (g.complete h)
