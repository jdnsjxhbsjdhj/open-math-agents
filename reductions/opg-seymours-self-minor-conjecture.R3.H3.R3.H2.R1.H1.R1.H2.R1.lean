import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1

-- Reduction opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1.R1.H2.R1 of step opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1.R1.H2
-- Credit: @tjark

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1_H2_R1

/-!
# Finite cuts and chains through the vertices of infinite degree

If some finite deletion exposes infinitely many components containing a
vertex of infinite degree, a single attachment set recurs infinitely often.
Otherwise choose successive finite connected bags inside nested components
still containing infinitely many such vertices. Arbitrarily late bags with
unbounded contacts would give a countable clique minor by grouping intervals.
After removing a finite prefix each bag has only bounded contacts, leaving
infinitely many neighbors of its marked vertex outside the entire chain.
-/
open SimpleGraph Set
open OMA.S_opg_seymours_self_minor_conjecture

variable {V : Type} {G : SimpleGraph V} {X Y : Set V}

/-- Connected subsets cannot cross a closed cut. -/
lemma trapped (hc : (G.induce X).Connected) (h : (X ∩ Y).Nonempty)
    (step : ∀ a ∈ X, a ∈ Y → ∀ b ∈ X, G.Adj a b → b ∈ Y) : X ⊆ Y := by
  obtain ⟨u,hu,hy⟩ := h
  have move {a b : X} (p : (G.induce X).Walk a b) (ha : a.val ∈ Y) : b.val ∈ Y := by
    induction p with
    | nil => exact ha
    | @cons a b c e p ih => exact ih (step _ a.property ha _ b.property e)
  intro v hv
  obtain ⟨p⟩ := hc.preconnected (⟨u,hu⟩ : X) ⟨v,hv⟩
  exact move p hy

lemma component (G : SimpleGraph V) (x : V) (hx : x ∈ X) :
    ∃ Y ⊆ X, x ∈ Y ∧ (G.induce Y).Connected ∧
      ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y := by
  let C := (G.induce X).connectedComponentMk ⟨x,hx⟩
  let Y : Set V := Subtype.val '' C.supp
  refine ⟨Y, ?_, ⟨⟨x,hx⟩,ConnectedComponent.connectedComponentMk_mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · let f : C.toSimpleGraph →g G.induce Y :=
      ⟨fun v => ⟨v.val.val, v.val, v.property, rfl⟩, fun h => h⟩
    exact C.connected_toSimpleGraph.map f (by rintro ⟨_,v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩)
  · rintro _ ⟨v,hv,rfl⟩ b hb e
    exact ⟨⟨b,hb⟩,(C.mem_supp_congr_adj (show (G.induce X).Adj v ⟨b,hb⟩ from e)).mp hv,rfl⟩

lemma hull (hc : (G.induce X).Connected) (F : Set V) (hF : F.Finite) (sub : F ⊆ X) :
    ∃ B ⊆ X, B.Finite ∧ F ⊆ B ∧ (G.induce B).Connected := by
  obtain ⟨z⟩ := hc.nonempty
  suffices ∃ B ⊆ X, B.Finite ∧ F ⊆ B ∧ (G.induce B).Connected ∧ z.val ∈ B by
    obtain ⟨B,hB,f,t,c,_⟩ := this
    exact ⟨B,hB,f,t,c⟩
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨{z.val}, singleton_subset_iff.mpr z.property, finite_singleton _,
      empty_subset _, Connected.of_subsingleton, rfl⟩
  | @insert a F _ _ ih =>
    obtain ⟨ha,hsub⟩ := insert_subset_iff.mp sub
    obtain ⟨B,b,f,t,c,hz⟩ := ih hsub
    obtain ⟨p⟩ := hc.preconnected z ⟨a,ha⟩
    let T := {v | v ∈ p.support}
    let P : Set V := Subtype.val '' T
    let φ : ((G.induce X).induce T) →g G.induce P :=
      ⟨fun x => ⟨x.val.val,x.val,x.property,rfl⟩,fun e => e⟩
    have cp : (G.induce P).Connected :=
      p.connected_induce_support.map φ (by rintro ⟨_,v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩)
    have hP : P ⊆ X := by rintro _ ⟨v,_,rfl⟩; exact v.property
    refine ⟨B ∪ P,union_subset b hP,f.union ((List.finite_toSet p.support).image Subtype.val),
      insert_subset_iff.mpr ⟨Or.inr ⟨_,p.end_mem_support,rfl⟩,t.trans subset_union_left⟩,
      induce_union_connected c.preconnected cp.preconnected ⟨_,hz,z,p.start_mem_support,rfl⟩,
      Or.inl hz⟩

/-- Continue through a component that still contains infinitely many marked vertices. -/
lemma follow (G : SimpleGraph V) (D : Set V) (hd : D.Infinite) (con : G.Connected)
    (few : ∀ F : Set V, F.Finite →
      {Y : Set V | Disjoint Y F ∧ (G.induce Y).Connected ∧ (Y ∩ D).Nonempty ∧
        ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ F}.Finite) :
    ∃ B : ℕ → Set V, (∀ i, (B i).Finite ∧ (G.induce (B i)).Connected ∧ (B i ∩ D).Nonempty) ∧
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, ∃ x ∈ B i, ∃ y ∈ B (i+1), G.Adj x y := by
  classical
  let L := {T : Set V | (T ∩ D).Infinite ∧ (G.induce T).Connected ∧
    ∃ F : Set V, F.Finite ∧ Disjoint T F ∧ ∀ x ∈ T, ∀ y, G.Adj x y → y ∉ T → y ∈ F}
  have large {T : Set V} (ht : T ∈ L) {B : Set V} (b : B.Finite) :
      ∃ U ∈ L, U ⊆ T \ B ∧ ∀ x ∈ U, ∀ y ∈ T \ B, G.Adj x y → y ∈ U := by
    obtain ⟨inf,_,F,f,dis,out⟩ := ht
    let P := {Y : Set V | Disjoint Y (F ∪ B) ∧ (G.induce Y).Connected ∧ (Y ∩ D).Nonempty ∧
        ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ F ∪ B}
    let Q := {Y ∈ P | Y ⊆ T \ B}
    have fin : Q.Finite := (few _ (f.union b)).subset fun _ h => h.1
    have cover : (T ∩ D) \ B ⊆ ⋃ Y ∈ Q, Y ∩ D := by
      rintro x ⟨⟨xt,xd⟩,xn⟩
      obtain ⟨Y,s,m,c,t⟩ := component G x (show x ∈ T \ B from ⟨xt,xn⟩)
      refine mem_biUnion (show Y ∈ Q from ⟨⟨?_,c,⟨x,m,xd⟩,?_⟩,s⟩) ⟨m,xd⟩
      · apply Set.disjoint_left.mpr
        rintro a ha (hf|hb)
        · exact Set.disjoint_left.mp dis (s ha).1 hf
        · exact (s ha).2 hb
      · intro a ha y e ny
        by_cases hy : y ∈ B
        · exact Or.inr hy
        exact Or.inl (out a (s ha).1 y e (fun h => ny (t a ha y ⟨h,hy⟩ e)))
    have ex : ∃ U ∈ Q, (U ∩ D).Infinite := by
      by_contra! h
      exact (inf.sdiff b) ((fin.biUnion h).subset cover)
    obtain ⟨U,⟨⟨d,c,_,e⟩,s⟩,i⟩ := ex
    refine ⟨U,⟨i,c,F ∪ B,f.union b,d,e⟩,s,?_⟩
    intro x hx y hy a
    by_contra ny
    rcases e _ hx _ a ny with h|h
    · exact Set.disjoint_left.mp dis hy.1 h
    · exact hy.2 h
  let S := {q : Set V × V // q.1 ∈ L ∧ q.2 ∈ q.1}
  have step (q : S) : ∃ (B : Set V) (p : S), B.Finite ∧ (G.induce B).Connected ∧
      (B ∩ D).Nonempty ∧ q.val.2 ∈ B ∧ B ⊆ q.val.1 ∧ p.val.1 ⊆ q.val.1 \ B ∧
      ∃ x ∈ B, G.Adj x p.val.2 := by
    obtain ⟨T,ht⟩ := q
    obtain ⟨v,hv,dv⟩ := ht.1.1.nonempty
    obtain ⟨B,s,b,m,c⟩ := hull ht.1.2.1 {T.2,v} (finite_singleton v |>.insert _)
      (insert_subset_iff.mpr ⟨ht.2,singleton_subset_iff.mpr hv⟩)
    have z := m (mem_insert _ _)
    obtain ⟨U,hu,u,t⟩ := large ht.1 b
    have link : ∃ x ∈ B, ∃ y ∈ U, G.Adj x y := by
      by_contra! no
      obtain ⟨y,hy,_⟩ := hu.1.nonempty
      have incl : T.1 ⊆ U := by
        apply trapped ht.1.2.1 ⟨y,(u hy).1,hy⟩
        intro a _ ha w hw e
        exact t a ha w ⟨hw,fun h => no w h a ha e.symm⟩ e
      exact (u (incl ht.2)).2 z
    obtain ⟨x,hx,y,hy,e⟩ := link
    exact ⟨B,⟨(U,y),hu,hy⟩,b,c,⟨v,m (by simp),dv⟩,z,s,u,x,hx,e⟩
  choose B p hp using step
  obtain ⟨a⟩ := con.nonempty
  have full : (G.induce univ).Connected :=
    con.map (⟨fun x => ⟨x,mem_univ _⟩, fun h => h⟩ : G →g G.induce univ)
      (fun x => ⟨x.val,Subtype.ext rfl⟩)
  let start : S := ⟨(univ,a),⟨by simpa using hd,full,∅,finite_empty,disjoint_empty _,
    fun _ _ _ _ h => (h trivial).elim⟩,mem_univ _⟩
  let run (n : ℕ) := p^[n] start
  have eq (n : ℕ) : run (n+1) = p (run n) := Function.iterate_succ_apply' _ _ _
  have sub (n : ℕ) : (run (n+1)).val.1 ⊆ (run n).val.1 \ B (run n) := by
    rw [eq]; exact (hp _).2.2.2.2.2.1
  have dec : Antitone (fun n => (run n).val.1) :=
    antitone_nat_of_succ_le fun i => (sub i).trans sdiff_subset
  have sep {i j : ℕ} (h : i < j) : Disjoint (B (run i)) (B (run j)) :=
    Set.disjoint_left.mpr fun _ hi hj => (sub i (dec h ((hp (run j)).2.2.2.2.1 hj))).2 hi
  refine ⟨fun i => B (run i),fun i => ⟨(hp _).1,(hp _).2.1,(hp _).2.2.1⟩,
    fun _ _ h => h.lt_or_gt.elim sep (fun k => (sep k).symm),fun i => ?_⟩
  obtain ⟨x,hx,e⟩ := (hp (run i)).2.2.2.2.2.2
  dsimp only
  rw [eq]
  exact ⟨x,hx,_,(hp _).2.2.2.1,e⟩

lemma connected_range (B : ℕ → Set V) (c : ∀ i, (G.induce (B i)).Connected)
    (link : ∀ i, ∃ x ∈ B i, ∃ y ∈ B (i+1), G.Adj x y)
    (l r : ℕ) (h : l < r) : (G.induce (⋃ i ∈ Ico l r, B i)).Connected := by
  change l+1 ≤ r at h
  induction r, h using Nat.le_induction with
  | base =>
    have b : (⋃ i ∈ Ico l (l+1), B i) = B l := by
      ext z
      simp only [mem_iUnion,mem_Ico]
      constructor
      · rintro ⟨i,⟨a,d⟩,m⟩
        exact (show i = l by omega) ▸ m
      exact fun m => ⟨l,⟨le_rfl,by omega⟩,m⟩
    rw [b]
    exact c l
  | succ r hr ih =>
    obtain ⟨x,hx,y,hy,e⟩ := link (r-1)
    rw [show r-1+1=r by omega] at hy
    have eq : (⋃ i ∈ Ico l (r+1), B i) = (⋃ i ∈ Ico l r, B i) ∪ B r := by
      ext z
      simp only [mem_iUnion,mem_Ico,mem_union]
      constructor
      · rintro ⟨i,⟨a,b⟩,m⟩
        by_cases k : i = r
        · exact Or.inr (k ▸ m)
        exact Or.inl ⟨i,⟨a,by omega⟩,m⟩
      · rintro (⟨i,⟨a,b⟩,m⟩|m)
        · exact ⟨i,⟨a,by omega⟩,m⟩
        exact ⟨r,⟨by omega,by omega⟩,m⟩
    rw [eq]
    exact connected_induce_union ih.preconnected (c r).preconnected
      (mem_biUnion (show r-1 ∈ Ico l r from ⟨by omega,by omega⟩) hx) hy e

-- Credit: @Ethant35, generalized here from ray vertices to connected bags.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-seymours-self-minor-conjecture.R2.H2.R1.H2.lean#L92-L139 (via LTS Wiki)
lemma bounded_contacts (B : ℕ → Set V) (c : ∀ i, (G.induce (B i)).Connected)
    (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (link : ∀ i, ∃ x ∈ B i, ∃ y ∈ B (i+1), G.Adj x y)
    (noK : ¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) :
    ∃ N : ℕ, ∀ i ≥ N, ∃ n : ℕ, ∀ j ≥ n, ¬∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := by
  classical
  let E (i j : ℕ) := ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y
  change ∃ N, ∀ i ≥ N, ∃ n, ∀ j ≥ n, ¬E i j
  by_contra! high
  apply noK
  let I (p : ℕ × ℕ) := Set.Ico p.1 p.2
  let P (p : ℕ × ℕ) := ∃ a ∈ I p, ∀ n : ℕ, ∃ b ≥ n, E a b
  let R (p q : ℕ × ℕ) := p.2 ≤ q.1 ∧ ∃ a ∈ I p, ∃ b ∈ I q, E a b
  have extend (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, P p) :
      ∃ q, P q ∧ ∀ p ∈ s, R p q := by
    let l := s.sup Prod.snd
    obtain ⟨x,hx,h⟩ := high l
    have hit : ∀ p ∈ s, ∃ b ≥ l, ∃ a ∈ I p, E a b := by
      intro p hp
      obtain ⟨a,ha,far⟩ := hs p hp
      obtain ⟨b,hb,e⟩ := far l
      exact ⟨b,hb,a,ha,e⟩
    choose! b hb reach using hit
    refine ⟨(l,max x (s.sup b)+1),⟨x,⟨hx,Nat.lt_succ_of_le (le_max_left _ _)⟩,h⟩,?_⟩
    intro p hp
    obtain ⟨a,ha,e⟩ := reach p hp
    exact ⟨Finset.le_sup hp,a,ha,b p,⟨hb p hp,Nat.lt_succ_of_le
      ((Finset.le_sup hp).trans (le_max_right _ _))⟩,e⟩
  obtain ⟨p,hp,rel⟩ := exists_seq_of_forall_finset_exists P R extend
  let C (n : ℕ) := ⋃ i ∈ I (p n), B i
  have sep {i j : ℕ} (lt : i < j) : Disjoint (C i) (C j) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a,ha,xa⟩ := mem_iUnion₂.mp hx
    obtain ⟨b,hb,xb⟩ := mem_iUnion₂.mp hy
    exact Set.disjoint_left.mp (dis (ha.2.trans_le ((rel i j lt).1.trans hb.1)).ne) xa xb
  have across {i j : ℕ} (lt : i < j) : ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y := by
    obtain ⟨a,ha,b,hb,x,hx,y,hy,e⟩ := (rel i j lt).2
    exact ⟨x,mem_biUnion ha hx,y,mem_biUnion hb hy,e⟩
  refine ⟨C,?_,fun _ _ h => h.lt_or_gt.elim sep (fun k => (sep k).symm),?_⟩
  · intro i
    obtain ⟨a,ha,_⟩ := hp i
    obtain ⟨x⟩ := (c a).nonempty
    exact ⟨connected_range B c link _ _ (ha.1.trans_lt ha.2),x,mem_biUnion ha x.property⟩
  · intro i j ne
    rcases ne.lt_or_gt with h|h
    · exact across h
    obtain ⟨x,hx,y,hy,e⟩ := across h
    exact ⟨y,hy,x,hx,e.symm⟩

/-- Infinitely many infinite components attached at the very same finite set. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ C : ℕ → Set V,
      (∀ i, (C i).Infinite ∧ ∃ x ∈ C i, (∀ y ∈ C i, y ≠ x → G.Adj x y) ∧
        ∀ y ∈ C i, ∀ z ∈ C i, y ≠ x → z ≠ x → ¬G.Adj y z) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬G.Adj x y)) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    (∀ X : Set V, X.Infinite → ((fun x => G.neighborSet x \ X) '' X).Finite →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) →
    (∀ r : ℕ ↪ V, (∀ i, G.Adj (r i) (r (i+1))) →
      (∀ i j, i+1 < j → ¬G.Adj (r i) (r j)) →
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ x : ℕ ↪ V, ∀ n, x n ∉ Set.range r ∧
        G.Adj (r (p n)) (x n) ∧ ∀ j > p n, ¬G.Adj (r j) (x n)) →
    (∃ F : Set V, F.Finite ∧ ∃ P : Set (Set V), P.Infinite ∧
      (∀ X ∈ P, X.Infinite ∧ (G.induce X).Connected ∧
        (∃ x ∈ X, (G.neighborSet x).Infinite) ∧ {y | y ∉ X ∧ ∃ x ∈ X, G.Adj x y} = F) ∧
      ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- A chain of finite connected bags with bounded contacts along the chain
and a vertex in each bag having infinitely many neighbors off the chain. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ C : ℕ → Set V,
      (∀ i, (C i).Infinite ∧ ∃ x ∈ C i, (∀ y ∈ C i, y ≠ x → G.Adj x y) ∧
        ∀ y ∈ C i, ∀ z ∈ C i, y ≠ x → z ≠ x → ¬G.Adj y z) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, ¬G.Adj x y)) →
    (¬∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i≠j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      (∃ i j, G.Adj (r i) (r j) ∧ ¬G.Adj (r (i+1)) (r (j+1))) ∨
      (∃ i x, x ∉ Set.range r ∧ G.Adj (r (i+1)) x ∧ ¬G.Adj (r (i+2)) x)) →
    (∀ X : Set V, X.Infinite → ((fun x => G.neighborSet x \ X) '' X).Finite →
      ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a n, r (a,n) ∈ X ∧ G.Adj (r (a,n)) (r (a,n+1))) →
    (∀ r : ℕ ↪ V, (∀ i, G.Adj (r i) (r (i+1))) →
      (∀ i j, i+1 < j → ¬G.Adj (r i) (r j)) →
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ x : ℕ ↪ V, ∀ n, x n ∉ Set.range r ∧
        G.Adj (r (p n)) (x n) ∧ ∀ j > p n, ¬G.Adj (r j) (x n)) →
    (∃ B : ℕ → Set V, (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, ∃ x ∈ B i, ∃ y ∈ B (i+1), G.Adj x y) ∧
      ∀ i, (B i).Finite ∧ (G.induce (B i)).Connected ∧
        (∃ n : ℕ, ∀ j ≥ n, ¬∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) ∧
        ∃ x ∈ B i, (G.neighborSet x \ ⋃ j, B j).Infinite) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1.H2 := by
  classical
  intro fan chain V _ _ G con stars noK shift pack comb
  let D := {x | (G.neighborSet x).Infinite}
  have hd : D.Infinite := by
    obtain ⟨C,h,d,_⟩ := stars
    choose x m e using fun i => (h i).2
    have inj : Function.Injective x := fun i j eq => by
      by_contra ne
      exact Set.disjoint_left.mp (d ne) (m i) (eq.symm ▸ m j)
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    exact ((h i).1.sdiff (finite_singleton (x i))).mono fun y hy => (e i).1 y hy.1 hy.2
  let pieces (F : Set V) := {Y : Set V | Disjoint Y F ∧ (G.induce Y).Connected ∧
    (Y ∩ D).Nonempty ∧ ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ F}
  by_cases small : ∀ F : Set V, F.Finite → (pieces F).Finite
  · obtain ⟨B,h,d,e⟩ := follow G D hd con small
    obtain ⟨N,t⟩ := bounded_contacts B (fun i => (h i).2.1) d e noK
    apply chain V G con stars noK shift pack comb
    refine ⟨fun i => B (N+i),fun i j ne => d (by omega : N+i ≠ N+j),
      fun i => e (N+i),fun i => ?_⟩
    obtain ⟨n,hn⟩ := t (N+i) (by omega)
    obtain ⟨x,hx,dx⟩ := (h (N+i)).2.2
    refine ⟨(h _).1,(h _).2.1,⟨n,fun j hj => hn (N+j) (by omega)⟩,x,hx,?_⟩
    have f : (⋃ j ∈ Iio n, B j).Finite := (finite_Iio n).biUnion fun j _ => (h j).1
    apply (Set.Infinite.sdiff dx f).mono
    rintro y ⟨a,b⟩
    refine ⟨a,?_⟩
    intro hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    by_cases k : N+j < n
    · exact b (mem_biUnion (show N+j ∈ Iio n from k) hj)
    exact hn _ (le_of_not_gt k) ⟨x,hx,y,hj,a⟩
  · push Not at small
    obtain ⟨F,f,i⟩ := small
    let bd (X : Set V) := {y | y ∉ X ∧ ∃ x ∈ X, G.Adj x y}
    have fin : (bd '' pieces F).Finite := by
      apply f.finite_subsets.subset
      rintro _ ⟨X,hx,rfl⟩ y ⟨ny,x,m,a⟩
      exact hx.2.2.2 x m y a ny
    have many : ∃ K ∈ bd '' pieces F, (pieces F ∩ bd ⁻¹' {K}).Infinite := by
      by_contra! no
      exact i (Set.Finite.of_finite_fibers bd fin no)
    obtain ⟨K,⟨Z,hz,rfl⟩,manyK⟩ := many
    apply fan V G con stars noK shift pack comb
    refine ⟨bd Z,?_,_,manyK,?_,?_⟩
    · apply f.subset
      rintro y ⟨ny,x,m,a⟩
      exact hz.2.2.2 x m y a ny
    · rintro X ⟨⟨_,c,⟨x,m,dx⟩,b⟩,k⟩
      refine ⟨?_,c,⟨x,m,dx⟩,k⟩
      intro fx
      apply dx
      exact (fx.union f).subset fun y a => or_iff_not_imp_left.mpr (b x m y a)
    · have sub {X Y} (h : X ∈ pieces F) (k : Y ∈ pieces F) (z : (X ∩ Y).Nonempty) : X ⊆ Y := by
        apply trapped h.2.1 z
        intro a _ ha y hy e
        by_contra ny
        exact Set.disjoint_left.mp h.1 hy (k.2.2.2 a ha y e ny)
      rintro X ⟨h,_⟩ Y ⟨k,_⟩ ne
      exact Set.disjoint_left.mpr fun w u v => ne (Subset.antisymm
        (sub h k ⟨w,u,v⟩) (sub k h ⟨w,v,u⟩))


end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1_H2_R1
