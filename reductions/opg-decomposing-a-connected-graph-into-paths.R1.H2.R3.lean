import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1

-- Reduction opg-decomposing-a-connected-graph-into-paths.R1.H2.R3 of step opg-decomposing-a-connected-graph-into-paths.R1.H2
-- Credit: @winsid96

/-!
# Peeling pairs of leaves in the three-core case of Gallai's conjecture

A smallest counterexample has at most four leaves. Their attachment vertices
are distinct and pairwise adjacent. Removing any edge joining two of these
vertices disconnects the graph or destroys every three-core.

Delete the leaves in pairs. For nonadjacent attachment vertices insert a
temporary edge and split the unique path that uses it. In the other cases
one short path suffices, provided the remaining graph is still connected
and contains a three-core. Each step costs exactly one path for two vertices.
The three residual cases below remain open in this reduction.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R3

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W} {m : ℕ}

section

/-- Lift a path along a vertex injection which respects just its own edges.
This also applies on each side of a temporary edge. -/
lemma lift_path (f : W → V) (inj : Function.Injective f)
    {a b : W} (p : F.Walk a b) (hp : p.IsPath)
    (safe : ∀ d ∈ p.edges, Sym2.map f d ∈ G.edgeSet) :
    ∃ q : G.Walk (f a) (f b), q.IsPath ∧ q.edges = p.edges.map (Sym2.map f) ∧
      q.support = p.support.map f := by
  let H := G.comap f
  let g : H →g G := ⟨f,fun h => h⟩
  have ok : ∀ d ∈ p.edges, d ∈ H.edgeSet := by
    intro d
    induction d using Sym2.inductionOn with
    | _ u v => exact safe _
  let r := p.transfer H ok
  refine ⟨r.map g, (Walk.isPath_map_iff_of_injective (f := g) inj).mpr (hp.transfer ok),?_,?_⟩
  · rw [Walk.edges_map, Walk.edges_transfer]
    rfl
  · rw [Walk.support_map,Walk.support_transfer]
    rfl

lemma append_one (Q : Fin m → Σ u v, G.Walk u v) (R : Σ u v, G.Walk u v)
    (paths : ∀ i, (Q i).2.2.IsPath) (hr : R.2.2.IsPath)
    (part : ∀ e ∈ G.edgeSet, (e ∈ R.2.2.edges ∧ ∀ i, e ∉ (Q i).2.2.edges) ∨
      (e ∉ R.2.2.edges ∧ ∃! i, e ∈ (Q i).2.2.edges)) : HasPathDecomposition G (m+1) := by
  let P : Option (Fin m) → Σ u v, G.Walk u v := fun i => i.elim R Q
  let h : Fin (m+1) ≃ Option (Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
  have path (i) : (P i).2.2.IsPath := by cases i with
    | none => exact hr
    | some j => exact paths j
  refine ⟨P ∘ h,fun i => path _,?_⟩
  intro e he
  suffices hex : ∃! i, e ∈ (P i).2.2.edges by
    obtain ⟨i,hi,hu⟩ := hex
    refine ⟨h.symm i, by change e ∈ (P (h (h.symm i))).2.2.edges; rw [h.apply_symm_apply]; exact hi, fun j hj => h.injective ?_⟩
    rw [h.apply_symm_apply]
    exact hu _ hj
  rcases part e he with ⟨inR,hout⟩|⟨outR,i,hi,hu⟩
  · refine ⟨none,inR,?_⟩
    rintro (_|j) hj
    · rfl
    · exact False.elim (hout _ hj)
  · refine ⟨some i,hi,?_⟩
    rintro (_|j) hj
    · exact False.elim (outR hj)
    · exact congrArg some (hu _ hj)

end

section

/-- Reattach one path that covers exactly the edges outside the smaller graph. -/
lemma add_external (f : W → V) (inj : Function.Injective f)
    (safe : ∀ d ∈ F.edgeSet, Sym2.map f d ∈ G.edgeSet)
    {x y : V} (r : G.Walk x y) (hr : r.IsPath)
    (part : ∀ e ∈ G.edgeSet, e ∈ r.edges ↔ ¬∃ d ∈ F.edgeSet, Sym2.map f d = e)
    (dec : HasPathDecomposition F m) : HasPathDecomposition G (m+1) := by
  obtain ⟨P,hp,hc⟩ := dec
  choose q hq eq _ using fun i => lift_path (G := G) f inj (P i).2.2 (hp i)
    (fun d hd => safe d ((P i).2.2.edges_subset_edgeSet hd))
  let Q (i : Fin m) : Σ a b, G.Walk a b := ⟨_,_,q i⟩
  refine append_one Q ⟨x,y,r⟩ hq hr ?_
  intro e he
  by_cases h : e ∈ r.edges
  · refine Or.inl ⟨h,fun i hi => ?_⟩
    change e ∈ (q i).edges at hi
    rw [eq,List.mem_map] at hi
    obtain ⟨d,hd,hde⟩ := hi
    exact (part e he).mp h ⟨d,(P i).2.2.edges_subset_edgeSet hd,hde⟩
  · refine Or.inr ⟨h,?_⟩
    obtain ⟨d,hd,rfl⟩ := not_not.mp (mt (part e he).mpr h)
    have iff' (i) : Sym2.map f d ∈ (Q i).2.2.edges ↔ d ∈ (P i).2.2.edges := by
      change Sym2.map f d ∈ (q i).edges ↔ _
      rw [eq, List.mem_map_of_injective (Sym2.map.injective inj)]
    exact (existsUnique_congr iff').mpr (hc d hd)

/-- Replace one exceptional path by two disjoint paths. The two new paths
cover its surviving edges and all edges outside the vertex image. -/
lemma replace_one (f : W → V) (inj : Function.Injective f)
    (P : Fin m → Σ a b, F.Walk a b) (hp : ∀ i, (P i).2.2.IsPath)
    (hc : ∀ d ∈ F.edgeSet, ∃! i, d ∈ (P i).2.2.edges)
    (k : Fin m) (safe : ∀ i, i ≠ k → ∀ d ∈ (P i).2.2.edges, Sym2.map f d ∈ G.edgeSet)
    (A B : Σ x y, G.Walk x y) (ha : A.2.2.IsPath) (hb : B.2.2.IsPath)
    (sep : A.2.2.edges.Disjoint B.2.2.edges)
    (part : ∀ e ∈ G.edgeSet, (e ∈ A.2.2.edges ∨ e ∈ B.2.2.edges) ↔
      ∀ i, i ≠ k → e ∉ (P i).2.2.edges.map (Sym2.map f)) :
    HasPathDecomposition G (m+1) := by
  choose q hq eq _ using fun i (hi : i ≠ k) =>
    lift_path (G := G) f inj (P i).2.2 (hp i) (safe i hi)
  let Q (i : Fin m) : Σ a b, G.Walk a b := if h : i = k then A else ⟨_,_,q i h⟩
  have qk : Q k = A := dif_pos rfl
  have qi (i) (h : i ≠ k) : (Q i).2.2.edges = (P i).2.2.edges.map (Sym2.map f) := by
    unfold Q
    rw [dif_neg h]
    exact eq i h
  refine append_one Q B ?_ hb ?_
  · intro i
    by_cases h : i = k
    · rwa [h,qk]
    · unfold Q
      rw [dif_neg h]
      exact hq i h
  intro e he
  by_cases b : e ∈ B.2.2.edges
  · refine Or.inl ⟨b,fun i hi => ?_⟩
    by_cases h : i = k
    · rw [h,qk] at hi
      exact sep hi b
    · rw [qi i h] at hi
      exact (part e he).mp (Or.inr b) i h hi
  refine Or.inr ⟨b,?_⟩
  simp only [ExistsUnique]
  by_cases a : e ∈ A.2.2.edges
  · refine ⟨k,by rwa [qk],fun j hj => ?_⟩
    by_contra ne
    rw [qi j ne] at hj
    exact (part e he).mp (Or.inl a) j ne hj
  have other := mt (part e he).mpr (not_or.mpr ⟨a,b⟩)
  push Not at other
  obtain ⟨i,ne,hi⟩ := other
  refine ⟨i,by rwa [qi _ ne],fun j hj => ?_⟩
  have ne' : j ≠ k := fun h => a (by rwa [h,qk] at hj)
  rw [qi _ ne',List.mem_map] at hj
  obtain ⟨d,hd,rfl⟩ := hj
  rw [List.mem_map_of_injective (Sym2.map.injective inj)] at hi
  exact (hc d ((P j).2.2.edges_subset_edgeSet hd)).unique hd hi

end

section

/-- A path containing the marked edge splits in one of the two orientations.
Only the edge lists of the two pieces are needed. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a3f0ba655d8c6f67c153102fb6bf3c0c545cf0c/reductions/arxiv-1905.05986.R2.lean#L503-L553 (via LTS Wiki)
lemma cut_path {u v a b : W} (p : F.Walk u v) (hp : p.IsPath) (d : F.Adj a b)
    (hd : s(a,b) ∈ p.edges) :
    ∃ (c z : W) (l : F.Walk u c) (r : F.Walk z v),
      s(c,z) = s(a,b) ∧ l.IsPath ∧ r.IsPath ∧ p.edges = l.edges ++ s(a,b) :: r.edges := by
  have hsub := (Walk.isSubwalk_toWalk_iff_mem_edges d).mpr hd
  rcases hsub with ⟨l,r,rfl⟩|⟨l,r,rfl⟩
  · exact ⟨a,b,l,r,rfl,hp.of_append_left.of_append_left,hp.of_append_right,by simp⟩
  · exact ⟨b,a,l,r,Sym2.eq_swap,hp.of_append_left.of_append_left,hp.of_append_right,
      by simp [Sym2.eq_swap (a := b) (b := a)]⟩

lemma outside_image {x : V} (f : W → V) (out : ∀ w, f w ≠ x) (a : W) (d : Sym2 W) :
    Sym2.map f d ≠ s(x,f a) := by
  induction d using Sym2.inductionOn with
  | _ u v =>
    intro h
    rcases Sym2.eq_iff.mp h with h|h
    · exact out u h.1
    · exact out v h.2

/-- Split the marked path, sending its two new ends to the leaves.
Its other edges occur exactly once, since the original path is a trail. -/
lemma reroute_ordered (f : W → V) (inj : Function.Injective f)
    {x y : V} (nx : ∀ w, f w ≠ x) (ny : ∀ w, f w ≠ y) (ne : x ≠ y)
    {u v a b : W} (xa : G.Adj x (f a)) (yb : G.Adj y (f b))
    (l : F.Walk u a) (r : F.Walk b v) (hl : l.IsPath) (hr : r.IsPath)
    (nod : (l.edges ++ s(a,b) :: r.edges).Nodup)
    (safe : ∀ d ∈ F.edgeSet, d ≠ s(a,b) → Sym2.map f d ∈ G.edgeSet) :
    ∃ A B : Σ x y, G.Walk x y, A.2.2.IsPath ∧ B.2.2.IsPath ∧
      A.2.2.edges.Disjoint B.2.2.edges ∧
      ∀ e, (e ∈ A.2.2.edges ∨ e ∈ B.2.2.edges) ↔
        e = s(x,f a) ∨ e = s(y,f b) ∨
        ∃ d ∈ l.edges ++ s(a,b) :: r.edges, d ≠ s(a,b) ∧ Sym2.map f d = e := by
  have sep := List.disjoint_of_nodup_append nod
  have ml : s(a,b) ∉ l.edges := fun h => sep h (by simp)
  have mr : s(a,b) ∉ r.edges := (List.nodup_cons.mp (List.Nodup.of_append_right nod)).1
  obtain ⟨p,hp,pe,ps⟩ := lift_path f inj l hl (G := G) fun d hd =>
    safe d (l.edges_subset_edgeSet hd) (fun eq => ml (eq ▸ hd))
  obtain ⟨q,hq,qe,qs⟩ := lift_path f inj r hr (G := G) fun d hd =>
    safe d (r.edges_subset_edgeSet hd) (fun eq => mr (eq ▸ hd))
  have xp : x ∉ p.support := by rw [ps,List.mem_map]; exact fun ⟨w,_,h⟩ => nx w h
  have yq : y ∉ q.support := by rw [qs,List.mem_map]; exact fun ⟨w,_,h⟩ => ny w h
  refine ⟨⟨_,_,p.concat xa.symm⟩,⟨_,_,Walk.cons yb q⟩,hp.concat xp _,
    (Walk.cons_isPath_iff _ _).mpr ⟨hq,yq⟩,?_,?_⟩
  · intro e he hk
    change e ∈ (p.concat xa.symm).edges at he
    change e ∈ (Walk.cons yb q).edges at hk
    rw [Walk.edges_concat,pe,List.concat_eq_append,List.mem_append,List.mem_singleton,List.mem_map] at he
    rw [Walk.edges_cons,qe,List.mem_cons,List.mem_map] at hk
    rcases he with ⟨d,hd,rfl⟩|rfl
    · rcases hk with eq|⟨d',hd',eq⟩
      · exact outside_image f ny b d eq
      · have := Sym2.map.injective inj eq
        subst d'
        exact sep hd (by simp [hd'])
    · rcases hk with eq|⟨d,_,eq⟩
      · rcases Sym2.eq_iff.mp eq with h|h
        · exact ny a h.1
        · exact ne h.2
      · exact outside_image f nx a d (eq.trans Sym2.eq_swap)
  · intro e
    change (e ∈ (p.concat xa.symm).edges ∨ e ∈ (Walk.cons yb q).edges) ↔ _
    rw [Walk.edges_concat,Walk.edges_cons,pe,qe,List.concat_eq_append,List.mem_append,List.mem_singleton,List.mem_cons,
        List.mem_map,List.mem_map]
    have swap : s(f a,x) = s(x,f a) := Sym2.eq_swap
    simp only [swap,List.mem_append,List.mem_cons]
    grind

end

section

lemma reroute (f : W → V) (inj : Function.Injective f)
    {x y : V} (nx : ∀ w, f w ≠ x) (ny : ∀ w, f w ≠ y) (ne : x ≠ y)
    {a b : W} (xa : G.Adj x (f a)) (yb : G.Adj y (f b)) (ab : F.Adj a b)
    (safe : ∀ d ∈ F.edgeSet, d ≠ s(a,b) → Sym2.map f d ∈ G.edgeSet)
    {u v : W} (p : F.Walk u v) (hp : p.IsPath) (hd : s(a,b) ∈ p.edges) :
    ∃ A B : Σ x y, G.Walk x y, A.2.2.IsPath ∧ B.2.2.IsPath ∧
      A.2.2.edges.Disjoint B.2.2.edges ∧
      ∀ e, (e ∈ A.2.2.edges ∨ e ∈ B.2.2.edges) ↔
        e = s(x,f a) ∨ e = s(y,f b) ∨
        ∃ d ∈ p.edges, d ≠ s(a,b) ∧ Sym2.map f d = e := by
  obtain ⟨c,z,l,r,eq,hl,hr,edges⟩ := cut_path p hp ab hd
  have nod := hp.isTrail.edges_nodup
  rw [edges] at nod ⊢
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact reroute_ordered f inj nx ny ne xa yb l r hl hr nod safe
  · rw [← eq] at nod safe ⊢
    obtain ⟨A,B,hA,hB,hAB,cov⟩ := reroute_ordered f inj ny nx ne.symm yb xa l r hl hr nod safe
    exact ⟨A,B,hA,hB,hAB,fun e => (cov e).trans or_left_comm⟩

/-- Delete two leaves and insert a virtual edge between their nonadjacent
neighbours. It is used exactly once. Split that path and lift every other one. -/
lemma split_virtual (f : W → V) (inj : Function.Injective f)
    {x y : V} (nx : ∀ w, f w ≠ x) (ny : ∀ w, f w ≠ y) (ne : x ≠ y)
    {a b : W} (xa : G.Adj x (f a)) (yb : G.Adj y (f b)) (ab : F.Adj a b)
    (safe : ∀ d ∈ F.edgeSet, d ≠ s(a,b) → Sym2.map f d ∈ G.edgeSet)
    (cover : ∀ e ∈ G.edgeSet, e = s(x,f a) ∨ e = s(y,f b) ∨
      ∃ d ∈ F.edgeSet, d ≠ s(a,b) ∧ Sym2.map f d = e)
    (dec : HasPathDecomposition F m) : HasPathDecomposition G (m+1) := by
  obtain ⟨P,hp,hc⟩ := dec
  obtain ⟨k,hk,uk⟩ := hc s(a,b) ab
  have avoid (i) (hi : i ≠ k) (d) (hd : d ∈ (P i).2.2.edges) : d ≠ s(a,b) :=
    fun eq => hi (uk i (eq ▸ hd))
  obtain ⟨A,B,hA,hB,sep,part⟩ := reroute f inj nx ny ne xa yb ab safe _ (hp k) hk
  refine replace_one f inj P hp hc k (fun i hi d hd =>
    safe d ((P i).2.2.edges_subset_edgeSet hd) (avoid _ hi _ hd)) A B hA hB sep ?_
  intro e he
  rw [part]
  constructor
  · intro h i hi hm
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    rcases h with e|e|⟨d',hd',_,eq⟩
    · exact outside_image f nx a d e
    · exact outside_image f ny b d e
    · have := Sym2.map.injective inj eq
      subst d'
      exact hi ((hc d ((P i).2.2.edges_subset_edgeSet hd)).unique hd hd')
  · intro h
    rcases cover _ he with e|e|⟨d,hd,neq,rfl⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    obtain ⟨i,hi,_⟩ := hc d hd
    have eq : i = k := by
      by_contra ne'
      exact h i ne' (List.mem_map.mpr ⟨d,hi,rfl⟩)
    subst i
    exact Or.inr (Or.inr ⟨d,hi,neq,rfl⟩)

end

section

variable {x y : V} {a b : W}

lemma image_comap (G : SimpleGraph V) (f : W → V) (d : Sym2 W) :
    d ∈ (G.comap f).edgeSet ↔ Sym2.map f d ∈ G.edgeSet := by
  induction d using Sym2.inductionOn with
  | _ u v => rfl

lemma leaves_cover (f : W → V)
    (sur : ∀ z, z ≠ x → z ≠ y → ∃ w, f w = z)
    (lx : G.neighborSet x = {f a}) (ly : G.neighborSet y = {f b}) :
    ∀ e ∈ G.edgeSet, e = s(x,f a) ∨ e = s(y,f b) ∨
      ∃ d : Sym2 W, Sym2.map f d = e := by
  have one : ∀ z, G.Adj x z → z = f a :=
    fun z h => Set.mem_singleton_iff.mp (lx ▸ (show z ∈ G.neighborSet x from h))
  have two : ∀ z, G.Adj y z → z = f b :=
    fun z h => Set.mem_singleton_iff.mp (ly ▸ (show z ∈ G.neighborSet y from h))
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro h
    change G.Adj u v at h
    by_cases ux : u = x
    · subst u
      exact Or.inl (by rw [one v h])
    by_cases uy : u = y
    · subst u
      exact Or.inr (Or.inl (by rw [two v h]))
    by_cases vx : v = x
    · subst v
      exact Or.inl (by rw [one u h.symm]; exact Sym2.eq_swap)
    by_cases vy : v = y
    · subst v
      exact Or.inr (Or.inl (by rw [two u h.symm]; exact Sym2.eq_swap))
    obtain ⟨c,rfl⟩ := sur u ux uy
    obtain ⟨d,rfl⟩ := sur v vx vy
    exact Or.inr (Or.inr ⟨s(c,d),rfl⟩)

lemma leaf_edge {x u : V} (h : G.neighborSet x = {u}) : G.Adj x u :=
  show u ∈ G.neighborSet x by rw [h]; rfl

lemma extra_virtual (f : W → V) (inj : Function.Injective f)
    (nx : ∀ w, f w ≠ x) (ny : ∀ w, f w ≠ y) (ne : x ≠ y)
    (sur : ∀ z, z ≠ x → z ≠ y → ∃ w, f w = z)
    (lx : G.neighborSet x = {f a}) (ly : G.neighborSet y = {f b})
    (diff : a ≠ b) (miss : ¬ G.Adj (f a) (f b))
    (dec : HasPathDecomposition (G.comap f ⊔ fromEdgeSet {s(a,b)}) m) :
    HasPathDecomposition G (m+1) := by
  let H := G.comap f ⊔ fromEdgeSet {s(a,b)}
  have add : H.Adj a b := Or.inr (by simp [diff])
  refine split_virtual f inj nx ny ne (leaf_edge lx) (leaf_edge ly) add ?_ ?_ dec
  · intro d
    induction d using Sym2.inductionOn with
    | _ u v =>
      rintro (h|h) nd
      · exact h
      · rw [fromEdgeSet_adj] at h
        exact False.elim (nd h.1)
  · intro e he
    rcases leaves_cover f sur lx ly e he with hx|hy|⟨d,rfl⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hy)
    have hd := (image_comap G f d).mpr he
    have le : G.comap f ≤ H := le_sup_left
    exact Or.inr (Or.inr ⟨d,edgeSet_mono le hd, fun eq => miss (by rw [eq] at he; exact he),rfl⟩)

lemma short_path (f : W → V) (nx : ∀ w, f w ≠ x) (ny : ∀ w, f w ≠ y) (ne : x ≠ y)
    (lx : G.neighborSet x = {f a}) (ly : G.neighborSet y = {f b})
    (near : a = b ∨ G.Adj (f a) (f b)) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ e ∈ G.edgeSet,
      e ∈ p.edges ↔ e = s(x,f a) ∨ e = s(y,f b) ∨ e = s(f a,f b) := by
  have s1 : s(f b,y) = s(y,f b) := Sym2.eq_swap
  rcases near with rfl|d
  · refine ⟨Walk.cons (leaf_edge lx) (leaf_edge ly).symm.toWalk,?_,?_⟩
    · simp [Walk.isPath_def, ne, (nx a).symm, ny a]
    · intro e he
      have nd : e ≠ s(f a,f a) := by
        rintro rfl
        exact (show G.Adj (f a) (f a) from he).ne rfl
      simp [s1,nd]
  · refine ⟨Walk.cons (leaf_edge lx) (Walk.cons d (leaf_edge ly).symm.toWalk),?_,?_⟩
    · simp [Walk.isPath_def,ne,(nx a).symm,(nx b).symm, ny a,ny b,d.ne]
    · intro e _
      simp [s1,or_comm]

end

section

lemma erased_mem {d : Sym2 V} {c z : V} :
    d ∈ (G.deleteEdges {s(c,z)}).edgeSet ↔ d ∈ G.edgeSet ∧ d ≠ s(c,z) := by
  induction d using Sym2.inductionOn with
  | _ u v => simp

lemma extra_short (f : W → V) (inj : Function.Injective f)
    {x y : V} (nx : ∀ w, f w ≠ x) (ny : ∀ w, f w ≠ y) (ne : x ≠ y)
    (sur : ∀ z, z ≠ x → z ≠ y → ∃ w, f w = z)
    {a b : W} (lx : G.neighborSet x = {f a}) (ly : G.neighborSet y = {f b})
    (near : a = b ∨ G.Adj (f a) (f b))
    (dec : HasPathDecomposition ((G.deleteEdges {s(f a,f b)}).comap f) m) :
    HasPathDecomposition G (m+1) := by
  obtain ⟨r,hr,edges⟩ := short_path f nx ny ne lx ly near
  refine add_external f inj ?_ r hr ?_ dec
  · intro d hd
    exact (erased_mem.mp ((image_comap _ _ _).mp hd)).1
  intro e he
  rw [edges e he]
  constructor
  · rintro h ⟨d,hd,rfl⟩
    rcases h with h|h|h
    · exact outside_image f nx a d h
    · exact outside_image f ny b d h
    · exact (erased_mem.mp ((image_comap _ _ _).mp hd)).2 h
  · intro no
    rcases leaves_cover f sur lx ly _ he with h|h|⟨d,rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ?_)
    by_contra diff
    exact no ⟨d,(image_comap _ _ _).mpr (erased_mem.mpr ⟨he,diff⟩),rfl⟩

lemma leaf_unique {x a z : V} (h : G.neighborSet x = {a}) (e : G.Adj x z) : z = a :=
  Set.mem_singleton_iff.mp (h ▸ (show z ∈ G.neighborSet x from e))

lemma trim_connected (f : W → V) (inj : Function.Injective f)
    {x y : V} (nx : ∀ w, f w ≠ x) (ny : ∀ w, f w ≠ y) (ne : x ≠ y)
    (sur : ∀ z, z ≠ x → z ≠ y → ∃ w, f w = z)
    {a b : W} (lx : G.neighborSet x = {f a}) (ly : G.neighborSet y = {f b})
    (hc : G.Connected) : (G.comap f).Connected := by
  have reps : ∀ z, ∃ w, (z = x → w = a) ∧ (z = y → w = b) ∧ (z ≠ x → z ≠ y → f w = z) := by
    intro z
    by_cases zx : z = x
    · exact ⟨a, by simp [zx,ne]⟩
    by_cases zy : z = y
    · exact ⟨b, by simp [zy,ne.symm]⟩
    obtain ⟨w,hw⟩ := sur z zx zy
    exact ⟨w,by simp [zx,zy,hw]⟩
  choose p hp using reps
  have left (w : W) : p (f w) = w := inj ((hp _).2.2 (nx w) (ny w))
  have leaf (z : V) (hz : z = x ∨ z = y) (t : V) (e : G.Adj z t) : p z = p t := by
    rcases hz with rfl|rfl
    · rw [leaf_unique lx e,left]
      exact (hp _).1 rfl
    · rw [leaf_unique ly e,left]
      exact (hp _).2.1 rfl
  have step (z t : V) (e : G.Adj z t) : (G.comap f).Reachable (p z) (p t) := by
    by_cases az : z = x ∨ z = y
    · rw [leaf z az t e]
    by_cases at' : t = x ∨ t = y
    · rw [leaf t at' z e.symm]
    apply Adj.reachable
    change G.Adj (f (p z)) (f (p t))
    rwa [(hp _).2.2 (not_or.mp az).1 (not_or.mp az).2,
      (hp _).2.2 (not_or.mp at').1 (not_or.mp at').2]
  rw [connected_iff]
  refine ⟨?_,⟨a⟩⟩
  intro u v
  have lift (z t : V) (r : G.Reachable z t) : (G.comap f).Reachable (p z) (p t) := by
    have rt := (reachable_iff_reflTransGen _ _).mp r
    clear r
    induction rt with
    | refl => exact Reachable.rfl
    | tail _ e ih => exact ih.trans (step _ _ e)
  simpa only [left] using lift _ _ (hc (f u) (f v))

end

section

variable [Fintype V]

lemma low_avoided {x a : V} (lx : G.neighborSet x = {a}) {S : Set V}
    (large : ∀ v ∈ S, 2 < (S ∩ G.neighborSet v).ncard) : x ∉ S := by
  intro h
  have gt := large x h
  have le := Set.ncard_le_ncard (Set.inter_subset_right (s := S) (t := G.neighborSet x))
  rw [lx] at gt le
  rw [Set.ncard_singleton] at le
  omega

lemma leaves_apart {x y a b : V} (lx : G.neighborSet x = {a}) (ly : G.neighborSet y = {b})
    (hc : G.Connected) (core : ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2)) : a ≠ y ∧ b ≠ x := by
  by_contra h
  have adj : G.Adj x y := by
    by_cases e : a = y
    · exact e ▸ leaf_edge lx
    · have e' : b = x := Classical.byContradiction fun ne => h ⟨e,ne⟩
      rw [← e']
      exact (leaf_edge ly).symm
  rw [← leaf_unique lx adj] at lx
  rw [← leaf_unique ly adj.symm] at ly
  push Not at core
  obtain ⟨S,⟨w,hw⟩,large⟩ := core
  have two (v : V) : v = x ∨ v = y := by
    have r := (reachable_iff_reflTransGen _ _).mp (hc x v)
    induction r with
    | refl => exact Or.inl rfl
    | tail _ e ih =>
      rcases ih with rfl|rfl
      · exact Or.inr (leaf_unique lx e)
      · exact Or.inl (leaf_unique ly e)
  rcases two w with rfl|rfl
  · exact low_avoided lx large hw
  · exact low_avoided ly large hw

lemma trim_core [Fintype W] (f : W → V) (inj : Function.Injective f)
    {x y a b : V} (sur : ∀ z, z ≠ x → z ≠ y → ∃ w, f w = z)
    (lx : G.neighborSet x = {a}) (ly : G.neighborSet y = {b})
    (core : ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2)) (le : G.comap f ≤ F) :
    ¬ (∀ S : Set W, S.Nonempty → ∃ w ∈ S, (S ∩ F.neighborSet w).ncard ≤ 2) := by
  push Not at core
  obtain ⟨S,⟨z,hz⟩,large⟩ := core
  have all (t) (ht : t ∈ S) := sur t (fun e => low_avoided lx large (e ▸ ht))
    (fun e => low_avoided ly large (e ▸ ht))
  obtain ⟨w,rfl⟩ := all _ hz
  intro small
  obtain ⟨u,hu,low⟩ := small (f ⁻¹' S) ⟨w,hz⟩
  have sub : S ∩ G.neighborSet (f u) ⊆ f '' ((f ⁻¹' S) ∩ F.neighborSet u) := by
    rintro t ⟨ht,adj⟩
    obtain ⟨v,rfl⟩ := all _ ht
    exact ⟨v,⟨ht,le (show (G.comap f).Adj u v from adj)⟩,rfl⟩
  have bound := Set.ncard_le_ncard sub
  rw [Set.ncard_image_of_injective _ inj] at bound
  exact (large (f u) hu).not_ge (bound.trans low)

omit [Fintype V] in
lemma keep_leaf {x a c z : V} (h : G.neighborSet x = {a}) (cx : c ≠ x) (zx : z ≠ x) :
    (G.deleteEdges {s(c,z)}).neighborSet x = {a} := by
  ext v
  have d : s(x,v) ≠ s(c,z) := by
    intro e
    rcases Sym2.eq_iff.mp e with e|e
    · exact cx e.1.symm
    · exact zx e.1.symm
  rw [← h]
  simp [mem_neighborSet,d]

end

section

variable [Fintype V]

/-- Two leaves of a smallest counterexample attach at distinct adjacent
vertices. Removing their joining edge disconnects the graph or kills every
induced subgraph of minimum degree at least three. -/
lemma critical_pair (hc : G.Connected) (core : ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2))
    (bad : ¬ ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m)
    (smaller : ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      Fintype.card W < Fintype.card V → F.Connected →
      ¬ (∀ S : Set W, S.Nonempty → ∃ v ∈ S, (S ∩ F.neighborSet v).ncard ≤ 2) →
        ∃ m : ℕ, 2 * m ≤ Fintype.card W + 1 ∧ HasPathDecomposition F m)
    {x y a b : V} (ne : x ≠ y) (lx : G.neighborSet x = {a}) (ly : G.neighborSet y = {b}) :
    G.Adj a b ∧
      ((G.deleteEdges {s(a,b)}).Connected →
        ∀ S : Set V, S.Nonempty → ∃ v ∈ S,
          (S ∩ (G.deleteEdges {s(a,b)}).neighborSet v).ncard ≤ 2) := by
  have sep := leaves_apart lx ly hc core
  let T : Set V := ({x,y} : Set V)ᶜ
  let f : T → V := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  have nx (t : T) : f t ≠ x := fun h => t.property (Or.inl h)
  have ny (t : T) : f t ≠ y := fun h => t.property (Or.inr h)
  have sur (z : V) (zx : z ≠ x) (zy : z ≠ y) : ∃ w, f w = z :=
    ⟨⟨z,by simp [T,zx,zy]⟩,rfl⟩
  let u : T := ⟨a,by simp [T,sep.1,(leaf_edge lx).ne.symm]⟩
  let v : T := ⟨b,by simp [T,sep.2,(leaf_edge ly).ne.symm]⟩
  have lx' : G.neighborSet x = {f u} := lx
  have ly' : G.neighborSet y = {f v} := ly
  have size : Fintype.card T + 2 = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_pair ne) ▸ Set.ncard_compl_add_ncard ({x,y} : Set V)
  have lt : Fintype.card T < Fintype.card V := by omega
  have combine (H : SimpleGraph T) (conn : H.Connected)
      (big : ¬ (∀ S : Set T, S.Nonempty → ∃ v ∈ S, (S ∩ H.neighborSet v).ncard ≤ 2))
      (lift : ∀ m, HasPathDecomposition H m → HasPathDecomposition G (m+1)) : False := by
    obtain ⟨m,hm,dec⟩ := smaller T H lt conn big
    exact bad ⟨m+1,by omega,lift _ dec⟩
  have conn := trim_connected f inj nx ny ne sur lx' ly' hc
  have short (near : u = v ∨ G.Adj (f u) (f v)) (conn' : (G.deleteEdges {s(a,b)}).Connected)
      (big : ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ (G.deleteEdges {s(a,b)}).neighborSet v).ncard ≤ 2)) : False := by
    have kx := keep_leaf (c := a) (z := b) lx (nx u) (nx v)
    have ky := keep_leaf (c := a) (z := b) ly (ny u) (ny v)
    exact combine _ (trim_connected f inj nx ny ne sur (a := u) (b := v) kx ky conn')
      (trim_core f inj sur kx ky big le_rfl)
      (fun _ => extra_short f inj nx ny ne sur lx' ly' near)
  have adj : G.Adj a b := by
    by_contra miss
    by_cases diff : u = v
    · have del : G.deleteEdges {s(a,b)} = G := by
        ext z w
        rw [deleteEdges_adj]
        refine and_iff_left_of_imp fun e h => miss ?_
        have h' : s(z,w) = s(a,b) := h
        exact show s(a,b) ∈ G.edgeSet by rw [← h']; exact e
      exact short (Or.inl diff) (del.symm ▸ hc) (by rwa [del])
    let H := G.comap f ⊔ fromEdgeSet {s(u,v)}
    have le : G.comap f ≤ H := le_sup_left
    exact combine H (conn.mono le) (trim_core f inj sur lx ly core le)
      (fun _ => extra_virtual f inj nx ny ne sur lx' ly' diff miss)
  exact ⟨adj,fun conn' => Classical.byContradiction (short (Or.inr adj) conn')⟩

end

section

variable [Fintype V]

/-- Five different attachment vertices would span a clique. Deleting
one of its edges leaves a detour and an intact four-clique. -/
lemma leaf_bound (hc : G.Connected)
    (critical : ∀ x y a b : V, x ≠ y → G.neighborSet x = {a} → G.neighborSet y = {b} →
      G.Adj a b ∧
      ((G.deleteEdges {s(a,b)}).Connected →
        ∀ S : Set V, S.Nonempty → ∃ v ∈ S,
          (S ∩ (G.deleteEdges {s(a,b)}).neighborSet v).ncard ≤ 2)) :
    {x : V | ∃ a, G.neighborSet x = {a}}.ncard ≤ 4 := by
  let L := {x : V | ∃ a, G.neighborSet x = {a}}
  change L.ncard ≤ 4
  choose p hp using fun x : L => (show ∃ a, G.neighborSet x.val = {a} from x.property)
  have clique (x y : L) (ne : x ≠ y) := critical _ _ _ _
    (fun e => ne (Subtype.ext e)) (hp x) (hp y)
  have inj : Function.Injective p := by
    intro x y e
    by_contra h
    exact (clique _ _ h).1.ne e
  let C := Set.range p
  have size : C.ncard = L.ncard := Set.ncard_range_of_injective inj
  have edge (a b : V) (ha : a ∈ C) (hb : b ∈ C) (ne : a ≠ b) :
      G.Adj a b ∧
      ((G.deleteEdges {s(a,b)}).Connected →
        ∀ S : Set V, S.Nonempty → ∃ v ∈ S,
          (S ∩ (G.deleteEdges {s(a,b)}).neighborSet v).ncard ≤ 2) := by
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact clique x y fun h => ne (congrArg p h)
  by_contra high
  have large : 4 < C.ncard := by omega
  obtain ⟨a,ha⟩ := (Set.ncard_pos (s := C)).mp (by omega)
  let S := C \ {a}
  have hs : S.ncard + 1 = C.ncard := Set.ncard_sdiff_singleton_add_one ha
  obtain ⟨b,hb⟩ := (Set.ncard_pos (s := S)).mp (by omega)
  obtain ⟨c,hc',cb⟩ := Set.exists_ne_of_one_lt_ncard (s := S) (by omega) b
  have ba : b ≠ a := hb.2
  have ca : c ≠ a := hc'.2
  let D := G.deleteEdges {s(a,b)}
  have inner (u v) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) : D.Adj u v := by
    have ua : u ≠ a := hu.2
    have va : v ≠ a := hv.2
    unfold D
    rw [ deleteEdges_adj]
    refine ⟨(edge u v hu.1 hv.1 ne).1,fun h => ?_⟩
    rcases Sym2.eq_iff.mp (show s(u,v) = s(a,b) from h) with h|h
    · exact ua h.1
    · exact va h.2
  have ac : D.Adj a c := by
    unfold D
    rw [deleteEdges_adj]
    refine ⟨(edge a c ha hc'.1 ca.symm).1,fun h => ?_⟩
    rcases Sym2.eq_iff.mp (show s(a,c) = s(a,b) from h) with h|h
    · exact cb h.2
    · exact ca h.2
  have conn : D.Connected := hc.connected_delete_edge_of_not_isBridge fun h =>
    h (ac.reachable.trans (inner _ _ hc' hb cb).reachable)
  obtain ⟨v,hv,low⟩ := (edge a b ha hb.1 ba.symm).2 conn S ⟨b,hb⟩
  have sub : S \ {v} ⊆ S ∩ D.neighborSet v := fun u hu =>
    ⟨hu.1,inner v u hv hu.1 (Ne.symm (show u ≠ v from hu.2))⟩
  have le := (Set.ncard_le_ncard sub).trans low
  have := Set.ncard_sdiff_singleton_add_one hv
  omega

end

/-- No leaves. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    {x : V | ∃ a, G.neighborSet x = {a}}.ncard = 0 →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

/-- One leaf. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    {x : V | ∃ a, G.neighborSet x = {a}}.ncard = 1 →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

/-- Two to four leaves with every pair subject to the deletion obstruction. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    2 ≤ {x : V | ∃ a, G.neighborSet x = {a}}.ncard →
    {x : V | ∃ a, G.neighborSet x = {a}}.ncard ≤ 4 →
    (∀ x y a b : V, x ≠ y → G.neighborSet x = {a} → G.neighborSet y = {b} →
        G.Adj a b ∧
        ((G.deleteEdges {s(a,b)}).Connected →
          ∀ S : Set V, S.Nonempty → ∃ v ∈ S,
            (S ∩ (G.deleteEdges {s(a,b)}).neighborSet v).ncard ≤ 2)) →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 → H3 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R1.H2 := by
  intro zero one many
  suffices all : ∀ n : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected →
      ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
      ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m by
    intro V _ G hc core
    exact all _ V G rfl hc core
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn hc core
    by_contra bad
    have critical : ∀ x y a b : V, x ≠ y → G.neighborSet x = {a} → G.neighborSet y = {b} →
          G.Adj a b ∧
          ((G.deleteEdges {s(a,b)}).Connected →
            ∀ S : Set V, S.Nonempty → ∃ v ∈ S,
              (S ∩ (G.deleteEdges {s(a,b)}).neighborSet v).ncard ≤ 2) := by
      intro x y a b ne lx ly
      exact critical_pair hc core bad
        (fun W _ F lt => ih _ (lt.trans_eq hn) W F rfl) ne lx ly
    have few := leaf_bound hc critical
    by_cases z : {x : V | ∃ a, G.neighborSet x = {a}}.ncard = 0
    · exact bad (zero V G hc core z)
    by_cases o : {x : V | ∃ a, G.neighborSet x = {a}}.ncard = 1
    · exact bad (one V G hc core o)
    exact bad (many V G hc core (by omega) few critical)

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R3
