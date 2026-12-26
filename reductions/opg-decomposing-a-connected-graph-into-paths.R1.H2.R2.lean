import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1

/-!
# Gallai path decompositions via suppression of a low-degree vertex

Credit: @AvPrince26

This reduces the non-2-degenerate case in @mht77's R1. Both hypotheses are open.
H1 concerns even order and minimum degree at least three. H2 concerns odd order
and a choice of one vertex or an edge. For an edge we allow one extra occurrence
in place of exposing the two ends on separate paths.

Deleting a leaf or suppressing a vertex of degree two preserves a nonempty
3-core. From even order to odd order the path budget stays unchanged. If
the two neighbors were already adjacent, subdivide only the marked occurrence
and retain the other one, or extend the two exposed paths separately.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R2
open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
variable {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
variable {f : W → V} {x : V} {u v : W} {m : ℕ}

lemma fresh (away : ∀ z, f z ≠ x) (e : Sym2 W) (w : W) :
    Sym2.map f e ≠ s(x,f w) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.map_mk]
    intro h
    rcases Sym2.eq_iff.mp h with h|h
    · exact away _ h.1
    · exact away _ h.2

lemma spoke (inj : Function.Injective f) (away : ∀ z, f z ≠ x) (a b : W) :
    s(x,f a) = s(x,f b) ↔ a=b := by
  rw [Sym2.eq_iff]
  exact ⟨fun h => h.elim (fun h => inj h.2) (fun h => (away a h.2).elim),
    fun e => .inl ⟨rfl,congrArg f e⟩⟩

/-- Replace a marked occurrence of the shortcut by the two edges through x.
The edge test at mapped vertices and the test for the spokes are separate. -/
lemma expand (inj : Function.Injective f) (away : ∀ z, f z ≠ x)
    (hu : G.Adj x (f u)) (hv : G.Adj x (f v)) (M : Prop)
    {a b : W} (p : F.Walk a b) (hp : p.IsPath)
    (real : ∀ c d, s(c,d) ∈ p.edges → ¬(M ∧ s(c,d) = s(u,v)) → G.Adj (f c) (f d)) :
    ∃ q : G.Walk (f a) (f b), q.IsPath ∧
      (∀ z, f z ∈ q.support ↔ z ∈ p.support) ∧
      (x ∈ q.support ↔ M ∧ s(u,v) ∈ p.edges) ∧
      (∀ e, Sym2.map f e ∈ q.edges ↔ e ∈ p.edges ∧ ¬(M ∧ e=s(u,v))) ∧
      (∀ w, s(x,f w) ∈ q.edges ↔ (M ∧ s(u,v) ∈ p.edges) ∧ (w=u ∨ w=v)) := by
  classical
  induction p with
  | nil =>
    refine ⟨.nil,Walk.IsPath.nil,?_,?_,?_,?_⟩
    · intro z; simp [inj.eq_iff]
    · simp [Ne.symm (away _)]
    · simp
    · simp
  | @cons a b c h p ih =>
    obtain ⟨ht,ha⟩ := (Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨q,hq,sup,mid,old,new⟩ := ih ht
      (fun z w e => real z w (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ e))
    have no : f a ∉ q.support := fun H => ha ((sup a).mp H)
    have noEdge : s(a,b) ∉ p.edges := by
      have := hp.isTrail.edges_nodup
      rw [Walk.edges_cons,List.nodup_cons] at this
      exact this.1
    by_cases use : M ∧ s(a,b) = s(u,v)
    · have ax : G.Adj (f a) x := by
        rcases Sym2.eq_iff.mp use.2 with ⟨e,_⟩|⟨e,_⟩
        · rw [e]; exact hu.symm
        · rw [e]; exact hv.symm
      have xb : G.Adj x (f b) := by
        rcases Sym2.eq_iff.mp use.2 with ⟨_,e⟩|⟨_,e⟩
        · rw [e]; exact hv
        · rw [e]; exact hu
      have absent : x ∉ q.support := by
        intro hx
        have := (mid.mp hx).2
        rw [← use.2] at this
        exact noEdge this
      refine ⟨.cons ax (.cons xb q),?_,?_,?_,?_,?_⟩
      · exact (hq.cons absent).cons (by simp [away a,no])
      · intro z
        simp only [Walk.support_cons,List.mem_cons,sup,inj.eq_iff,away, false_or]
      · simp [use.1, use.2]
      · intro e
        rw [Walk.edges_cons,Walk.edges_cons,Walk.edges_cons]
        have na := fresh away e a
        rw [Sym2.eq_swap] at na
        simp only [List.mem_cons,na,fresh away, false_or,old]
        constructor
        · exact fun he => ⟨.inr he.1,he.2⟩
        · rintro ⟨eq|he,keep⟩
          · exact (keep ⟨use.1,eq.trans use.2⟩).elim
          · exact ⟨he,keep⟩
      · intro w
        rw [Walk.edges_cons,Walk.edges_cons,Walk.edges_cons,
          show s(f a,x)=s(x,f a) from Sym2.eq_swap]
        simp only [List.mem_cons,spoke inj away,new]
        have same : w=a ∨ w=b ↔ w=u ∨ w=v := by
          rcases Sym2.eq_iff.mp use.2 with ⟨e,d⟩|⟨e,d⟩
          · rw [e,d]
          · rw [e,d,or_comm]
        constructor
        · intro H
          refine ⟨⟨use.1,.inl use.2.symm⟩,?_⟩
          rcases H with h|h|h
          · exact same.mp (.inl h)
          · exact same.mp (.inr h)
          · exact h.2
        · intro H
          exact (same.mpr H.2).elim Or.inl (fun w => .inr (.inl w))
    · have edge := real a b (by simp) use
      refine ⟨.cons edge q,hq.cons no,?_,?_,?_,?_⟩
      · intro z; simp only [Walk.support_cons,List.mem_cons,sup,inj.eq_iff]
      · rw [Walk.support_cons,Walk.edges_cons,List.mem_cons,List.mem_cons,mid]
        simp only [Ne.symm (away a),false_or]
        exact ⟨fun H => ⟨H.1,.inr H.2⟩,fun H =>
          ⟨H.1,H.2.resolve_left (fun e => use ⟨H.1,e.symm⟩)⟩⟩
      · intro e
        have map : Sym2.map f e = s(f a,f b) ↔ e=s(a,b) := by
          rw [← Sym2.map_mk, (Sym2.map.injective inj).eq_iff]
        simp only [Walk.edges_cons,List.mem_cons,map,old]
        constructor
        · rintro (eq|H)
          · exact ⟨.inl eq,fun z => use ⟨z.1,eq.symm.trans z.2⟩⟩
          · exact ⟨.inr H.1,H.2⟩
        · rintro ⟨eq|H,z⟩
          · exact .inl eq
          · exact .inr ⟨H,z⟩
      · intro w
        have diff : s(x,f w) ≠ s(f a,f b) := Ne.symm (fresh away s(a,b) w)
        simp only [Walk.edges_cons,List.mem_cons,diff,false_or,new]
        exact ⟨fun H => ⟨⟨H.1.1,.inr H.1.2⟩,H.2⟩,fun H =>
          ⟨⟨H.1.1,H.1.2.resolve_left (fun e => use ⟨H.1.1,e.symm⟩)⟩,H.2⟩⟩

/-- Two local operations suffice. A path can begin at the restored
vertex, or it can pass through that vertex along a marked edge. -/
lemma assemble (inj : Function.Injective f) (away : ∀ z, f z ≠ x)
    (all : ∀ y, y=x ∨ ∃ w, y=f w)
    (hu : G.Adj x (f u)) (hv : G.Adj x (f v))
    (P : Fin m → Σ a b, F.Walk a b) (paths : ∀ i, (P i).2.2.IsPath)
    (mark tip : Fin m → Prop)
    (ok : ∀ i, tip i → ¬ mark i ∧ G.Adj x (f (P i).1))
    (real : ∀ i a b, s(a,b) ∈ (P i).2.2.edges →
        ¬(mark i ∧ s(a,b)=s(u,v)) → G.Adj (f a) (f b))
    (old : ∀ a b, G.Adj (f a) (f b) →
        ∃! i, s(a,b) ∈ (P i).2.2.edges ∧ ¬(mark i ∧ s(a,b)=s(u,v)))
    (extra : ∀ w, G.Adj x (f w) → ∃! i,
        (tip i ∧ w=(P i).1) ∨ ((mark i ∧ s(u,v) ∈ (P i).2.2.edges) ∧ (w=u ∨ w=v))) :
    HasPathDecomposition G m := by
  classical
  have build (i : Fin m) : ∃ Q : Σ a b, G.Walk a b, Q.2.2.IsPath ∧
      (∀ e, Sym2.map f e ∈ Q.2.2.edges ↔ e ∈ (P i).2.2.edges ∧ ¬(mark i ∧ e=s(u,v))) ∧
      (∀ w, s(x,f w) ∈ Q.2.2.edges ↔
        (tip i ∧ w=(P i).1) ∨ ((mark i ∧ s(u,v) ∈ (P i).2.2.edges) ∧ (w=u ∨ w=v))) := by
    obtain ⟨q,hq,_,mid,base,spokes⟩ :=
      expand inj away hu hv (mark i) (P i).2.2 (paths i) (real i)
    by_cases h : tip i
    · obtain ⟨off,adj⟩ := ok i h
      have nx : x ∉ q.support := fun e => off (mid.mp e).1
      refine ⟨⟨_,_,.cons adj q⟩, hq.cons nx, ?_, ?_⟩
      · intro e
        change Sym2.map f e ∈ (Walk.cons adj q).edges ↔ _
        simp only [Walk.edges_cons,List.mem_cons,fresh away,false_or,base]
      · intro w
        change s(x,f w) ∈ (Walk.cons adj q).edges ↔ _
        simp only [Walk.edges_cons,List.mem_cons,spoke inj away,spokes,h,true_and]
    · refine ⟨⟨_,_,q⟩,hq,base,?_⟩
      intro w
      simpa only [h,false_and,false_or] using spokes w
  obtain ⟨Q,hQ⟩ := Classical.axiomOfChoice build
  refine ⟨Q,fun i => (hQ i).1,?_⟩
  have incident (w : W) (h : G.Adj x (f w)) : ∃! i, s(x,f w) ∈ (Q i).2.2.edges := by
    simp only [fun i => (hQ i).2.2 w]
    exact extra w h
  intro e
  induction e using Sym2.inductionOn with
  | _ y z =>
    intro h
    have adj := (G.mem_edgeSet).mp h
    rcases all y with rfl|⟨a,rfl⟩ <;> rcases all z with rfl|⟨b,rfl⟩
    · exact (adj.ne rfl).elim
    · exact incident b adj
    · rw [show s(f a,z)=s(z,f a) from Sym2.eq_swap]
      exact incident a adj.symm
    · rw [← Sym2.map_mk]
      simp only [fun i => (hQ i).2.1 s(a,b)]
      exact old a b adj

/-- An unused endpoint can absorb one new edge. For two distinct
neighbors the two chosen paths must be different. -/
lemma expose (inj : Function.Injective f) (away : ∀ z, f z ≠ x)
    (all : ∀ y, y=x ∨ ∃ w, y=f w)
    (neighbors : ∀ z, G.Adj x (f z) ↔ z=u ∨ z=v)
    (edges : ∀ a b, F.Adj a b ↔ G.Adj (f a) (f b))
    (P : Fin m → Σ a b, F.Walk a b) (paths : ∀ i, (P i).2.2.IsPath)
    (cover : ∀ e ∈ F.edgeSet, ∃! i, e ∈ (P i).2.2.edges)
    (i j : Fin m) (left : (P i).1 = u) (right : (P j).1 = v)
    (same : u=v → i=j) : HasPathDecomposition G m := by
  have hu := (neighbors u).mpr (.inl rfl)
  have hv := (neighbors v).mpr (.inr rfl)
  refine assemble inj away all hu hv P paths (fun _ => False)
    (fun p => p=i ∨ p=j) ?_ ?_ ?_ ?_
  · rintro p (rfl|rfl)
    · exact ⟨id,by rwa [left]⟩
    · exact ⟨id,by rwa [right]⟩
  · intro p a b h _
    exact (edges a b).mp (F.mem_edgeSet.mp ((P p).2.2.edges_subset_edgeSet h))
  · intro a b h
    simp only [false_and,not_false_eq_true,and_true]
    exact cover _ (F.mem_edgeSet.mpr ((edges a b).mpr h))
  · intro w h
    simp only [false_and,or_false]
    rcases (neighbors w).mp h with rfl|rfl
    · refine ⟨i,⟨.inl rfl,left.symm⟩,?_⟩
      rintro p ⟨rfl|rfl,e⟩
      · rfl
      · exact (same (e.trans right)).symm
    · refine ⟨j,⟨.inr rfl,right.symm⟩,?_⟩
      rintro p ⟨rfl|rfl,e⟩
      · exact same (left.symm.trans e.symm)
      · rfl

/-- Only the marked occurrence is subdivided. A second occurrence of
the same edge, when present, stays in the original graph. -/
lemma route (inj : Function.Injective f) (away : ∀ z, f z ≠ x)
    (all : ∀ y, y=x ∨ ∃ w, y=f w)
    (neighbors : ∀ z, G.Adj x (f z) ↔ z=u ∨ z=v)
    (P : Fin m → Σ a b, F.Walk a b) (paths : ∀ i, (P i).2.2.IsPath)
    (i : Fin m) (hit : s(u,v) ∈ (P i).2.2.edges)
    (real : ∀ j a b, s(a,b) ∈ (P j).2.2.edges →
        ¬(j=i ∧ s(a,b)=s(u,v)) → G.Adj (f a) (f b))
    (old : ∀ a b, G.Adj (f a) (f b) →
        ∃! j, s(a,b) ∈ (P j).2.2.edges ∧ ¬(j=i ∧ s(a,b)=s(u,v))) :
    HasPathDecomposition G m := by
  refine assemble inj away all ((neighbors u).mpr (.inl rfl)) ((neighbors v).mpr (.inr rfl))
    P paths (fun j => j=i) (fun _ => False) (by simp) real old ?_
  intro w h
  simp only [false_and,false_or]
  exact ⟨i,⟨⟨rfl,hit⟩,(neighbors w).mp h⟩,fun j hj => hj.1.1⟩

/-- Even order with no vertex of degree at most two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V % 2 = 0 → (∀ x, 3 ≤ (G.neighborSet x).ncard) →
    ∃ m : ℕ, 2*m ≤ Fintype.card V ∧ HasPathDecomposition G m

/-- Odd order with a 3-core. At one prescribed vertex expose a path
start. At two adjacent prescribed vertices either expose both starts,
or allow just their common edge to be covered twice. A trivial path
is permitted and still counts toward the bound. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W), F.Connected →
    Fintype.card W % 2 = 1 →
    ¬ (∀ S : Set W, S.Nonempty → ∃ z ∈ S, (S ∩ F.neighborSet z).ncard ≤ 2) →
    ∀ u v : W, u=v ∨ F.Adj u v →
    ∃ (m : ℕ) (P : Fin m → Σ a b, F.Walk a b),
      2*m ≤ Fintype.card W + 1 ∧ (∀ i, (P i).2.2.IsPath) ∧
      (((∀ e ∈ F.edgeSet, ∃! i, e ∈ (P i).2.2.edges) ∧
        ∃ i j, (P i).1 = u ∧ (P j).1 = v) ∨
       (F.Adj u v ∧ ∃ i, s(u,v) ∈ (P i).2.2.edges ∧
        ∀ e ∈ F.edgeSet, ∃! j, e ∈ (P j).2.2.edges ∧ ¬(j=i ∧ e=s(u,v))))

lemma rooted (h : H2) [Fintype W] (hc : F.Connected) (odd : Fintype.card W % 2 = 1)
    (core : ¬ (∀ S : Set W, S.Nonempty → ∃ z ∈ S, (S ∩ F.neighborSet z).ncard ≤ 2)) (u : W) :
    ∃ (m : ℕ) (P : Fin m → Σ a b, F.Walk a b),
      2*m ≤ Fintype.card W+1 ∧ (∀ i, (P i).2.2.IsPath) ∧
      (∀ e ∈ F.edgeSet, ∃! i, e ∈ (P i).2.2.edges) ∧ ∃ i, (P i).1 = u := by
  obtain ⟨m,P,bound,paths,H⟩ := h W F hc odd core u u (.inl rfl)
  rcases H with ⟨cover,i,j,hi,_⟩|⟨edge,_⟩
  · exact ⟨m,P,bound,paths,cover,i,hi⟩
  · exact (edge.ne rfl).elim

lemma restore (h : H2) [Fintype W] (hc : F.Connected) (odd : Fintype.card W % 2 = 1)
    (core : ¬ (∀ S : Set W, S.Nonempty → ∃ z ∈ S, (S ∩ F.neighborSet z).ncard ≤ 2))
    (inj : Function.Injective f) (away : ∀ z, f z ≠ x)
    (all : ∀ y, y=x ∨ ∃ w, y=f w)
    (neighbors : ∀ z, G.Adj x (f z) ↔ z=u ∨ z=v)
    (link : ∀ a b, F.Adj a b ↔ G.Adj (f a) (f b) ∨ (u ≠ v ∧ s(a,b)=s(u,v))) :
    ∃ m, 2*m ≤ Fintype.card W+1 ∧ HasPathDecomposition G m := by
  classical
  by_cases normal : u=v ∨ G.Adj (f u) (f v)
  · have edges (a b) : F.Adj a b ↔ G.Adj (f a) (f b) := by
      rw [link]
      refine ⟨?_,Or.inl⟩
      rintro (e|⟨ne,same⟩)
      · exact e
      have e := normal.resolve_left ne
      rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e
      · exact e.symm
    obtain ⟨m,P,bound,paths,H⟩ := h W F hc odd core u v (normal.imp_right (edges _ _).mpr)
    refine ⟨m,bound,?_⟩
    rcases H with ⟨cover,i,j,hi,hj⟩|⟨_,i,hit,twice⟩
    · by_cases eq : u=v
      · exact expose inj away all neighbors edges P paths cover i i hi (hi.trans eq) (fun _ => rfl)
      · exact expose inj away all neighbors edges P paths cover i j hi hj (fun e => (eq e).elim)
    · exact route inj away all neighbors P paths i hit
        (fun j a b p _ => (edges _ _).mp (F.mem_edgeSet.mp ((P j).2.2.edges_subset_edgeSet p)))
        (fun a b e => twice _ (F.mem_edgeSet.mpr ((edges a b).mpr e)))
  push Not at normal
  have added : F.Adj u v := (link _ _).mpr (.inr ⟨normal.1,rfl⟩)
  obtain ⟨m,P,bound,paths,cover,_⟩ := rooted h hc odd core u
  obtain ⟨i,hit,uniq⟩ := cover _ (F.mem_edgeSet.mpr added)
  refine ⟨m,bound,route inj away all neighbors P paths i hit ?_ ?_⟩
  · intro j a b e keep
    have adj := F.mem_edgeSet.mp ((P j).2.2.edges_subset_edgeSet e)
    refine ((link a b).mp adj).resolve_right ?_
    rintro ⟨_,eq⟩
    exact keep ⟨uniq j (eq ▸ e),eq⟩
  · intro a b e
    have ne : s(a,b) ≠ s(u,v) := by
      intro eq
      apply normal.2
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e
      · exact e.symm
    simp only [ne,and_false,not_false_eq_true,and_true]
    exact cover _ (F.mem_edgeSet.mpr ((link _ _).mpr (.inl e)))

/-- A witness to the 3-core avoids x and all its old edges survive. -/
lemma transport_core [Fintype W] [Fintype V] (inj : Function.Injective f)
    (all : ∀ y, y=x ∨ ∃ w, y=f w)
    (edges : ∀ a b, G.Adj (f a) (f b) → F.Adj a b)
    (low : (G.neighborSet x).ncard ≤ 2)
    (core : ¬ (∀ S : Set V, S.Nonempty → ∃ z ∈ S, (S ∩ G.neighborSet z).ncard ≤ 2)) :
    ¬ (∀ S : Set W, S.Nonempty → ∃ z ∈ S, (S ∩ F.neighborSet z).ncard ≤ 2) := by
  intro deg
  apply core
  intro S non
  by_cases h : x ∈ S
  · exact ⟨x,h,(Set.ncard_mono Set.inter_subset_right).trans low⟩
  let T := f ⁻¹' S
  have tn : T.Nonempty := by
    obtain ⟨y,hy⟩ := non
    rcases all y with e|⟨w,rfl⟩
    · exact (h (e ▸ hy)).elim
    exact ⟨w,hy⟩
  obtain ⟨w,hw,b⟩ := deg T tn
  refine ⟨f w,hw,?_⟩
  have sub : S ∩ G.neighborSet (f w) ⊆ f '' (T ∩ F.neighborSet w) := by
    rintro y ⟨hy,e⟩
    rcases all y with he|⟨z,rfl⟩
    · exact (h (he ▸ hy)).elim
    exact ⟨z,⟨hy,edges w z e⟩,rfl⟩
  exact (Set.ncard_mono sub).trans ((Set.ncard_image_of_injective _ inj).le.trans b)

/-- Project x to u. Each edge projects to a reachable pair, possibly equal. -/
lemma shortcut_connected (hc : G.Connected) (inj : Function.Injective f)
    (away : ∀ z, f z ≠ x) (all : ∀ y, y=x ∨ ∃ w, y=f w)
    (neighbors : ∀ z, G.Adj x (f z) ↔ z=u ∨ z=v)
    (link : ∀ a b, F.Adj a b ↔ G.Adj (f a) (f b) ∨ (u ≠ v ∧ s(a,b)=s(u,v))) :
    F.Connected := by
  have proj (y : V) : ∃ w, (y=x ∧ w=u) ∨ y=f w := by
    rcases all y with e|⟨z,e⟩
    · exact ⟨u,.inl ⟨e,rfl⟩⟩
    exact ⟨z,.inr e⟩
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice proj
  have left (z) : p (f z)=z := inj ((hp _).resolve_left (fun e => away z e.1)).symm
  have near (w) (edge : G.Adj x (f w)) : F.Reachable u w := by
    rcases (neighbors w).mp edge with e|e
    · rw [e]
    rw [e]
    by_cases eq : u=v
    · rw [eq]
    exact ((link _ _).mpr (.inr ⟨eq,rfl⟩)).reachable
  have adj (a b) (e : G.Adj a b) : F.Reachable (p a) (p b) := by
    rcases hp a with ⟨ha,hpa⟩|ha <;> rcases hp b with ⟨hb,hpb⟩|hb
    · exact (e.ne (ha.trans hb.symm)).elim
    · rw [hpa]
      exact near _ (ha ▸ hb ▸ e)
    · rw [hpb]
      exact (near _ (ha ▸ hb ▸ e.symm)).symm
    · exact ((link _ _).mpr (.inl (ha ▸ hb ▸ e))).reachable
  have go {a b} (w : G.Walk a b) : F.Reachable (p a) (p b) := by
    induction w with
    | nil => exact .rfl
    | cons e _ ih => exact (adj _ _ e).trans ih
  have : Nonempty W := ⟨u⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨w⟩ := hc.preconnected (f a) (f b)
  simpa only [left] using go w

lemma two_neighbors [Fintype V] (hc : G.Connected)
    (low : (G.neighborSet x).ncard ≤ 2)
    (core : ¬ (∀ S : Set V, S.Nonempty → ∃ z ∈ S, (S ∩ G.neighborSet z).ncard ≤ 2)) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ ∀ a, G.Adj x a → a=y ∨ a=z := by
  by_cases h : (G.neighborSet x).ncard = 2
  · obtain ⟨a,b,_,eq⟩ := Set.ncard_eq_two.mp h
    have nb (z) : G.Adj x z ↔ z=a ∨ z=b := by
      rw [← G.mem_neighborSet,eq]
      simp
    exact ⟨a,b,(nb _).mpr (.inl rfl),(nb _).mpr (.inr rfl),fun z => (nb z).mp⟩
  have other : ∃ z, x ≠ z := by
    by_contra! same
    apply core
    intro S non
    obtain ⟨y,hy⟩ := non
    exact ⟨x,(same y).symm ▸ hy,(Set.ncard_mono Set.inter_subset_right).trans low⟩
  obtain ⟨z,ne⟩ := other
  obtain ⟨w⟩ := hc.preconnected x z
  obtain ⟨y,e,_⟩ := w.exists_eq_cons_of_ne ne
  have one : (G.neighborSet x).ncard ≤ 1 := by omega
  exact ⟨y,y,e,e,fun a g => .inl ((Set.ncard_le_one (Set.toFinite _)).mp one a g y e)⟩

/-- Suppress one vertex of degree one or two in the even case.
On an odd graph the single prescribed start already suffices. -/
theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R1.H2 := by
  classical
  intro dense ports V inst G hc core
  by_cases odd : Fintype.card V % 2 = 1
  · obtain ⟨u⟩ := hc.nonempty
    obtain ⟨m,P,bound,paths,cover,_⟩ := rooted ports hc odd core u
    exact ⟨m,bound,P,paths,cover⟩
  by_cases big : ∀ x, 3 ≤ (G.neighborSet x).ncard
  · obtain ⟨m,bound,cover⟩ := dense V G hc (by omega) big
    exact ⟨m,by omega,cover⟩
  push Not at big
  obtain ⟨x,hx⟩ := big
  have low : (G.neighborSet x).ncard ≤ 2 := by omega
  obtain ⟨y,z,hy,hz,hN⟩ := two_neighbors hc low core
  let W := {a : V // a ≠ x}
  let f : W → V := Subtype.val
  let u : W := ⟨y,hy.ne.symm⟩
  let v : W := ⟨z,hz.ne.symm⟩
  have inj : Function.Injective f := Subtype.val_injective
  have away (a : W) : f a ≠ x := a.property
  have all (a : V) : a=x ∨ ∃ w, a=f w := by
    by_cases e : a=x
    · exact .inl e
    exact .inr ⟨⟨a,e⟩,rfl⟩
  have neighbors (a : W) : G.Adj x (f a) ↔ a=u ∨ a=v := by
    constructor
    · intro e
      exact (hN _ e).imp (fun h => inj h) (fun h => inj h)
    rintro (rfl|rfl)
    · exact hy
    · exact hz
  let F : SimpleGraph W := {
    Adj := fun a b => G.Adj (f a) (f b) ∨ (u ≠ v ∧ s(a,b)=s(u,v))
    symm := ⟨by
      intro a b
      rintro (e|⟨ne,eq⟩)
      · exact .inl e.symm
      exact .inr ⟨ne,Sym2.eq_swap.trans eq⟩⟩
    loopless := ⟨by
      intro a
      rintro (e|⟨ne,eq⟩)
      · exact e.ne rfl
      rcases Sym2.eq_iff.mp eq with ⟨h,k⟩|⟨h,k⟩
      · exact ne (h.symm.trans k)
      · exact ne (k.symm.trans h)⟩ }
  have link (a b) : F.Adj a b ↔ G.Adj (f a) (f b) ∨ (u ≠ v ∧ s(a,b)=s(u,v)) := Iff.rfl
  have conn := shortcut_connected hc inj away all neighbors link
  have keep := transport_core inj all (F := F)
    (fun a b e => (link a b).mpr (.inl e)) low core
  have card : Fintype.card W + 1 = Fintype.card V := by
    have one : Fintype.card {a : V // a=x} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨x,rfl⟩,fun a => Subtype.ext a.property⟩
    have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
    have sub : Fintype.card W = Fintype.card V - Fintype.card {a : V // a=x} :=
      Fintype.card_subtype_compl (fun a => a=x)
    omega
  obtain ⟨m,bound,cover⟩ := restore ports conn (by omega) keep inj away all neighbors link
  exact ⟨m,by omega,cover⟩

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R2
