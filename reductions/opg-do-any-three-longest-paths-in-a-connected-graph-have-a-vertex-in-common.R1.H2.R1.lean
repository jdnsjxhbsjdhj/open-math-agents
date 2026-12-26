import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1

/-!
# Reducing a counterexample to the union of three paths
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R1
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
open SimpleGraph
open Classical

/-- Normalize the possible counterexample to a graph exactly covered by three
longest paths and of degree at most four. The injective homomorphism preserves
the original branch when the union itself becomes bipartite. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ {a b c d e f : V} (P : G.Walk a b) (Q : G.Walk c d) (R : G.Walk e f),
    IsLongestPath P → IsLongestPath Q → IsLongestPath R →
    P.toSubgraph ⊔ Q.toSubgraph ⊔ R.toSubgraph = ⊤ →
    (∀ x, (G.neighborSet x).ncard ≤ 4 ∧
      (x ∈ [a,b,c,d,e,f] → (G.neighborSet x).ncard ≤ 3)) →
    (3*(P.length+1)≤2*Fintype.card V ∧ ¬G.Adj a b ∧ ¬G.Adj c d ∧ ¬G.Adj e f) →
    (∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (i : G →g K),
      Function.Injective i ∧ K.Connected ∧ ¬ K.IsTree ∧ ¬ K.IsBipartite ∧
      IsLongestPath (P.map i) ∧ IsLongestPath (Q.map i) ∧ IsLongestPath (R.map i)) →
    ∃ x, x ∈ P.support ∧ x ∈ Q.support ∧ x ∈ R.support

/-- In the exact union subgraph the same ordered paths remain longest and
cover every edge and vertex. Their supports project to the original lists. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ {a b c d e f : V} (P : G.Walk a b) (Q : G.Walk c d) (R : G.Walk e f),
    IsLongestPath P → IsLongestPath Q → IsLongestPath R →
    let U := P.toSubgraph ⊔ Q.toSubgraph ⊔ R.toSubgraph
    U.coe.Connected ∧ ∃ (a' b' c' d' e' f' : U.verts)
      (P' : U.coe.Walk a' b') (Q' : U.coe.Walk c' d') (R' : U.coe.Walk e' f'),
      P'.toSubgraph ⊔ Q'.toSubgraph ⊔ R'.toSubgraph = ⊤ ∧
      IsLongestPath P' ∧ IsLongestPath Q' ∧ IsLongestPath R' ∧
      IsLongestPath (P'.map U.hom) ∧ IsLongestPath (Q'.map U.hom) ∧ IsLongestPath (R'.map U.hom) ∧
      P'.support.map U.hom = P.support ∧ Q'.support.map U.hom = Q.support ∧
        R'.support.map U.hom = R.support

/-- Off its support a trace supplies no neighbors. -/
theorem off_trace {V : Type} {G : SimpleGraph V} {a b x : V} (P : G.Walk a b)
    (absent : x ∉ P.support) : P.toSubgraph.neighborSet x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y h
  exact absent (P.mem_verts_toSubgraph.mp (P.toSubgraph.edge_vert h))

/-- At either endpoint a trace supplies at most one neighbor. -/
theorem endpoint_trace {V : Type} {G : SimpleGraph V} {a b x : V} {P : G.Walk a b}
    (hp : P.IsPath) (endpoint : x=a ∨ x=b) :
    (P.toSubgraph.neighborSet x).ncard ≤ 1 := by
  by_cases emptyWalk : P.Nil
  · have empty : P.toSubgraph.neighborSet x=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y h
      exact Walk.not_nil_of_adj_toSubgraph h emptyWalk
    simp [empty]
  rcases endpoint with rfl|rfl
  · simp [hp.neighborSet_toSubgraph_startpoint emptyWalk]
  · simp [hp.neighborSet_toSubgraph_endpoint emptyWalk]

theorem trace_degree {V : Type} {G : SimpleGraph V} {a b : V} {P : G.Walk a b}
    (hp : P.IsPath) (x : V) : (P.toSubgraph.neighborSet x).ncard ≤ 2 := by
  by_cases yes : x ∈ P.support
  · obtain ⟨j,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp yes
    by_cases za : j=0
    · have start : x=a := by simpa [za] using eq.symm
      exact (endpoint_trace hp (Or.inl start)).trans (by decide)
    by_cases zb : j=P.length
    · have last : x=b := by simpa [zb] using eq.symm
      exact (endpoint_trace hp (Or.inr last)).trans (by decide)
    rw [←eq,hp.ncard_neighborSet_toSubgraph_internal_eq_two za (by omega)]
  · simp [off_trace P yes]

/-- The entire vertex degree is at most four, and each of the six path
endpoints has degree at most three. -/
theorem degree_caps {V : Type} [Fintype V] {G : SimpleGraph V} {a b c d e f : V}
    {P : G.Walk a b} {Q : G.Walk c d} {R : G.Walk e f}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath)
    (cover : P.toSubgraph ⊔ Q.toSubgraph ⊔ R.toSubgraph = ⊤)
    (miss : ¬ ∃ x, x ∈ P.support ∧ x ∈ Q.support ∧ x ∈ R.support) (x : V) :
    (G.neighborSet x).ncard ≤ 4 ∧ (x ∈ [a,b,c,d,e,f] → (G.neighborSet x).ncard ≤ 3) := by
  classical
  let A := P.toSubgraph.neighborSet x
  let B := Q.toSubgraph.neighborSet x
  let C := R.toSubgraph.neighborSet x
  have union : G.neighborSet x = A ∪ B ∪ C := by
    change (⊤ : G.Subgraph).neighborSet x=_
    rw [←cover,Subgraph.neighborSet_sup,Subgraph.neighborSet_sup]
  have total : (G.neighborSet x).ncard ≤ A.ncard+B.ncard+C.ncard := by
    rw [union]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have ca := trace_degree hP x
  have cb := trace_degree hQ x
  have cc := trace_degree hR x
  change A.ncard≤2 at ca; change B.ncard≤2 at cb; change C.ncard≤2 at cc
  have alt : x∉P.support ∨ x∉Q.support ∨ x∉R.support := by
    by_contra! h; exact miss ⟨x,h⟩
  have zero {u v : V} (T : G.Walk u v) (hm : x∉T.support) :
      (T.toSubgraph.neighborSet x).ncard=0 := by simp [off_trace T hm]
  have zP (h : x∉P.support) : A.ncard=0 := zero P h
  have zQ (h : x∉Q.support) : B.ncard=0 := zero Q h
  have zR (h : x∉R.support) : C.ncard=0 := zero R h
  constructor
  · rcases alt with h|h|h
    · have := zP h; omega
    · have := zQ h; omega
    · have := zR h; omega
  · intro ep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ep
    have ends {u v : V} (T : G.Walk u v) (h : x=u ∨ x=v) : x∈T.support := by
      rcases h with rfl|rfl
      · exact T.start_mem_support
      · exact T.end_mem_support
    have ep' : (x=a ∨ x=b) ∨ (x=c ∨ x=d) ∨ (x=e ∨ x=f) := by tauto
    rcases ep' with h|h|h
    · have cap : A.ncard≤1 := endpoint_trace hP h
      have live := ends P h
      rcases alt with h|h|h
      · contradiction
      · have := zQ h; omega
      · have := zR h; omega
    · have cap : B.ncard≤1 := endpoint_trace hQ h
      have live := ends Q h
      rcases alt with h|h|h
      · have := zP h; omega
      · contradiction
      · have := zR h; omega
    · have cap : C.ncard≤1 := endpoint_trace hR h
      have live := ends R h
      rcases alt with h|h|h
      · have := zP h; omega
      · have := zQ h; omega
      · contradiction

/-- Three supports of equal maximal length count every vertex at most twice
in a counterexample. Here length counts edges. -/
theorem size_bound {V : Type} [Fintype V] {G : SimpleGraph V} {a b c d e f : V}
    {P : G.Walk a b} {Q : G.Walk c d} {R : G.Walk e f}
    (hp : IsLongestPath P) (hq : IsLongestPath Q) (hr : IsLongestPath R)
    (miss : ¬ ∃ x, x ∈ P.support ∧ x ∈ Q.support ∧ x ∈ R.support) :
    3*(P.length+1)≤2*Fintype.card V := by
  classical
  have card {u w : V} (T : G.Walk u w) (ht : T.IsPath) :
      (∑ x : V, if x∈T.support then 1 else 0 : ℕ)=T.length+1 := by
    have eq : Finset.univ.filter (fun x => x∈T.support)=T.support.toFinset := by ext; simp
    rw [Finset.sum_boole,eq,List.toFinset_card_of_nodup ht.support_nodup,T.length_support]
    simp
  have point (x : V) : (if x∈P.support then 1 else 0)+(if x∈Q.support then 1 else 0)+
      (if x∈R.support then 1 else 0)≤(2:ℕ) := by
    split_ifs <;> first | omega | exact (miss ⟨x,by assumption,by assumption,by assumption⟩).elim
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => point x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,card P hp.1,card Q hq.1,card R hr.1] at bound
  have eqQ := le_antisymm (hp.2 _ _ _ hq.1) (hq.2 _ _ _ hp.1)
  have eqR := le_antisymm (hp.2 _ _ _ hr.1) (hr.2 _ _ _ hp.1)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,eqQ,eqR] at bound
  omega

/-- Extending a longest path by one vertex is impossible at either end. -/
theorem neighbors_of_ends {V : Type} {G : SimpleGraph V} {a b : V} {P : G.Walk a b}
    (hp : IsLongestPath P) {x : V} (adj : G.Adj a x ∨ G.Adj b x) : x∈P.support := by
  by_contra outside
  rcases adj with h|h
  · have ext := hp.2 _ _ (P.cons h.symm) (hp.1.cons outside)
    simp at ext
  · have out : x ∉ P.reverse.support := by simpa only [Walk.support_reverse,List.mem_reverse] using outside
    have ext := hp.2 _ _ (P.reverse.cons h.symm) (hp.1.reverse.cons out)
    simp at ext

/-- In a connected graph, adjacent ends of a longest path imply its support
is spanning. Closing it gives a cycle which can be opened at any vertex. -/
theorem spanning_of_end_adj {V : Type} {G : SimpleGraph V} (conn : G.Connected)
    {a b : V} (P : G.Walk a b) (hp : IsLongestPath P) (endEdge : G.Adj b a) :
    ∀ x : V, x ∈ P.support := by
  classical
  have closed {x y : V} (hx : x∈P.support) (adj : G.Adj x y) : y∈P.support := by
    by_cases long : 2≤P.length
    · let C := P.cons endEdge
      have cycle : C.IsCycle := by
        apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        exact ⟨by simpa [C] using hp.1,by simp [C]; omega⟩
      have inc : ∀ z, z∈C.support ↔ z∈P.support := by
        intro z; change z∈b::P.support ↔ _
        simp only [List.mem_cons]; constructor
        · rintro (rfl|h); exact P.end_mem_support; exact h
        · exact Or.inr
      have xc := (inc _).mpr hx
      let Z := C.rotate x xc
      have zcyc : Z.IsCycle := (Walk.isCycle_rotate (c:=C) (u:=x) (hu:=xc)).mpr cycle
      let T := Z.dropLast
      have len : T.length=P.length := by
        simp [T,Z,C]
      have best : IsLongestPath T := ⟨zcyc.isPath_dropLast,fun _ _ t ht => len ▸ hp.2 _ _ t ht⟩
      have on := neighbors_of_ends best (Or.inl adj)
      change y ∈ Z.dropLast.support at on
      rw [Z.support_dropLast zcyc.not_nil] at on
      exact (inc _).mp ((C.mem_support_rotate_iff x xc).mp (List.mem_of_mem_dropLast on))
    · obtain ⟨k,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases zero : k=0
      · have ex : x=a := by simpa [zero] using eq.symm
        exact neighbors_of_ends hp (Or.inl (ex ▸ adj))
      · have last : k=P.length := by omega
        have ex : x=b := by simpa [last] using eq.symm
        exact neighbors_of_ends hp (Or.inr (ex ▸ adj))
  have along {u v : V} (W : G.Walk u v) (start : u∈P.support) : v∈P.support := by
    induction W with
    | nil => exact start
    | cons h tail ih => exact ih (closed start h)
  intro x
  obtain ⟨q⟩ := conn a x
  exact along q P.start_mem_support



theorem no_endpoint_edge {V : Type} [Fintype V] {G : SimpleGraph V} (conn : G.Connected)
    {a b : V} (P : G.Walk a b) (hp : IsLongestPath P)
    (small : 3*(P.length+1)≤2*Fintype.card V) : ¬ G.Adj a b := by
  classical
  intro adj
  have all := spanning_of_end_adj conn P hp adj.symm
  have exactSet : P.support.toFinset=Finset.univ := by ext x; simpa using all x
  have card := congrArg Finset.card exactSet
  rw [List.toFinset_card_of_nodup hp.1.support_nodup,P.length_support,Finset.card_univ] at card
  omega

/-- The ambient witness makes the normalized open statement necessary as
well as sufficient for the branch. -/
theorem normalized_of_target (target : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1.H2) :
    H1 := by
  intro V _ G _ a b c d e f P Q R _ _ _ _ _ _ witness
  obtain ⟨W,_,K,i,inj,conn,nt,nb,lp,lq,lr⟩ := witness
  obtain ⟨v,vp,vq,vr⟩ := target W K conn nt nb _ _ _ _ _ _ _ _ _ lp lq lr
  simp only [Walk.support_map,List.mem_map] at vp vq vr
  obtain ⟨x,hx,ex⟩ := vp
  obtain ⟨y,hy,ey⟩ := vq
  obtain ⟨z,hz,ez⟩ := vr
  exact ⟨x,hx,inj (ey.trans ex.symm) ▸ hy,inj (ez.trans ex.symm) ▸ hz⟩

theorem main : H1 → H2 → OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1.H2 := by
  classical
  intro localCase norm V inst G conn nt nb a b c d e f P Q R hp hq hr
  let U := P.toSubgraph ⊔ Q.toSubgraph ⊔ R.toSubgraph
  obtain ⟨cu,a',b',c',d',e',f',P',Q',R',cover,p',q',r',pI,qI,rI,sp,sq,sr⟩ :=
    norm V G conn P Q R hp hq hr
  have transfer : (∃ x, x ∈ P'.support ∧ x ∈ Q'.support ∧ x ∈ R'.support) →
      ∃ x, x ∈ P.support ∧ x ∈ Q.support ∧ x ∈ R.support := by
    rintro ⟨x,xp,xq,xr⟩
    refine ⟨U.hom x,?_,?_,?_⟩
    · rw [←sp]; exact List.mem_map_of_mem xp
    · rw [←sq]; exact List.mem_map_of_mem xq
    · rw [←sr]; exact List.mem_map_of_mem xr
  by_contra absent
  have degs := degree_caps p'.1 q'.1 r'.1 cover (fun h => absent (transfer h))
  let _ : Fintype U.verts := Fintype.ofFinite _
  have budget := size_bound p' q' r' (fun h => absent (transfer h))
  have qlen := le_antisymm (p'.2 _ _ _ q'.1) (q'.2 _ _ _ p'.1)
  have rlen := le_antisymm (p'.2 _ _ _ r'.1) (r'.2 _ _ _ p'.1)
  have endpoints := And.intro (no_endpoint_edge cu P' p' budget)
    (And.intro (no_endpoint_edge cu Q' q' (by rwa [qlen]))
      (no_endpoint_edge cu R' r' (by rwa [rlen])))
  have witness := localCase U.verts U.coe cu P' Q' R' p' q' r' cover degs ⟨budget,endpoints⟩
    ⟨V,inst,G,U.hom,U.hom_injective,conn,nt,nb,pI,qI,rI⟩
  exact absent (transfer witness)


end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R1
