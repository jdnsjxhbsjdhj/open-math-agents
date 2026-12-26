import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R1

/-!
# Exact union of the three longest paths
-/
-- Credit: @ihor-sokoliuk
namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R1
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
open SimpleGraph
open Classical

/- Adapted from the private two-path intersection proof of parent R1, PR 116681. -/
private lemma append_isPath_of_disjoint_tail {V : Type} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (hp : p.IsPath) (q : G.Walk b c) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  rw [List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hxq heq
  subst heq
  have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxb : x = b := hinter x hxp hxq_mem
  subst hxb
  have hnd := hq.support_nodup
  have hq_sup : q.support = x :: q.support.tail := by cases q <;> rfl
  rw [hq_sup, List.nodup_cons] at hnd
  exact hnd.1 hxq

theorem two_longest_paths_inter {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {a₁ b₁ a₂ b₂ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (hp₁ : IsLongestPath p₁) (hp₂ : IsLongestPath p₂) :
    ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support := by
  by_contra hdisj
  have hdisj' : ∀ x, x ∈ p₁.support → x ∉ p₂.support := fun x hx1 hx2 => hdisj ⟨x, hx1, hx2⟩
  have hex_k : ∃ k : ℕ, ∃ u ∈ p₁.support, ∃ v ∈ p₂.support,
      ∃ q : G.Walk u v, q.IsPath ∧ q.length = k := by
    obtain ⟨q₀⟩ := hconn a₁ a₂
    exact ⟨(q₀.toPath : G.Walk a₁ a₂).length, a₁, p₁.start_mem_support, a₂, p₂.start_mem_support,
      q₀.toPath, q₀.toPath.2, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨u, hu, v, hv, q, hq_path, hq_len⟩ := Nat.find_spec hex_k
  have hq_min1 : ∀ x ∈ q.support, x ∈ p₁.support → x = u := by
    intro x hxq hxp1
    by_contra hxu
    let q' := q.dropUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : (q.takeUntil x hxq).length + q'.length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.takeUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.takeUntil x hxq).length = 0 := by omega
        exact hxu (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
      omega
    exact Nat.find_min hex_k hq'_lt ⟨x, hxp1, v, hv, q', hq_path.dropUntil hxq, rfl⟩
  have hq_min2 : ∀ x ∈ q.support, x ∈ p₂.support → x = v := by
    intro x hxq hxp2
    by_contra hxv
    let q' := q.takeUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : q'.length + (q.dropUntil x hxq).length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.dropUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.dropUntil x hxq).length = 0 := by omega
        exact hxv (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
      omega
    exact Nat.find_min hex_k hq'_lt ⟨u, hu, x, hxp2, q', hq_path.takeUntil hxq, rfl⟩
  have huv_ne : u ≠ v := fun heq => hdisj' u hu (heq ▸ hv)
  have hq_pos : 1 ≤ q.length := by
    by_contra h0
    have hlen0 : q.length = 0 := by omega
    exact huv_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
  have hsum1 : (p₁.takeUntil u hu).length + (p₁.dropUntil u hu).length = p₁.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₁ hu]
  have hsum2 : (p₂.takeUntil v hv).length + (p₂.dropUntil v hv).length = p₂.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₂ hv]
  obtain ⟨a₁', p₁', hp₁'_path, hp₁'_sub, hp₁'_len⟩ :
      ∃ (a₁' : V) (p₁' : G.Walk a₁' u),
        p₁'.IsPath ∧ p₁'.support ⊆ p₁.support ∧ p₁.length ≤ 2 * p₁'.length := by
    by_cases hle : (p₁.dropUntil u hu).length ≤ (p₁.takeUntil u hu).length
    · exact ⟨a₁, p₁.takeUntil u hu, hp₁.1.takeUntil hu,
        SimpleGraph.Walk.support_takeUntil_subset_support p₁ hu, by omega⟩
    · exact ⟨b₁, (p₁.dropUntil u hu).reverse, (hp₁.1.dropUntil hu).reverse,
        fun x hx => SimpleGraph.Walk.support_dropUntil_subset_support p₁ hu
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
  obtain ⟨b₂', p₂', hp₂'_path, hp₂'_sub, hp₂'_len⟩ :
      ∃ (b₂' : V) (p₂' : G.Walk v b₂'),
        p₂'.IsPath ∧ p₂'.support ⊆ p₂.support ∧ p₂.length ≤ 2 * p₂'.length := by
    by_cases hle : (p₂.dropUntil v hv).length ≤ (p₂.takeUntil v hv).length
    · exact ⟨a₂, (p₂.takeUntil v hv).reverse, (hp₂.1.takeUntil hv).reverse,
        fun x hx => SimpleGraph.Walk.support_takeUntil_subset_support p₂ hv
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
    · exact ⟨b₂, p₂.dropUntil v hv, hp₂.1.dropUntil hv,
        SimpleGraph.Walk.support_dropUntil_subset_support p₂ hv, by omega⟩
  have h1q : (p₁'.append q).IsPath :=
    append_isPath_of_disjoint_tail p₁' hp₁'_path q hq_path
      (fun x hxp hxq => hq_min1 x hxq (hp₁'_sub hxp))
  have h1q2 : ((p₁'.append q).append p₂').IsPath := by
    apply append_isPath_of_disjoint_tail (p₁'.append q) h1q p₂' hp₂'_path
    intro x hx1q hxp2
    have hxp2' : x ∈ p₂.support := hp₂'_sub hxp2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1q with hxp1 | hxq
    · exact absurd hxp2' (hdisj' x (hp₁'_sub hxp1))
    · exact hq_min2 x hxq hxp2'
  have hle1 : ((p₁'.append q).append p₂').length ≤ p₁.length := hp₁.2 _ _ _ h1q2
  have hlen_eq : p₁.length = p₂.length :=
    le_antisymm (hp₂.2 _ _ _ hp₁.1) (hp₁.2 _ _ _ hp₂.1)
  simp only [SimpleGraph.Walk.length_append] at hle1
  omega

/-- Lift a walk to a subgraph containing all of its edges and vertices.
Projection recovers the original walk itself. -/
theorem lift_trace {V : Type} {G : SimpleGraph V} {a b : V} (P : G.Walk a b)
    (U : G.Subgraph) (h : P.toSubgraph≤U) :
    ∃ q : U.coe.Walk ⟨a,h.1 P.start_mem_verts_toSubgraph⟩ ⟨b,h.1 P.end_mem_verts_toSubgraph⟩,
      q.map U.hom=P := by
  refine ⟨P.mapToSubgraph.map (Subgraph.inclusion h),?_⟩
  exact (Walk.map_map ..).trans P.map_mapToSubgraph_hom

theorem longest_of_image {V W : Type} {G : SimpleGraph V} {K : SimpleGraph W}
    (i : G →g K) (inj : Function.Injective i) {a b : V} (q : G.Walk a b)
    (long : IsLongestPath (q.map i)) : IsLongestPath q := by
  refine ⟨long.1.of_map,?_⟩
  intro c d r path
  simpa using long.2 _ _ (r.map i) (path.map inj)

theorem all_of_full_image {V : Type} {G : SimpleGraph V} (U : G.Subgraph)
    (L : U.coe.Subgraph) (full : L.map U.hom=U) : L=⊤ := by
  apply top_unique
  constructor
  · intro x _
    have mem : U.hom x ∈ (L.map U.hom).verts := by rw [full]; exact x.2
    obtain ⟨u,hu,eq⟩ := mem
    exact (U.hom_injective eq) ▸ hu
  · intro x y h
    have edge : (L.map U.hom).Adj (U.hom x) (U.hom y) := by rw [full]; exact h
    obtain ⟨u,v,adj,eu,ev⟩ := edge
    exact U.hom_injective eu ▸ U.hom_injective ev ▸ adj

theorem normalize : H2 := by
  intro V _ G conn a b c d e f P Q R hp hq hr U
  have hP : P.toSubgraph≤U := le_trans le_sup_left le_sup_left
  have hQ : Q.toSubgraph≤U := le_trans le_sup_right le_sup_left
  have hR : R.toSubgraph≤U := le_sup_right
  obtain ⟨s,ps,qs⟩ := two_longest_paths_inter G conn P Q hp hq
  obtain ⟨t,pt,rt⟩ := two_longest_paths_inter G conn P R hp hr
  have pc := P.toSubgraph_connected.preconnected
  have qc := Q.toSubgraph_connected.preconnected
  have rc := R.toSubgraph_connected.preconnected
  have pq := Subgraph.connected_sup pc qc ⟨s,P.mem_verts_toSubgraph.mpr ps,Q.mem_verts_toSubgraph.mpr qs⟩
  have all : U.Connected := Subgraph.connected_sup pq.preconnected rc
    ⟨t,Or.inl (P.mem_verts_toSubgraph.mpr pt),R.mem_verts_toSubgraph.mpr rt⟩
  obtain ⟨x,ex⟩ := lift_trace P U hP
  obtain ⟨y,ey⟩ := lift_trace Q U hQ
  obtain ⟨z,ez⟩ := lift_trace R U hR
  have xp : IsLongestPath (x.map U.hom) := by rw [ex]; exact hp
  have yp : IsLongestPath (y.map U.hom) := by rw [ey]; exact hq
  have zp : IsLongestPath (z.map U.hom) := by rw [ez]; exact hr
  have full : (x.toSubgraph ⊔ y.toSubgraph ⊔ z.toSubgraph).map U.hom=U := by
    rw [Subgraph.map_sup,Subgraph.map_sup,←Walk.toSubgraph_map,←Walk.toSubgraph_map,
      ←Walk.toSubgraph_map,ex,ey,ez]
    exact rfl
  refine ⟨all.coe,_,_,_,_,_,_,x,y,z,all_of_full_image U _ full,
    longest_of_image _ U.hom_injective _ xp,longest_of_image _ U.hom_injective _ yp,
    longest_of_image _ U.hom_injective _ zp,xp,yp,zp,?_,?_,?_⟩
  · exact (Walk.support_map ..).symm.trans (congrArg Walk.support ex)
  · exact (Walk.support_map ..).symm.trans (congrArg Walk.support ey)
  · exact (Walk.support_map ..).symm.trans (congrArg Walk.support ez)

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R1

theorem OMA.solution : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R1.H2 := OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1_H2_R1.normalize
