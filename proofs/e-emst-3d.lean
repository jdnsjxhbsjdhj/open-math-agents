import OMAStatements.S_e_emst_3d
import Mathlib

namespace OMA.S_e_emst_3d

open scoped BigOperators

/-! ### Section 1: Tree Cut-Swap Lemma and Fundamental Cut Property -/

private lemma edgeDist_mk {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) (u v : Fin n) :
    edgeDist P s(u, v) = dist (P u) (P v) := rfl

private lemma not_reachable_after_deleteEdge {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) {u v : Fin n} (huv : T.Adj u v) :
    ¬ (T.deleteEdges {s(u, v)}).Reachable u v := by
  intro ⟨p⟩
  let q := p.toPath
  let r : T.Walk u v := q.1.mapLe (SimpleGraph.deleteEdges_le {s(u, v)})
  have hr_supp : r.support = q.1.support := by
    simp [r, SimpleGraph.Walk.mapLe]
  have hr_edges : r.edges = q.1.edges := by
    simp [r, SimpleGraph.Walk.mapLe]
  have hnotmem : s(v, u) ∉ r.edges := by
    rw [hr_edges]
    intro hmem
    have hadj : (T.deleteEdges {s(u, v)}).Adj v u := q.1.edges_subset_edgeSet hmem
    have : ¬ (T.deleteEdges {s(u, v)}).Adj v u := by
      simp [Sym2.eq_swap]
    exact this hadj
  have hr_edges_nodup : r.edges.Nodup := by
    rw [hr_edges]; exact q.2.edges_nodup
  have hr_supp_nodup : r.support.Nodup := by
    rw [hr_supp]; exact q.2.support_nodup
  let c : T.Walk v v := SimpleGraph.Walk.cons huv.symm r
  have hc : c.IsCycle :=
    ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hr_edges_nodup⟩⟩,
      by intro h; simp only [c] at h; cases h⟩, hr_supp_nodup⟩
  exact hT.isAcyclic c hc

private lemma reachable_u_or_v_after_deleteEdge {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) {u v : Fin n} (huv : T.Adj u v) (w : Fin n) :
    (T.deleteEdges {s(u, v)}).Reachable u w ∨ (T.deleteEdges {s(u, v)}).Reachable v w := by
  obtain ⟨p⟩ := hT.connected u w
  let q := p.toPath
  have hq_path : q.1.IsPath := q.2
  by_cases hmem : s(u, v) ∈ q.1.edges
  · have hcases : ∀ {x y : Fin n} (r : T.Walk x y), r.IsPath → s(u, v) ∈ r.edges →
        (T.deleteEdges {s(u, v)}).Reachable u y ∨ (T.deleteEdges {s(u, v)}).Reachable v y := by
      intro x y r hr hmem_r
      induction r with
      | nil => simp at hmem_r
      | @cons a b c hab rest ih =>
        have hnodup : (SimpleGraph.Walk.cons hab rest).edges.Nodup := hr.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_r
        rcases hmem_r with hfirst | htail
        · have hrest_notmem : s(u, v) ∉ rest.edges := by
            rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
            rw [← hfirst] at hnodup
            exact hnodup.1
          have hreach_bc : (T.deleteEdges {s(u, v)}).Reachable b c := by
            refine ⟨rest.transfer (T.deleteEdges {s(u, v)}) ?_⟩
            intro e he
            have hne : e ≠ s(u, v) := fun h => hrest_notmem (h ▸ he)
            rw [SimpleGraph.edgeSet_deleteEdges]
            exact ⟨rest.edges_subset_edgeSet he, by simp [hne]⟩
          have hb_eq : b = u ∨ b = v := by
            have : b ∈ s(a, b) := Sym2.mem_mk_right a b
            rw [← hfirst] at this
            simpa [Sym2.mem_iff] using this
          rcases hb_eq with rfl | rfl
          · exact Or.inl hreach_bc
          · exact Or.inr hreach_bc
        · exact ih hr.of_cons htail
    exact hcases q.1 hq_path hmem
  · left
    refine ⟨q.1.transfer (T.deleteEdges {s(u, v)}) ?_⟩
    intro e he
    have hne : e ≠ s(u, v) := fun h => hmem (h ▸ he)
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨q.1.edges_subset_edgeSet he, by simp [hne]⟩

private lemma split_walk_at_added_edge {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (hab : a ≠ b) :
    ∀ {x y : Fin n} (w : (G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Walk x y),
      w.edges.Nodup → s(a, b) ∈ w.edges →
      (G.Reachable x a ∧ G.Reachable b y) ∨ (G.Reachable x b ∧ G.Reachable a y) := by
  intro x y w hnodup hmem
  induction w with
  | nil => simp at hmem
  | @cons p q r hpq rest ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with hfirst | htail
    · have hnotmem : s(a, b) ∉ rest.edges := by
        intro h
        exact hnodup.1 (Eq.subst (motive := fun e => e ∈ rest.edges) hfirst h)
      have hreach_qr : G.Reachable q r := by
        refine ⟨rest.transfer G ?_⟩
        intro e he
        have hne : e ≠ s(a, b) := fun h => hnotmem (h ▸ he)
        have hmem_sup := rest.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_sup, Set.mem_union] at hmem_sup
        rcases hmem_sup with hG | hF
        · exact hG
        · rw [SimpleGraph.edgeSet_fromEdgeSet] at hF
          exact absurd hF.1 (by simp [hne])
      have hpq_cases : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
        simpa [Sym2.eq_iff] using hfirst.symm
      rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hreach_qr⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hreach_qr⟩
    · have hne : s(p, q) ≠ s(a, b) := fun h => hnodup.1 (by rw [h]; exact htail)
      have hpq_G : G.Adj p q := by
        rcases hpq with hG | hF
        · exact hG
        · exfalso
          rw [SimpleGraph.fromEdgeSet_adj] at hF
          exact hne hF.1
      have hreach_pq : G.Reachable p q := hpq_G.reachable
      rcases ih hnodup.2 htail with ⟨hqa, hbr⟩ | ⟨hqb, har⟩
      · exact Or.inl ⟨hreach_pq.trans hqa, hbr⟩
      · exact Or.inr ⟨hreach_pq.trans hqb, har⟩

private lemma swap_isTree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {u v a b : Fin n} (huv : T.Adj u v)
    (ha : (T.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (T.deleteEdges {s(u, v)}).Reachable v b) :
    ((T.deleteEdges {s(u, v)}) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsTree := by
  set T' := T.deleteEdges {s(u, v)}
  set Tswap := T' ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hnot_uv : ¬ T'.Reachable u v := not_reachable_after_deleteEdge hT huv
  have hnot_ab : ¬ T'.Reachable a b := fun hab => hnot_uv (ha.trans (hab.trans hb.symm))
  have hab_ne : a ≠ b := fun h => hnot_ab (h ▸ SimpleGraph.Reachable.refl a)
  have hconn : Tswap.Connected := by
    have hle : T' ≤ Tswap := le_sup_left
    have h_ab : Tswap.Adj a b := Or.inr ⟨rfl, hab_ne⟩
    have h_uv : Tswap.Reachable u v :=
      (ha.mono hle).trans (h_ab.reachable.trans (hb.mono hle).symm)
    have h_all : ∀ w : Fin n, Tswap.Reachable u w := by
      intro w
      rcases reachable_u_or_v_after_deleteEdge hT huv w with huw | hvw
      · exact huw.mono hle
      · exact h_uv.trans (hvw.mono hle)
    have : Nonempty (Fin n) := ⟨u⟩
    refine ⟨fun x y => (h_all x).symm.trans (h_all y)⟩
  have hacyc : Tswap.IsAcyclic := by
    intro x c hc
    by_cases hmem : s(a, b) ∈ c.edges
    · rcases split_walk_at_added_edge hab_ne c hc.edges_nodup hmem with ⟨hxa, hbx⟩ | ⟨hxb, hax⟩
      · exact hnot_ab (hxa.symm.trans hbx.symm)
      · exact hnot_ab (hax.trans hxb)
    · let c' : T.Walk x x := c.transfer T (by
        intro e he
        have hne : e ≠ s(a, b) := fun h => hmem (h ▸ he)
        have hmem_sup := c.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_sup, Set.mem_union] at hmem_sup
        rcases hmem_sup with hT' | hF
        · exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) hT'
        · rw [SimpleGraph.edgeSet_fromEdgeSet] at hF
          exact absurd hF.1 (by simp [hne]))
      have hc' : c'.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · rw [SimpleGraph.Walk.edges_transfer]; exact hc.edges_nodup
        · intro hnil
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ =>
            simp only [c', SimpleGraph.Walk.transfer] at hnil
            cases hnil
        · rw [SimpleGraph.Walk.support_transfer]; exact hc.support_nodup
      exact hT.isAcyclic c' hc'
  exact ⟨hconn, hacyc⟩

private lemma emst_cut_property {d n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin d)}
    {T : SimpleGraph (Fin n)} (hEMST : IsEMST P T)
    {u v a b : Fin n} (huv : T.Adj u v)
    (ha : (T.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (T.deleteEdges {s(u, v)}).Reachable v b) :
    dist (P u) (P v) ≤ dist (P a) (P b) := by
  classical
  set T' := T.deleteEdges {s(u, v)}
  set Tswap := T' ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hnot_uv : ¬ T'.Reachable u v := not_reachable_after_deleteEdge hEMST.1 huv
  have hnot_ab : ¬ T'.Reachable a b := fun hab => hnot_uv (ha.trans (hab.trans hb.symm))
  have hab_ne : a ≠ b := fun h => hnot_ab (h ▸ SimpleGraph.Reachable.refl a)
  have hTswap_tree : Tswap.IsTree := swap_isTree hEMST.1 huv ha hb
  have hle : totalWeight P T ≤ totalWeight P Tswap := hEMST.2 Tswap hTswap_tree
  have huv_mem : s(u, v) ∈ T.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact huv
  have hab_notmem : s(a, b) ∉ T.edgeFinset.erase s(u, v) := by
    intro hmem
    rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset] at hmem
    have hadj' : T'.Adj a b := ⟨hmem.2, by simp [hmem.1]⟩
    exact hnot_ab hadj'.reachable
  have hW_swap : totalWeight P Tswap =
      edgeDist P s(a, b) + ∑ e ∈ T.edgeFinset.erase s(u, v), edgeDist P e := by
    unfold totalWeight
    refine (Finset.sum_congr ?_ (fun _ _ => rfl)).trans (Finset.sum_insert hab_notmem)
    ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase,
      Tswap, T', SimpleGraph.edgeSet_sup, Set.mem_union, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · rintro (⟨heT, hne⟩ | ⟨rfl, _⟩)
      · exact Or.inr ⟨hne, heT⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hne, heT⟩)
      · right
        refine ⟨rfl, ?_⟩
        intro hdiag
        exact hab_ne (Sym2.mk_isDiag_iff.mp hdiag)
      · exact Or.inl ⟨heT, hne⟩
  have hW_T : totalWeight P T =
      edgeDist P s(u, v) + ∑ e ∈ T.edgeFinset.erase s(u, v), edgeDist P e := by
    unfold totalWeight
    exact (Finset.add_sum_erase T.edgeFinset (edgeDist P) huv_mem).symm
  rw [hW_T, hW_swap, edgeDist_mk, edgeDist_mk] at hle
  linarith

/-! ### Section 2: RNG, Gabriel Graph, Unique Nearest Neighbor, and 60° Angle Separation -/

private lemma emst_rng_and_gabriel {d n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin d)}
    {T : SimpleGraph (Fin n)} (hEMST : IsEMST P T)
    {u v : Fin n} (huv : T.Adj u v) (w : Fin n) :
    dist (P u) (P v) ≤ max (dist (P u) (P w)) (dist (P v) (P w)) ∧
    dist (P u) (P v) ^ 2 ≤ dist (P u) (P w) ^ 2 + dist (P v) (P w) ^ 2 := by
  have hrng : dist (P u) (P v) ≤ max (dist (P u) (P w)) (dist (P v) (P w)) := by
    rcases reachable_u_or_v_after_deleteEdge hEMST.1 huv w with huw | hvw
    · have h1 := emst_cut_property hEMST huv huw (SimpleGraph.Reachable.refl v)
      rw [dist_comm (P w) (P v)] at h1
      exact le_trans h1 (le_max_right _ _)
    · have h1 := emst_cut_property hEMST huv (SimpleGraph.Reachable.refl u) hvw
      exact le_trans h1 (le_max_left _ _)
  refine ⟨hrng, ?_⟩
  have hduv : 0 ≤ dist (P u) (P v) := dist_nonneg
  have hduw : 0 ≤ dist (P u) (P w) := dist_nonneg
  have hdvw : 0 ≤ dist (P v) (P w) := dist_nonneg
  rcases le_max_iff.mp hrng with h1 | h2 <;> nlinarith

private lemma emst_unique_nearest_neighbor {d n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin d)}
    {T : SimpleGraph (Fin n)} (hEMST : IsEMST P T)
    {u v : Fin n} (huv_ne : u ≠ v)
    (hmin : ∀ w : Fin n, w ≠ u → w ≠ v → dist (P u) (P v) < dist (P u) (P w)) :
    T.Adj u v := by
  by_contra hnot
  obtain ⟨p⟩ := hEMST.1.connected u v
  let q := p.toPath
  cases hq : q.1 with
  | nil => exact huv_ne rfl
  | @cons _ w _ huw rest =>
    have hw_ne_u : w ≠ u := (T.ne_of_adj huw).symm
    have hw_ne_v : w ≠ v := fun h => hnot (h ▸ huw)
    have hnodup : (SimpleGraph.Walk.cons huw rest).edges.Nodup := by
      rw [← hq]; exact q.2.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hreach_wv : (T.deleteEdges {s(u, w)}).Reachable w v := by
      refine ⟨rest.transfer (T.deleteEdges {s(u, w)}) ?_⟩
      intro e he
      have hne : e ≠ s(u, w) := fun h => hnodup.1 (h ▸ he)
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨rest.edges_subset_edgeSet he, by simp [hne]⟩
    have hle := emst_cut_property hEMST huw (SimpleGraph.Reachable.refl u) hreach_wv
    have hlt := hmin w hw_ne_u hw_ne_v
    linarith

private lemma emst_angle_60 {d n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin d)}
    {T : SimpleGraph (Fin n)} (hEMST : IsEMST P T)
    {u v w : Fin n} (huv : T.Adj u v) (huw : T.Adj u w) (hvw : v ≠ w) :
    2 * inner ℝ (P v - P u) (P w - P u) ≤ ‖P v - P u‖ * ‖P w - P u‖ := by
  have hsne : s(u, w) ≠ s(u, v) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hvw h1.symm
    · exact T.ne_of_adj huv h1
  have huw_del : (T.deleteEdges {s(u, v)}).Adj u w := ⟨huw, by simp [hsne]⟩
  have h1 : dist (P u) (P v) ≤ dist (P w) (P v) :=
    emst_cut_property hEMST huv huw_del.reachable (SimpleGraph.Reachable.refl v)
  have huv_del : (T.deleteEdges {s(u, w)}).Adj u v := ⟨huv, by simp [hsne.symm]⟩
  have h2 : dist (P u) (P w) ≤ dist (P v) (P w) :=
    emst_cut_property hEMST huw huv_del.reachable (SimpleGraph.Reachable.refl w)
  set x := P v - P u
  set y := P w - P u
  have hxy : x - y = P v - P w := by simp only [x, y]; abel
  have hx_le : ‖x‖ ≤ ‖x - y‖ := by
    rw [hxy, ← dist_eq_norm, ← dist_eq_norm, dist_comm (P v) (P u), dist_comm (P v) (P w)]
    exact h1
  have hy_le : ‖y‖ ≤ ‖x - y‖ := by
    rw [hxy, ← dist_eq_norm, ← dist_eq_norm, dist_comm (P w) (P u)]
    exact h2
  have hexp : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real]
  have hx_sq : ‖x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have hy_sq : ‖y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [norm_nonneg y, norm_nonneg (x - y)]
  have hix : 2 * inner ℝ x y ≤ ‖y‖ ^ 2 := by linarith
  have hiy : 2 * inner ℝ x y ≤ ‖x‖ ^ 2 := by linarith
  have hnx : 0 ≤ ‖x‖ := norm_nonneg x
  have hny : 0 ≤ ‖y‖ := norm_nonneg y
  rcases le_total ‖x‖ ‖y‖ with hxy_norm | hyx_norm <;> nlinarith

/-! ### Section 3: Universal Kissing-Number Degree Bound `deg_T(u) ≤ 3^d` -/

private lemma emst_degree_bound {d n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin d)}
    {T : SimpleGraph (Fin n)} (hEMST : IsEMST P T) (hP : Function.Injective P) (u : Fin n) :
    vertexDeg T u ≤ 3 ^ d := by
  classical
  unfold vertexDeg
  set N := Finset.univ.filter (fun v => T.Adj u v)
  by_cases hd : d = 0
  · subst hd
    have hN_empty : N = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hadj : T.Adj u v := (Finset.mem_filter.mp hv).2
      have hne : u ≠ v := T.ne_of_adj hadj
      have hEq : P u = P v := Subsingleton.elim _ _
      exact hne (hP hEq)
    simp [hN_empty]
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    let dir : Fin n → EuclideanSpace ℝ (Fin d) := fun v => (‖P v - P u‖)⁻¹ • (P v - P u)
    have hdir_norm : ∀ v ∈ N, ‖dir v‖ = 1 := by
      intro v hv
      have hadj : T.Adj u v := (Finset.mem_filter.mp hv).2
      have hne : P v - P u ≠ 0 := sub_ne_zero.mpr (fun h => T.ne_of_adj hadj (hP h.symm))
      have hpos : 0 < ‖P v - P u‖ := norm_pos_iff.mpr hne
      simp only [dir, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
      exact inv_mul_cancel₀ hpos.ne'
    have hdir_sep : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → (1 : ℝ) ≤ dist (dir v) (dir w) := by
      intro v hv w hw hvw
      have huv : T.Adj u v := (Finset.mem_filter.mp hv).2
      have huw : T.Adj u w := (Finset.mem_filter.mp hw).2
      have hnv_pos : 0 < ‖P v - P u‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => T.ne_of_adj huv (hP h.symm)))
      have hnw_pos : 0 < ‖P w - P u‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => T.ne_of_adj huw (hP h.symm)))
      have hang := emst_angle_60 hEMST huv huw hvw
      have hinner_dir : 2 * inner ℝ (dir v) (dir w) ≤ 1 := by
        simp only [dir, real_inner_smul_left, real_inner_smul_right]
        have hmul_pos : 0 < ‖P v - P u‖ * ‖P w - P u‖ := mul_pos hnv_pos hnw_pos
        have hstep : 2 * (‖P w - P u‖⁻¹ * (‖P v - P u‖⁻¹ * inner ℝ (P v - P u) (P w - P u))) =
            (2 * inner ℝ (P v - P u) (P w - P u)) / (‖P v - P u‖ * ‖P w - P u‖) := by
          field_simp
        rw [hstep, div_le_one hmul_pos]
        exact hang
      have hsq : 1 ≤ dist (dir v) (dir w) ^ 2 := by
        rw [dist_eq_norm, norm_sub_sq_real, hdir_norm v hv, hdir_norm w hw]
        linarith
      nlinarith [dist_nonneg (x := dir v) (y := dir w)]
    have hdisj : Set.PairwiseDisjoint (↑N : Set (Fin n)) (fun v => Metric.ball (dir v) (1 / 2)) := by
      intro v hv w hw hvw
      rw [Function.onFun, Set.disjoint_left]
      intro z hzv hzw
      have h1 : dist z (dir v) < 1 / 2 := Metric.mem_ball.mp hzv
      have h2 : dist z (dir w) < 1 / 2 := Metric.mem_ball.mp hzw
      have htri : dist (dir v) (dir w) ≤ dist (dir v) z + dist z (dir w) := dist_triangle _ _ _
      rw [dist_comm (dir v) z] at htri
      have hsep := hdir_sep v hv w hw hvw
      linarith
    have hsub : (⋃ v ∈ (↑N : Set (Fin n)), Metric.ball (dir v) (1 / 2)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 2) := by
      intro z hz
      simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_ball] at hz ⊢
      rcases hz with ⟨v, hv, hzv⟩
      have htri : dist z 0 ≤ dist z (dir v) + dist (dir v) 0 := dist_triangle _ _ _
      rw [dist_zero_right (dir v), hdir_norm v hv] at htri
      linarith
    let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) := MeasureTheory.Measure.addHaar
    have hmeas_sum : ∑ v ∈ N, μ (Metric.ball (dir v) (1 / 2)) ≤
        μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 2)) := by
      calc
        ∑ v ∈ N, μ (Metric.ball (dir v) (1 / 2))
            = μ (⋃ v ∈ N, Metric.ball (dir v) (1 / 2)) :=
          (MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
        _ ≤ μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 2)) :=
          MeasureTheory.measure_mono hsub
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
      finrank_euclideanSpace_fin
    have hball_half : ∀ x : EuclideanSpace ℝ (Fin d),
        μ (Metric.ball x (1 / 2)) =
        ENNReal.ofReal (1 / 2) ^ d * μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      intro x
      rw [MeasureTheory.Measure.addHaar_ball]
      · rw [hfinrank, ENNReal.ofReal_pow (by norm_num)]
      · norm_num
    have hball_3half :
        μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 2)) =
        ENNReal.ofReal (3 / 2) ^ d * μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [MeasureTheory.Measure.addHaar_ball]
      · rw [hfinrank, ENNReal.ofReal_pow (by norm_num)]
      · norm_num
    have hunit_pos : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      MeasureTheory.Measure.IsOpenPosMeasure.open_pos (μ := μ) _ Metric.isOpen_ball
        ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)⟩
    have hunit_top : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
      Metric.isBounded_ball.measure_lt_top.ne
    simp_rw [hball_half] at hmeas_sum
    rw [Finset.sum_const, nsmul_eq_mul, hball_3half, ← mul_assoc] at hmeas_sum
    have hpos_real : 0 < (μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
      ENNReal.toReal_pos hunit_pos hunit_top
    have htoReal : ((N.card : ENNReal) * ENNReal.ofReal (1 / 2) ^ d *
        μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≤
        (ENNReal.ofReal (3 / 2) ^ d * μ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hunit_top) hmeas_sum
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)] at htoReal
    have hreal : (N.card : ℝ) * (1 / 2 : ℝ) ^ d ≤ (3 / 2 : ℝ) ^ d :=
      le_of_mul_le_mul_right htoReal hpos_real
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
    have h3 : (3 / 2 : ℝ) ^ d = (3 : ℝ) ^ d * (1 / 2 : ℝ) ^ d := by
      rw [← mul_pow]; norm_num
    rw [h3] at hreal
    have hcard_real : (N.card : ℝ) ≤ (3 : ℝ) ^ d := le_of_mul_le_mul_right hreal hpow_pos
    exact_mod_cast hcard_real

/-! ### Section 4: Exact Linear-Time EMST for Collinear Point Sets in `ℝ^d` -/

private lemma pathGraph_reachable_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (pathGraph n).Reachable ⟨0, hn⟩ i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hk)
    have hadj : (pathGraph n).Adj ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ := Or.inl rfl
    exact hprev.trans hadj.reachable

private lemma pathGraph_trail_monotone_inc {n : ℕ} :
    ∀ {a b : Fin n} (w : (pathGraph n).Walk a b),
      w.edges.Nodup →
      ∀ (a₀ : Fin n),
        a₀.1 + 1 = a.1 → s(a₀, a) ∉ w.edges → a.1 ≤ b.1 := by
  intro a b w
  induction w with
  | nil => intro _ _ _ _; exact le_rfl
  | @cons x y z hxy rest ih =>
    intro hnodup a₀ hstep hnotmem
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnotmem
    have hy_step : x.1 + 1 = y.1 := by
      rcases hxy with h1 | h2
      · exact h1
      · exfalso
        have hya : y = a₀ := Fin.ext (by omega)
        subst hya
        exact hnotmem.1 (Sym2.eq_swap)
    have hrest_le := ih hnodup.2 x hy_step hnodup.1
    omega

private lemma pathGraph_trail_monotone_dec {n : ℕ} :
    ∀ {a b : Fin n} (w : (pathGraph n).Walk a b),
      w.edges.Nodup →
      ∀ (a₀ : Fin n),
        a.1 + 1 = a₀.1 → s(a₀, a) ∉ w.edges → b.1 ≤ a.1 := by
  intro a b w
  induction w with
  | nil => intro _ _ _ _; exact le_rfl
  | @cons x y z hxy rest ih =>
    intro hnodup a₀ hstep hnotmem
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnotmem
    have hy_step : y.1 + 1 = x.1 := by
      rcases hxy with h1 | h2
      · exfalso
        have hya : y = a₀ := Fin.ext (by omega)
        subst hya
        exact hnotmem.1 (Sym2.eq_swap)
      · exact h2
    have hrest_le := ih hnodup.2 x hy_step hnodup.1
    omega

private lemma pathGraph_isTree {n : ℕ} (hn : 0 < n) : (pathGraph n).IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⟨fun u v => (pathGraph_reachable_zero hn u).symm.trans (pathGraph_reachable_zero hn v)⟩, ?_⟩
  intro x c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ y _ hxy rest =>
    have hnodup := hc.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rcases hxy with hinc | hdec
    · have hle := pathGraph_trail_monotone_inc rest hnodup.2 x hinc hnodup.1
      omega
    · have hle := pathGraph_trail_monotone_dec rest hnodup.2 x hdec hnodup.1
      omega

private lemma collinear_dist {d n : ℕ} (p₀ dir : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ)
    (i j : Fin n) :
    dist (p₀ + t i • dir) (p₀ + t j • dir) = |t j - t i| * ‖dir‖ := by
  rw [dist_eq_norm]
  have hsub : (p₀ + t i • dir) - (p₀ + t j • dir) = (t i - t j) • dir := by
    rw [sub_smul]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]

private lemma collinear_sum_telescope {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) :
    ∀ (a b : ℕ) (ha : a ≤ b) (hb : b < n),
      ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => a ≤ k.1 ∧ k.1 < b),
        (t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩) =
      t ⟨b, hb⟩ - t ⟨a, lt_of_le_of_lt ha hb⟩ := by
  intro a b ha hb
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab
      have hempty : (Finset.univ : Finset (Fin (n - 1))).filter (fun k => b + 1 ≤ k.1 ∧ k.1 < b + 1) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty, sub_self]
    · have ha_le_b : a ≤ b := by omega
      have hb_lt : b < n := Nat.lt_of_succ_lt hb
      let kb : Fin (n - 1) := ⟨b, by omega⟩
      have hsplit :
          (Finset.univ : Finset (Fin (n - 1))).filter (fun k => a ≤ k.1 ∧ k.1 < b + 1) =
          insert kb ((Finset.univ : Finset (Fin (n - 1))).filter (fun k => a ≤ k.1 ∧ k.1 < b)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, kb]
        omega
      have hnotmem : kb ∉ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => a ≤ k.1 ∧ k.1 < b) := by
        simp [kb]
      rw [hsplit, Finset.sum_insert hnotmem, ih ha_le_b hb_lt]
      ring

private lemma walk_crosses_cut {n : ℕ} {G : SimpleGraph (Fin n)} (k : ℕ) :
    ∀ {u v : Fin n} (w : G.Walk u v), u.1 ≤ k → k < v.1 →
      ∃ e ∈ w.edges, Sym2.lift ⟨fun a b => min a.1 b.1 ≤ k ∧ k < max a.1 b.1,
        fun a b => by dsimp only; rw [min_comm, max_comm]⟩ e := by
  intro u v w
  induction w with
  | nil => intro hu hv; omega
  | @cons a b c hab rest ih =>
    intro ha hc
    by_cases hb : k < b.1
    · refine ⟨s(a, b), by simp, ?_⟩
      simp only [Sym2.lift_mk]
      exact ⟨le_trans (min_le_left _ _) ha, lt_of_lt_of_le hb (le_max_right _ _)⟩
    · have hb' : b.1 ≤ k := Nat.le_of_not_lt hb
      obtain ⟨e, he, hcross⟩ := ih hb' hc
      exact ⟨e, List.mem_cons_of_mem _ he, hcross⟩

private lemma collinear_pathGraph_emst {d n : ℕ} (hn : 0 < n)
    (p₀ dir : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) (ht : Monotone t) :
    let P : Fin n → EuclideanSpace ℝ (Fin d) := fun i => p₀ + t i • dir
    IsEMST P (pathGraph n) ∧
    totalWeight P (pathGraph n) = (t ⟨n - 1, by omega⟩ - t ⟨0, hn⟩) * ‖dir‖ := by
  classical
  intro P
  let w : Fin (n - 1) → ℝ := fun k => (t ⟨k.1 + 1, by omega⟩ - t ⟨k.1, by omega⟩) * ‖dir‖
  have hw_nonneg : ∀ k : Fin (n - 1), 0 ≤ w k := by
    intro k
    have hmono : t ⟨k.1, by omega⟩ ≤ t ⟨k.1 + 1, by omega⟩ := ht (by show k.1 ≤ k.1 + 1; omega)
    exact mul_nonneg (sub_nonneg.mpr hmono) (norm_nonneg dir)
  have hsum_w : ∑ k : Fin (n - 1), w k = (t ⟨n - 1, by omega⟩ - t ⟨0, hn⟩) * ‖dir‖ := by
    simp only [w, ← Finset.sum_mul]
    congr 1
    have hall : (Finset.univ : Finset (Fin (n - 1))) =
        (Finset.univ : Finset (Fin (n - 1))).filter (fun k => 0 ≤ k.1 ∧ k.1 < n - 1) := by
      ext k; simp
    rw [hall]
    exact collinear_sum_telescope hn t 0 (n - 1) (Nat.zero_le _) (by omega)
  have hpath_weight : totalWeight P (pathGraph n) = (t ⟨n - 1, by omega⟩ - t ⟨0, hn⟩) * ‖dir‖ := by
    rw [← hsum_w]
    unfold totalWeight
    let f : Fin (n - 1) → Sym2 (Fin n) := fun k => s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (Fin.mk.inj h1)
      · exfalso
        have e1 := Fin.mk.inj h1
        have e2 := Fin.mk.inj h2
        omega
    have hImg : (pathGraph n).edgeFinset = Finset.univ.image f := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        change (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ↔ _
        constructor
        · rintro (hab | hba)
          · refine ⟨⟨a.1, by omega⟩, ?_⟩
            apply Sym2.eq_iff.mpr; left
            exact ⟨rfl, Fin.ext hab⟩
          · refine ⟨⟨b.1, by omega⟩, ?_⟩
            apply Sym2.eq_iff.mpr; right
            exact ⟨rfl, Fin.ext hba⟩
        · rintro ⟨k, hk⟩
          rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [← h1, ← h2]
          · right; rw [← h1, ← h2]
    rw [hImg, Finset.sum_image (fun x _ y _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [f, edgeDist_mk, P, collinear_dist, w]
    have hmono : t ⟨k.1, by omega⟩ ≤ t ⟨k.1 + 1, by omega⟩ := ht (by show k.1 ≤ k.1 + 1; omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
  refine ⟨⟨pathGraph_isTree hn, ?_⟩, hpath_weight⟩
  intro T' hT'
  rw [hpath_weight, ← hsum_w]
  let crosses : Sym2 (Fin n) → Fin (n - 1) → Prop :=
    fun e k => Sym2.lift ⟨fun a b => min a.1 b.1 ≤ k.1 ∧ k.1 < max a.1 b.1,
      fun a b => by dsimp only; rw [min_comm, max_comm]⟩ e
  have hedge_decomp : ∀ e : Sym2 (Fin n),
      edgeDist P e = ∑ k : Fin (n - 1), if crosses e k then w k else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      have hsum_eq : (∑ k : Fin (n - 1), if crosses s(a, b) k then w k else 0) =
          ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k => min a.1 b.1 ≤ k.1 ∧ k.1 < max a.1 b.1), w k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [crosses]
      rw [hsum_eq, edgeDist_mk]
      simp only [P, collinear_dist, w, ← Finset.sum_mul]
      congr 1
      have hmin_le : min a.1 b.1 ≤ max a.1 b.1 := min_le_max
      rw [collinear_sum_telescope hn t (min a.1 b.1) (max a.1 b.1) hmin_le
        (max_lt a.2 b.2)]
      rcases le_total a.1 b.1 with hab | hba
      · have hmin : (⟨min a.1 b.1, lt_of_le_of_lt hmin_le (max_lt a.2 b.2)⟩ : Fin n) = a :=
          Fin.ext (min_eq_left hab)
        have hmax : (⟨max a.1 b.1, max_lt a.2 b.2⟩ : Fin n) = b :=
          Fin.ext (max_eq_right hab)
        rw [hmin, hmax, abs_of_nonneg (sub_nonneg.mpr (ht hab))]
      · have hmin : (⟨min a.1 b.1, lt_of_le_of_lt hmin_le (max_lt a.2 b.2)⟩ : Fin n) = b :=
          Fin.ext (min_eq_right hba)
        have hmax : (⟨max a.1 b.1, max_lt a.2 b.2⟩ : Fin n) = a :=
          Fin.ext (max_eq_left hba)
        rw [hmin, hmax, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht hba))]
  have hT'_eq : totalWeight P T' =
      ∑ k : Fin (n - 1), ∑ e ∈ T'.edgeFinset, if crosses e k then w k else 0 := by
    unfold totalWeight
    simp_rw [hedge_decomp]
    rw [Finset.sum_comm]
  rw [hT'_eq]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨walk⟩ := hT'.connected ⟨0, hn⟩ ⟨n - 1, by omega⟩
  obtain ⟨e₀, he₀_mem, he₀_cross⟩ := walk_crosses_cut k.1 walk (Nat.zero_le _) k.2
  have he₀_fin : e₀ ∈ T'.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact walk.edges_subset_edgeSet he₀_mem
  have hle_single : (if crosses e₀ k then w k else 0) ≤
      ∑ e ∈ T'.edgeFinset, if crosses e k then w k else 0 :=
    Finset.single_le_sum (f := fun e => if crosses e k then w k else 0)
      (fun e _ => by split_ifs; exact hw_nonneg k; exact le_rfl) he₀_fin
  have he₀_cross' : crosses e₀ k := he₀_cross
  rwa [if_pos he₀_cross'] at hle_single

theorem main_proof :
    (∀ {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) (T : SimpleGraph (Fin n)),
      IsEMST P T →
      (∀ u v a b : Fin n, T.Adj u v →
        (T.deleteEdges {s(u, v)}).Reachable u a →
        (T.deleteEdges {s(u, v)}).Reachable v b →
        dist (P u) (P v) ≤ dist (P a) (P b)) ∧
      (∀ u v w : Fin n, T.Adj u v →
        dist (P u) (P v) ≤ max (dist (P u) (P w)) (dist (P v) (P w)) ∧
        dist (P u) (P v) ^ 2 ≤ dist (P u) (P w) ^ 2 + dist (P v) (P w) ^ 2) ∧
      (∀ u v : Fin n, u ≠ v →
        (∀ w : Fin n, w ≠ u → w ≠ v → dist (P u) (P v) < dist (P u) (P w)) →
        T.Adj u v) ∧
      (∀ u v w : Fin n, T.Adj u v → T.Adj u w → v ≠ w →
        2 * inner ℝ (P v - P u) (P w - P u) ≤ ‖P v - P u‖ * ‖P w - P u‖) ∧
      (Function.Injective P →
        ∀ u : Fin n, vertexDeg T u ≤ 3 ^ d)) ∧
    (∀ {d n : ℕ} (hn : 0 < n) (p₀ dir : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ),
      Monotone t →
      let P : Fin n → EuclideanSpace ℝ (Fin d) := fun i => p₀ + t i • dir
      IsEMST P (pathGraph n) ∧
      totalWeight P (pathGraph n) = (t ⟨n - 1, by omega⟩ - t ⟨0, hn⟩) * ‖dir‖) := by
  refine ⟨?_, ?_⟩
  · intro d n P T hEMST
    exact ⟨fun u v a b huv ha hb => emst_cut_property hEMST huv ha hb,
      fun u v w huv => emst_rng_and_gabriel hEMST huv w,
      fun u v huv hmin => emst_unique_nearest_neighbor hEMST huv hmin,
      fun u v w huv huw hvw => emst_angle_60 hEMST huv huw hvw,
      fun hP u => emst_degree_bound hEMST hP u⟩
  · intro d n hn p₀ dir t ht
    exact collinear_pathGraph_emst hn p₀ dir t ht

end OMA.S_e_emst_3d

theorem OMA.solution :
    type_of% @OMA.S_e_emst_3d.main :=
  OMA.S_e_emst_3d.main_proof
