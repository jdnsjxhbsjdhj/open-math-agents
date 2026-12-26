import OMAReductions.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- Credit: @longvvy (reused forest decomposition and path degree lemmas)

/-! Every bicyclic connected graph with at least two even-degree vertices
has a Gallai-budget path decomposition. A shortest connector joins the
two omitted spanning-tree edges into a simple feedback path. When there
are only two even-degree vertices, either a nonbridge odd--odd edge can
be made an omitted edge, or removing edges from one even vertex to odd
vertices leaves a forest: all cyclic edges would be incident with the
other even vertex. Extending this forest to a spanning tree makes both
omitted edges share the first even vertex and have odd outer endpoints.

The existing forest path decomposition and exact path-removal degree
lemma are reused verbatim except visibility and the import, from
@longvvy's merged proof #370766 (Git blob
2fed197f09c2b1355695695fde96a3c15a241379). Source links follow the Wiki.
-/


-- Credit: @longvvy

/-
# Path decomposition of trees into at most half their odd-degree vertices

We prove the stronger statement for every finite acyclic graph (forest) `F` on `Fin n`:
there is a decomposition `D` of `F` into edge-disjoint path subgraphs with
`2 * D.card ≤ #{v : Fin n | Odd (F.degree v)}`.

By strong induction on `F.edgeFinset.card`:
- If `F` has no edges, `D = ∅` works trivially.
- Otherwise pick an edge and greedily extend its length-1 path at both ends until both endpoints
  have degree `1` in `F` (acyclicity ensures every new neighbor lies outside the current path).
  Removing the edges of this leaf-to-leaf path `q` leaves a strictly smaller acyclic subgraph `F'`
  in which both endpoints drop from degree `1` to `0`, every internal vertex drops by `2`, and
  all other vertices keep the same degree. Hence the number of odd-degree vertices drops by
  exactly `2`, and adding `q.toSubgraph` to the lifted decomposition of `F'` closes the induction.
-/

open SimpleGraph

namespace Erdos583TreeDecomp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos583.erdos_583.R1.H2.R2.H1.R1.H1.lean#L27-L28 (via LTS Wiki)
-- Credit: @longvvy
def oddSet {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => Odd (F.degree v))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos583.erdos_583.R1.H2.R2.H1.R1.H1.lean#L30-L72 (via LTS Wiki)
-- Credit: @longvvy
theorem extend_start_to_leaf {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.IsAcyclic) :
    ∀ (k : ℕ) {u v : Fin n} (p : F.Walk u v),
      p.IsPath → 1 ≤ p.length → n - p.length ≤ k →
      ∃ (u' : Fin n) (q : F.Walk u' v),
        q.IsPath ∧ 1 ≤ q.length ∧ F.degree u' = 1 := by
  intro k
  induction k with
  | zero =>
    intro u v p hp hl hk
    have hcard : p.support.length ≤ Fintype.card (Fin n) := hp.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_fin] at hcard
    omega
  | succ k ih =>
    intro u v p hp hl hk
    have hnil : ¬ p.Nil := by
      intro h
      cases p with
      | nil => simp at hl
      | cons _ _ => cases h
    by_cases hdeg : F.degree u = 1
    · exact ⟨u, p, hp, hl, hdeg⟩
    · have hsnd_mem : p.snd ∈ F.neighborFinset u :=
        (F.mem_neighborFinset u p.snd).mpr (p.adj_snd hnil)
      have hpos : 1 ≤ F.degree u := by
        rw [← F.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨p.snd, hsnd_mem⟩
      have herase_pos : 0 < ((F.neighborFinset u).erase p.snd).card := by
        rw [Finset.card_erase_of_mem hsnd_mem, F.card_neighborFinset_eq_degree]
        omega
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp herase_pos
      have hw_ne : w ≠ p.snd := Finset.ne_of_mem_erase hw_mem
      have huw : F.Adj u w := (F.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hw_mem)
      have hw_not_supp : w ∉ p.support := by
        intro hw_supp
        exact hw_ne (hF.eq_snd_of_adj_start hp huw hw_supp)
      let p' : F.Walk w v := Walk.cons huw.symm p
      have hp' : p'.IsPath := (Walk.cons_isPath_iff huw.symm p).mpr ⟨hp, hw_not_supp⟩
      have hl' : 1 ≤ p'.length := by simp [p']
      have hk' : n - p'.length ≤ k := by
        have : p'.length = p.length + 1 := by simp [p']
        omega
      exact ih p' hp' hl' hk'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos583.erdos_583.R1.H2.R2.H1.R1.H1.lean#L74-L83 (via LTS Wiki)
-- Credit: @longvvy
theorem extend_path_to_leaves {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.IsAcyclic) {u v : Fin n} (p : F.Walk u v) (hp : p.IsPath) (hl : 1 ≤ p.length) :
    ∃ (u' v' : Fin n) (q : F.Walk u' v'),
      q.IsPath ∧ 1 ≤ q.length ∧ F.degree u' = 1 ∧ F.degree v' = 1 := by
  obtain ⟨u', q₁, hq₁, hl₁, hdeg₁⟩ := extend_start_to_leaf F hF (n - p.length) p hp hl le_rfl
  have hrev_path : q₁.reverse.IsPath := (Walk.isPath_reverse_iff q₁).mpr hq₁
  have hrev_len : 1 ≤ q₁.reverse.length := by simpa using hl₁
  obtain ⟨v', q₂, hq₂, hl₂, hdeg₂⟩ :=
    extend_start_to_leaf F hF (n - q₁.reverse.length) q₁.reverse hrev_path hrev_len le_rfl
  exact ⟨u', v', q₂.reverse, (Walk.isPath_reverse_iff q₂).mpr hq₂, by simpa using hl₂, hdeg₁, hdeg₂⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos583.erdos_583.R1.H2.R2.H1.R1.H1.lean#L85-L132 (via LTS Wiki)
-- Credit: @longvvy
theorem degree_deleteEdges_singleton {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u x : Fin n} (hux : G.Adj u x) [DecidableRel (G.deleteEdges {s(u, x)}).Adj] (w : Fin n) :
    (G.deleteEdges {s(u, x)}).degree w + (if w = u ∨ w = x then 1 else 0) = G.degree w := by
  have hne : u ≠ x := hux.ne
  rw [← (G.deleteEdges {s(u, x)}).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  by_cases hwu : w = u
  · subst hwu
    have hset : (G.deleteEdges {s(w, x)}).neighborFinset w = (G.neighborFinset w).erase x := by
      ext y
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        Finset.mem_erase]
      constructor
      · rintro ⟨hadj, h⟩
        refine ⟨fun hyx => h (Or.inl ⟨trivial, hyx⟩), hadj⟩
      · rintro ⟨hyx, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
        · exact hyx rfl
        · exact hne rfl
    rw [if_pos (Or.inl rfl), hset,
      Finset.card_erase_add_one ((G.mem_neighborFinset w x).mpr hux)]
  · by_cases hwx : w = x
    · subst hwx
      have hset : (G.deleteEdges {s(u, w)}).neighborFinset w = (G.neighborFinset w).erase u := by
        ext y
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
          Finset.mem_erase]
        constructor
        · rintro ⟨hadj, h⟩
          refine ⟨fun hyu => h (Or.inr ⟨trivial, hyu⟩), hadj⟩
        · rintro ⟨hyu, hadj⟩
          refine ⟨hadj, ?_⟩
          rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
          · exact hne rfl
          · exact hyu rfl
      rw [if_pos (Or.inr rfl), hset,
        Finset.card_erase_add_one ((G.mem_neighborFinset w u).mpr hux.symm)]
    · have hset : (G.deleteEdges {s(u, x)}).neighborFinset w = G.neighborFinset w := by
        ext y
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · exact And.left
        · intro hadj
          refine ⟨hadj, ?_⟩
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact hwu rfl
          · exact hwx rfl
      rw [if_neg (by tauto), add_zero, hset]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos583.erdos_583.R1.H2.R2.H1.R1.H1.lean#L134-L211 (via LTS Wiki)
-- Credit: @longvvy
theorem degree_deleteEdges_path {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    {u v : Fin n} (q : F.Walk u v) (hq : q.IsPath) (w : Fin n) :
    ∀ [DecidableRel (F.deleteEdges q.edgeSet).Adj],
      (F.deleteEdges q.edgeSet).degree w +
        (if u = v then 0 else if w = u ∨ w = v then 1 else if w ∈ q.support then 2 else 0) =
      F.degree w := by
  classical
  induction q with
  | @nil a =>
    intro inst
    have hdeg_eq : (F.deleteEdges (Walk.nil : F.Walk a a).edgeSet).degree w = F.degree w := by
      congr! 1
      simp [Walk.edgeSet_nil]
    simp [hdeg_eq]
  | @cons a x b hadj r ih =>
    intro inst
    rcases (Walk.cons_isPath_iff hadj r).mp hq with ⟨hr, ha_not⟩
    have hab : a ≠ b := fun h => ha_not (h ▸ r.end_mem_support)
    let F1 : SimpleGraph (Fin n) := F.deleteEdges r.edgeSet
    have hdel_eq : F.deleteEdges (Walk.cons hadj r).edgeSet = F1.deleteEdges {s(a, x)} := by
      ext y z
      simp only [F1, deleteEdges_adj, Walk.edgeSet_cons, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hax_not_r : s(a, x) ∉ r.edgeSet := by
      intro hmem
      exact ha_not (OMA.R_Erdos583_erdos_583_R1.walk_mem_support_of_mem_edgeSet r hmem)
    have hadj1 : F1.Adj a x := by
      simp only [F1, deleteEdges_adj]
      exact ⟨hadj, hax_not_r⟩
    have hstep := degree_deleteEdges_singleton (G := F1) hadj1 w
    have hdeg_lhs : (F.deleteEdges (Walk.cons hadj r).edgeSet).degree w =
        (F1.deleteEdges {s(a, x)}).degree w := by
      congr!
    have ih' := ih hr
    have hdeg_F1 : F1.degree w = (F.deleteEdges r.edgeSet).degree w := by
      congr!
    rw [hdeg_lhs]
    by_cases hwa : w = a
    · subst hwa
      have hwa_not_b : w ≠ b := hab
      have hwa_not_x : w ≠ x := hadj.ne
      have hwa_not_r : w ∉ r.support := ha_not
      simp only [if_neg hab, true_or, if_true] at hstep ⊢
      by_cases hxb : x = b
      · simp only [if_pos hxb, add_zero] at ih'
        omega
      · simp only [if_neg hxb, hwa_not_b, hwa_not_x, hwa_not_r, or_self, if_false,
          add_zero] at ih'
        omega
    · by_cases hwx : w = x
      · subst hwx
        by_cases hxb : w = b
        · subst hxb
          simp only [if_neg hab, or_true, if_true, add_zero] at hstep ih' ⊢
          omega
        · simp only [if_neg hab, hwa, hxb, or_self, if_false, or_true, if_true,
            Walk.support_cons, List.mem_cons, true_or, r.start_mem_support] at hstep ih' ⊢
          omega
      · by_cases hwb : w = b
        · subst hwb
          have hxb : x ≠ w := Ne.symm hwx
          simp only [if_neg hab, hwa, hwx, hxb, or_self, or_true, if_false, if_true,
            add_zero] at hstep ih' ⊢
          omega
        · have hxb_mem : (w ∈ (Walk.cons hadj r).support) ↔ w ∈ r.support := by
            simp [Walk.support_cons, hwa]
          simp only [if_neg hab, hwa, hwx, hwb, or_self, if_false, add_zero, hxb_mem] at hstep ih' ⊢
          by_cases hx_eq_b : x = b
          · have hr_nil : r.support = [x] := by
              cases r with
              | nil => rfl
              | cons hb s =>
                exfalso
                exact (Walk.cons_isPath_iff hb s).mp hr |>.2 (hx_eq_b ▸ s.end_mem_support)
            simp only [hr_nil, List.mem_singleton, hwx, if_false, if_pos hx_eq_b, add_zero] at ih' ⊢
            omega
          · simp only [if_neg hx_eq_b, if_false] at ih'
            omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos583.erdos_583.R1.H2.R2.H1.R1.H1.lean#L213-L363 (via LTS Wiki)
-- Credit: @longvvy
theorem forest_path_decomp :
    ∀ (m n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      F.IsAcyclic → F.edgeFinset.card = m →
      ∃ D : Finset F.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        F.IsDecomposition D ∧
        2 * D.card ≤ (oddSet F).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n F _ hF hm
    classical
    by_cases hempty : F.edgeFinset = ∅
    · refine ⟨∅, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro H hH; simp at hH
      · intro H hH; simp at hH
      · ext e
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
          false_iff]
        intro he
        have : e ∈ F.edgeFinset := mem_edgeFinset.mpr he
        simp [hempty] at this
      · simp
    · have hne : F.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨e₀, he₀⟩ := hne
      have hex_adj : ∃ u v : Fin n, F.Adj u v := by
        refine Sym2.ind (fun u v h => ⟨u, v, F.mem_edgeSet.mp (mem_edgeFinset.mp h)⟩) e₀ he₀
      obtain ⟨u₀, v₀, huv₀⟩ := hex_adj
      obtain ⟨u, v, q, hq, hq_len, hdeg_u, hdeg_v⟩ :=
        extend_path_to_leaves F hF huv₀.toWalk huv₀.isPath_toWalk (by simp)
      have huv_ne : u ≠ v := by
        intro heq
        subst heq
        cases q with
        | nil => simp at hq_len
        | cons ha r =>
          exact (Walk.cons_isPath_iff ha r).mp hq |>.2 r.end_mem_support
      let F' : SimpleGraph (Fin n) := F.deleteEdges q.edgeSet
      have hle : F' ≤ F := deleteEdges_le _
      have hF' : F'.IsAcyclic := hF.anti hle
      have hq_sub : q.edgeSet ⊆ F.edgeSet := by
        rw [← Walk.edgeSet_toSubgraph]
        exact q.toSubgraph.edgeSet_subset
      have hq_nonempty : q.edgeSet.Nonempty := by
        cases q with
        | nil => simp at hq_len
        | @cons _ x _ ha r =>
          exact ⟨s(u, x), by simp⟩
      have hcard_lt : F'.edgeFinset.card < m := by
        rw [← hm]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨edgeFinset_mono hle, ?_⟩
        obtain ⟨e, he⟩ := hq_nonempty
        intro heq
        have heF : e ∈ F.edgeFinset := mem_edgeFinset.mpr (hq_sub he)
        have heF' : e ∈ F'.edgeFinset := heq ▸ heF
        have : e ∈ F'.edgeSet := mem_edgeFinset.mp heF'
        rw [edgeSet_deleteEdges] at this
        exact this.2 he
      obtain ⟨D', hpaths', hdec', hcard'⟩ := ih F'.edgeFinset.card hcard_lt n F' hF' rfl
      have hodd_eq : oddSet F' = ((oddSet F).erase u).erase v := by
        ext w
        have hdw : F'.degree w +
            (if u = v then 0 else if w = u ∨ w = v then 1 else if w ∈ q.support then 2 else 0) =
            F.degree w := by
          convert degree_deleteEdges_path q hq w
        simp only [oddSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hwu : w = u
        · subst hwu
          simp only [if_neg huv_ne, true_or, if_true] at hdw
          have h0 : F'.degree w = 0 := by omega
          simp [h0]
        · by_cases hwv : w = v
          · subst hwv
            simp only [if_neg huv_ne, or_true, if_true] at hdw
            have h0 : F'.degree w = 0 := by omega
            simp [h0]
          · simp only [if_neg huv_ne, hwu, hwv, or_self, if_false] at hdw
            have hpar : F'.degree w = F.degree w ∨ F'.degree w + 2 = F.degree w := by
              split_ifs at hdw <;> omega
            refine ⟨fun h => ⟨hwv, hwu, ?_⟩, fun ⟨_, _, h⟩ => ?_⟩ <;>
              rcases hpar with hp | hp <;> rw [Nat.odd_iff] at h ⊢ <;> omega
      have hu_odd : u ∈ oddSet F := by
        simp [oddSet, hdeg_u]
      have hv_odd : v ∈ (oddSet F).erase u := by
        simp [oddSet, hdeg_v, huv_ne.symm]
      have hodd_card : (oddSet F').card + 2 = (oddSet F).card := by
        have h1 : (((oddSet F).erase u).erase v).card + 1 = ((oddSet F).erase u).card :=
          Finset.card_erase_add_one hv_odd
        have h2 : ((oddSet F).erase u).card + 1 = (oddSet F).card :=
          Finset.card_erase_add_one hu_odd
        rw [hodd_eq]
        omega
      -- Lift D' into F and insert q.toSubgraph
      let f : F' →g F := SimpleGraph.Hom.ofLE hle
      have hf : Function.Injective f := fun _ _ h => h
      have hEdge : ∀ H : F'.Subgraph, (H.map f).edgeSet = H.edgeSet := by
        intro H
        rw [Subgraph.edgeSet_map]
        have hmap : Sym2.map f = id := by
          funext e
          refine Sym2.ind (fun _ _ => rfl) e
        rw [hmap, Set.image_id]
      let D_lift : Finset F.Subgraph := D'.image (Subgraph.map f)
      let D : Finset F.Subgraph := insert q.toSubgraph D_lift
      have hdisj_q : ∀ H' : F'.Subgraph, Disjoint q.toSubgraph.edgeSet (H'.map f).edgeSet := by
        intro H'
        rw [Walk.edgeSet_toSubgraph, hEdge, Set.disjoint_left]
        intro e heq heH
        have heF' : e ∈ F'.edgeSet := H'.edgeSet_subset heH
        rw [edgeSet_deleteEdges] at heF'
        exact heF'.2 heq
      refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
      · intro H hH
        rcases Finset.mem_insert.mp hH with rfl | hH_lift
        · exact ⟨u, v, q, hq, rfl⟩
        · rcases Finset.mem_image.mp hH_lift with ⟨H', hH', rfl⟩
          obtain ⟨a, b, p, hp, rfl⟩ := hpaths' H' hH'
          exact ⟨f a, f b, p.map f, (Walk.isPath_map_iff_of_injective hf).mpr hp,
            (Walk.toSubgraph_map f p).symm⟩
      · intro H₁ hH₁ H₂ hH₂ hne_H
        change Disjoint H₁.edgeSet H₂.edgeSet
        rcases Finset.mem_insert.mp hH₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.mp hH₂ with rfl | h₂
        · exact False.elim (hne_H rfl)
        · rcases Finset.mem_image.mp h₂ with ⟨H₂', _, rfl⟩
          exact hdisj_q H₂'
        · rcases Finset.mem_image.mp h₁ with ⟨H₁', _, rfl⟩
          exact (hdisj_q H₁').symm
        · rcases Finset.mem_image.mp h₁ with ⟨H₁', hH₁', rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨H₂', hH₂', rfl⟩
          rw [hEdge, hEdge]
          exact hdec'.1 hH₁' hH₂' (fun h => hne_H (congrArg (Subgraph.map f) h))
      · ext e
        simp only [D, Finset.mem_insert, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨H, _, heH⟩
          exact H.edgeSet_subset heH
        · intro heF
          by_cases heq : e ∈ q.edgeSet
          · exact ⟨q.toSubgraph, Or.inl rfl, by rwa [Walk.edgeSet_toSubgraph]⟩
          · have heF' : e ∈ F'.edgeSet := by
              rw [edgeSet_deleteEdges]
              exact ⟨heF, heq⟩
            rw [← hdec'.2, Set.mem_iUnion₂] at heF'
            obtain ⟨H', hH', heH'⟩ := heF'
            exact ⟨H'.map f, Or.inr (Finset.mem_image_of_mem _ hH'), by rwa [hEdge]⟩
      · have hD_le : D.card ≤ D'.card + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
        omega

end Erdos583TreeDecomp




open SimpleGraph Finset

namespace E583Bicyclic

-- A shortest connector between the two endpoint sets leaves the
-- opposite endpoints outside its support.
theorem twoEdgesPath {V:Type*} (G:SimpleGraph V)(hG:G.Connected)
 (e f:Sym2 V)(he:e∈G.edgeSet)(hf:f∈G.edgeSet)(hef:e≠f):
 ∃ (u v:V) (q:G.Walk u v),q.IsPath ∧ e∈q.edgeSet ∧ f∈q.edgeSet ∧ u∈e ∧ v∈f := by
 classical
 let P:=fun l:ℕ=>∃ a a' b b':V, s(a',a)=e ∧ s(b,b')=f ∧
     ∃ p:G.Walk a b, p.IsPath ∧ p.length=l
 have hP:∃ l,P l:=by
   have rep (x:Sym2 V):∃ a b:V,s(a,b)=x:=Sym2.ind (fun a b=>⟨a,b,rfl⟩) x
   obtain ⟨a,a',ha⟩:=rep e
   obtain ⟨b,b',hb⟩:=rep f
   obtain ⟨q,hq⟩:=hG.exists_isPath a' b
   exact ⟨q.length,a',a,b,b',ha,hb,q,hq,rfl⟩
 obtain ⟨a,a',b,b',ha,hb,p,hp,hlen⟩:=Nat.find_spec hP
 have haa:G.Adj a' a:=G.mem_edgeSet.mp (ha.symm ▸ he)
 have hbb:G.Adj b b':=G.mem_edgeSet.mp (hb.symm ▸ hf)
 have haout:a'∉p.support:=by
   intro h
   have hshort:=p.length_dropUntil_lt_length h haa.ne
   have ha':s(a,a')=e:=by rwa [Sym2.eq_swap]
   have H:P (p.dropUntil a' h).length:=⟨a',a,b,b',ha',hb,_,hp.dropUntil h,rfl⟩
   have hmin:=Nat.find_min' hP H
   omega
 have hbout:b'∉p.support:=by
   intro h
   have hshort:=p.length_takeUntil_lt_length h hbb.ne.symm
   have hb':s(b',b)=f:=by rwa [Sym2.eq_swap]
   have H:P (p.takeUntil b' h).length:=⟨a,a',b',b,ha,hb',_,hp.takeUntil h,rfl⟩
   have hmin:=Nat.find_min' hP H
   omega
 have hab':a'≠b':=by
   intro h
   have ha':s(a,a')=e:=by rwa [Sym2.eq_swap]
   have hb':s(b',b)=f:=by rwa [Sym2.eq_swap]
   have hbf:s(a',b)=f:=by rwa [h]
   have H:P 0:=⟨a',a,a',b,ha',hbf,Walk.nil,Walk.IsPath.nil,rfl⟩
   have hmin:=Nat.find_min' hP H
   have h0:p.length=0:=by omega
   have hab:a=b:=Walk.eq_of_length_eq_zero h0
   apply hef
   rw [←ha,←hb,hab,h,Sym2.eq_swap]
 let q: G.Walk a' b' := (Walk.cons haa p).concat hbb
 have hq:q.IsPath:=by
   apply (hp.cons (h:=haa) haout).concat _ hbb
   simpa [Walk.support_cons,hab'.symm] using hbout
 refine ⟨a',b',q,hq,?_,?_,?_,?_⟩
 · change e∈((Walk.cons haa p).concat hbb).edgeSet
   rw [Walk.edgeSet_concat,Walk.edgeSet_cons,ha,hb]
   simp
 · change f∈((Walk.cons haa p).concat hbb).edgeSet
   rw [Walk.edgeSet_concat,hb]
   simp
 · rw [←ha]; simp
 · rw [←hb]; simp

theorem existsFeedbackPath {n:ℕ} (G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 (hG:G.Connected)(hcard:G.edgeFinset.card=n+1):
 ∃ (u v:Fin n) (p:G.Walk u v),p.IsPath ∧ u≠v ∧ (G.deleteEdges p.edgeSet).IsAcyclic := by
 classical
 obtain ⟨T,hle,hT⟩:=hG.exists_isTree_le
 letI:DecidableRel T.Adj:=Classical.decRel _
 have hTc:T.edgeFinset.card=n-1:=by
   have H:=hT.card_edgeFinset
   simp only [Fintype.card_fin] at H
   omega
 let E:=G.edgeFinset\T.edgeFinset
 have hn:0<n:=by
   have h:=hG.nonempty
   simpa using (Fintype.card_pos_iff.mpr h : 0<Fintype.card (Fin n))
 have hEc:E.card=2:=by
   unfold E
   rw [card_sdiff_of_subset (edgeFinset_mono hle),hcard,hTc]
   omega
 obtain ⟨e,f,hef,hE⟩:=Finset.card_eq_two.mp hEc
 have he:e∈E:=by rw [hE];simp
 have hf:f∈E:=by rw [hE];simp
 obtain ⟨u,v,p,hp,hep,hfp,hue,hvf⟩:=twoEdgesPath G hG e f
   (mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1) (mem_edgeFinset.mp (Finset.mem_sdiff.mp hf).1) hef
 have huv:u≠v:=by
   intro H
   subst v
   have H:=Walk.isPath_iff_eq_nil.mp hp
   rw [H,Walk.edgeSet_nil] at hep
   exact Set.notMem_empty _ hep
 have hsub:G.deleteEdges p.edgeSet≤T:=by
   intro a b hab
   obtain ⟨hGab,hnot⟩:=deleteEdges_adj.mp hab
   by_contra hTnot
   have hh:s(a,b)∈E:=Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr hGab),fun h=>hTnot (T.mem_edgeSet.mp (mem_edgeFinset.mp h))⟩
   rw [hE] at hh
   rcases Finset.mem_insert.mp hh with h|h
   · exact hnot (h.symm ▸ hep)
   · have hh':s(a,b)=f:=Finset.mem_singleton.mp h
     exact hnot (hh'.symm ▸ hfp)
 exact ⟨u,v,p,hp,huv,hT.isAcyclic.anti hsub⟩

end E583Bicyclic


open SimpleGraph Finset
open Erdos583TreeDecomp

namespace E583Bicyclic

-- Lift the previously verified forest path decomposition and include the
-- deleted path. This adapts the lift within @longvvy's forest_path_decomp.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/proofs/Erdos583.erdos_583.R1.H2.R2.H1.R1.H1.lean#L213-L363 (via LTS Wiki)
-- Credit: @longvvy
theorem feedbackPathBudget {n:ℕ}(F:SimpleGraph (Fin n))[DecidableRel F.Adj]
 {u v:Fin n}(q:F.Walk u v)(hq:q.IsPath)(huv:u≠v)
 [DecidableRel (F.deleteEdges q.edgeSet).Adj]
 (hacyc:(F.deleteEdges q.edgeSet).IsAcyclic)
 (hbudget:(oddSet (F.deleteEdges q.edgeSet)).card+2≤2*((n+1)/2)):
 ∃ D:Finset F.Subgraph, (∀ H∈D,Erdos583.IsPathSubgraph H) ∧ F.IsDecomposition D ∧ D.card≤(n+1)/2:=by
 classical
 let F':=F.deleteEdges q.edgeSet
 change (oddSet F').card+2≤2*((n+1)/2) at hbudget
 have hle:F'≤F:=deleteEdges_le _
 obtain ⟨D',hpaths',hdec',hcard'⟩:=forest_path_decomp F'.edgeFinset.card n F' hacyc rfl

 let f : F' →g F := SimpleGraph.Hom.ofLE hle
 have hf : Function.Injective f := fun _ _ h => h
 have hEdge : ∀ H : F'.Subgraph, (H.map f).edgeSet = H.edgeSet := by
   intro H
   rw [Subgraph.edgeSet_map]
   have hmap : Sym2.map f = id := by
     funext e
     refine Sym2.ind (fun _ _ => rfl) e
   rw [hmap, Set.image_id]
 let D_lift : Finset F.Subgraph := D'.image (Subgraph.map f)
 let D : Finset F.Subgraph := insert q.toSubgraph D_lift
 have hdisj_q : ∀ H' : F'.Subgraph, Disjoint q.toSubgraph.edgeSet (H'.map f).edgeSet := by
   intro H'
   rw [Walk.edgeSet_toSubgraph, hEdge, Set.disjoint_left]
   intro e heq heH
   have heF' : e ∈ F'.edgeSet := H'.edgeSet_subset heH
   rw [edgeSet_deleteEdges] at heF'
   exact heF'.2 heq
 refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
 · intro H hH
   rcases Finset.mem_insert.mp hH with rfl | hH_lift
   · exact ⟨u, v, q, hq, rfl⟩
   · rcases Finset.mem_image.mp hH_lift with ⟨H', hH', rfl⟩
     obtain ⟨a, b, p, hp, rfl⟩ := hpaths' H' hH'
     exact ⟨f a, f b, p.map f, (Walk.isPath_map_iff_of_injective hf).mpr hp,
       (Walk.toSubgraph_map f p).symm⟩
 · intro H₁ hH₁ H₂ hH₂ hne_H
   change Disjoint H₁.edgeSet H₂.edgeSet
   rcases Finset.mem_insert.mp hH₁ with rfl | h₁ <;>
     rcases Finset.mem_insert.mp hH₂ with rfl | h₂
   · exact False.elim (hne_H rfl)
   · rcases Finset.mem_image.mp h₂ with ⟨H₂', _, rfl⟩
     exact hdisj_q H₂'
   · rcases Finset.mem_image.mp h₁ with ⟨H₁', _, rfl⟩
     exact (hdisj_q H₁').symm
   · rcases Finset.mem_image.mp h₁ with ⟨H₁', hH₁', rfl⟩
     rcases Finset.mem_image.mp h₂ with ⟨H₂', hH₂', rfl⟩
     rw [hEdge, hEdge]
     exact hdec'.1 hH₁' hH₂' (fun h => hne_H (congrArg (Subgraph.map f) h))
 · ext e
   simp only [D, Finset.mem_insert, Set.mem_iUnion, exists_prop]
   constructor
   · rintro ⟨H, _, heH⟩
     exact H.edgeSet_subset heH
   · intro heF
     by_cases heq : e ∈ q.edgeSet
     · exact ⟨q.toSubgraph, Or.inl rfl, by rwa [Walk.edgeSet_toSubgraph]⟩
     · have heF' : e ∈ F'.edgeSet := by
         rw [edgeSet_deleteEdges]
         exact ⟨heF, heq⟩
       rw [← hdec'.2, Set.mem_iUnion₂] at heF'
       obtain ⟨H', hH', heH'⟩ := heF'
       exact ⟨H'.map f, Or.inr (Finset.mem_image_of_mem _ hH'), by rwa [hEdge]⟩
 · have hD_le : D.card ≤ D'.card + 1 :=
     (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
   omega

end E583Bicyclic


open SimpleGraph Finset Erdos583TreeDecomp

namespace E583Bicyclic

theorem oddPathCount {n:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 {u v:Fin n}(q:G.Walk u v)(hq:q.IsPath)(huv:u≠v)
 [DecidableRel (G.deleteEdges q.edgeSet).Adj]:
 (oddSet (G.deleteEdges q.edgeSet)).card≤(oddSet G).card+2 :=by
 classical
 let F:=G.deleteEdges q.edgeSet
 have hsub:oddSet F⊆oddSet G∪{u,v}:=by
   intro w hw
   by_cases hwu:w=u
   · simp [hwu]
   by_cases hwv:w=v
   · simp [hwv]
   have H:=degree_deleteEdges_path q hq w
   change F.degree w+(if u=v then 0 else if w=u∨w=v then 1 else if w∈q.support then 2 else 0)=G.degree w at H
   simp only [if_neg huv,hwu,hwv,or_self,if_false] at H
   have Hodd:Odd (F.degree w):=(mem_filter.mp hw).2
   rw [Nat.odd_iff] at Hodd
   have Hgo:Odd (G.degree w):=by
      rw [Nat.odd_iff]
      split_ifs at H <;> omega
   exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,Hgo⟩))
 have H:=card_le_card hsub
 exact H.trans ((card_union_le _ _).trans (by simp [huv]))

theorem oddPathCountEndpoint {n:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 {u v:Fin n}(q:G.Walk u v)(hq:q.IsPath)(huv:u≠v)
 [DecidableRel (G.deleteEdges q.edgeSet).Adj]
 (hodd:Odd (G.degree u)∨Odd (G.degree v)):
 (oddSet (G.deleteEdges q.edgeSet)).card≤(oddSet G).card:=by
 classical
 let F:=G.deleteEdges q.edgeSet
 have hhelp (a b:Fin n)(ha:Odd (G.degree a))(hab:(a=u∧b=v)∨(a=v∧b=u)):
   oddSet F⊆(oddSet G).erase a∪{b}:=by
    intro w hw
    have H:=degree_deleteEdges_path q hq w
    change F.degree w+(if u=v then 0 else if w=u∨w=v then 1 else if w∈q.support then 2 else 0)=G.degree w at H
    have Hodd:Odd (F.degree w):=(mem_filter.mp hw).2
    rw [Nat.odd_iff] at Hodd
    by_cases hwa:w=a
    · subst w
      have Hwu:a=u∨a=v:=by tauto
      simp only [if_neg huv,Hwu,if_true] at H
      rw [Nat.odd_iff] at ha
      omega
    by_cases hwb:w=b
    · simp [hwb]
    have Hwu:w≠u:=by rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    have Hwv:w≠v:=by rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    simp only [if_neg huv,Hwu,Hwv,or_self,if_false] at H
    have Hgo:Odd (G.degree w):=by
      rw [Nat.odd_iff]
      split_ifs at H <;> omega
    exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨hwa,mem_filter.mpr ⟨mem_univ _,Hgo⟩⟩))
 change (oddSet F).card≤(oddSet G).card
 rcases hodd with h|h
 · have H:=card_le_card (hhelp u v h (Or.inl ⟨rfl,rfl⟩))
   have Hu:u∈oddSet G:=mem_filter.mpr ⟨mem_univ _,h⟩
   have HH:=card_erase_add_one Hu
   have HH':=((card_union_le ((oddSet G).erase u) {v}))
   rw [card_singleton] at HH'
   omega
 · have H:=card_le_card (hhelp v u h (Or.inr ⟨rfl,rfl⟩))
   have Hu:v∈oddSet G:=mem_filter.mpr ⟨mem_univ _,h⟩
   have HH:=card_erase_add_one Hu
   have HH':=((card_union_le ((oddSet G).erase v) {u}))
   rw [card_singleton] at HH'
   omega

theorem pathBudgetOfEven {n:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 {u v:Fin n}(q:G.Walk u v)(hq:q.IsPath)(huv:u≠v)
 [DecidableRel (G.deleteEdges q.edgeSet).Adj]
 (hacyc:(G.deleteEdges q.edgeSet).IsAcyclic)
 (hE:2≤(univ.filter fun w=>Even (G.degree w)).card)
 (hcase:3≤(univ.filter fun w=>Even (G.degree w)).card∨Odd (G.degree u)∨Odd (G.degree v)):
 ∃ D:Finset G.Subgraph,(∀ H∈D,Erdos583.IsPathSubgraph H)∧G.IsDecomposition D∧D.card≤(n+1)/2:=by
 classical
 have H:=OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1.evenOddCount G
 change _+(oddSet G).card=n at H
 have hpar: (oddSet G).card % 2=0:=by
   have HH:=G.even_card_odd_degree_vertices
   exact Nat.even_iff.mp HH
 apply feedbackPathBudget G q hq huv hacyc
 rcases hcase with h|h
 · have hh:=oddPathCount G q hq huv
   omega
 · have hh:=oddPathCountEndpoint G q hq huv h
   omega

end E583Bicyclic


open SimpleGraph Finset

namespace E583Bicyclic

theorem missingPairTree {n:ℕ}(G T:SimpleGraph (Fin n))
 [DecidableRel G.Adj][DecidableRel T.Adj](hle:T≤G)(hT:T.IsTree)
 (hG:G.Connected)(hcard:G.edgeFinset.card=n+1):
 ∃ e f:Sym2 (Fin n), e≠f ∧ G.edgeFinset\T.edgeFinset={e,f}:=by
 have hTc:T.edgeFinset.card=n-1:=by
   have H:=hT.card_edgeFinset
   simp only [Fintype.card_fin] at H
   omega
 have hn:0<n:=by
   simpa using (Fintype.card_pos_iff.mpr hG.nonempty : 0<Fintype.card (Fin n))
 apply Finset.card_eq_two.mp
 rw [card_sdiff_of_subset (edgeFinset_mono hle),hcard,hTc]
 omega

theorem acyclicOfMissingPair {n:ℕ}(G T:SimpleGraph (Fin n))
 [DecidableRel G.Adj][DecidableRel T.Adj](hT:T.IsTree)
 {e f:Sym2 (Fin n)}(hE:G.edgeFinset\T.edgeFinset={e,f})
 {u v:Fin n}(p:G.Walk u v)(hep:e∈p.edgeSet)(hfp:f∈p.edgeSet):
 (G.deleteEdges p.edgeSet).IsAcyclic:=by
 classical
 have hsub:G.deleteEdges p.edgeSet≤T:=by
   intro a b hab
   obtain ⟨hGab,hnot⟩:=deleteEdges_adj.mp hab
   by_contra hTnot
   have hh:s(a,b)∈G.edgeFinset\T.edgeFinset:=Finset.mem_sdiff.mpr
       ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr hGab),fun h=>hTnot (T.mem_edgeSet.mp (mem_edgeFinset.mp h))⟩
   rw [hE] at hh
   rcases Finset.mem_insert.mp hh with h|h
   · exact hnot (h.symm ▸ hep)
   · have hh':s(a,b)=f:=Finset.mem_singleton.mp h
     exact hnot (hh'.symm ▸ hfp)
 exact hT.isAcyclic.anti hsub

theorem oddNonbridgeFeedback {n:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 (hG:G.Connected)(hcard:G.edgeFinset.card=n+1)
 (a b:Fin n)(hab:G.Adj a b)(ha:Odd (G.degree a))(hb:Odd (G.degree b))
 (hbridge:¬G.IsBridge s(a,b)):
 ∃ (u v:Fin n)(p:G.Walk u v),p.IsPath∧u≠v∧(G.deleteEdges p.edgeSet).IsAcyclic∧Odd (G.degree u):=by
 classical
 let G':=G.deleteEdges {s(a,b)}
 have hG':G'.Connected:=hG.connected_delete_edge_of_not_isBridge hbridge
 obtain ⟨T,hTle,hT⟩:=hG'.exists_isTree_le
 letI:DecidableRel T.Adj:=Classical.decRel _
 have hle:T≤G:=hTle.trans (deleteEdges_le _)
 obtain ⟨e,f,hef,hE⟩:=missingPairTree G T hle hT hG hcard
 have heab:s(a,b)∈G.edgeFinset\T.edgeFinset:=by
   refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab),?_⟩
   intro h
   have H:=hTle (T.mem_edgeSet.mp (mem_edgeFinset.mp h))
   exact (deleteEdges_adj.mp H).2 (Set.mem_singleton _)
 have hother:∃ f:Sym2 (Fin n),s(a,b)≠f∧G.edgeFinset\T.edgeFinset={s(a,b),f}:=by
   rw [hE] at heab
   rcases mem_insert.mp heab with h|h
   · exact ⟨f,h ▸ hef,by rw [hE,h]⟩
   · have h':s(a,b)=f:=mem_singleton.mp h
     refine ⟨e,?_ ,?_⟩
     · rw [h'];exact hef.symm
     · rw [hE,h',pair_comm]
 obtain ⟨f,hnef,hEF⟩:=hother
 have hf:f∈G.edgeFinset:=by
   have H:f∈G.edgeFinset\T.edgeFinset:=by rw [hEF];simp
   exact (mem_sdiff.mp H).1
 obtain ⟨u,v,p,hp,hep,hfp,hu,hv⟩:=twoEdgesPath G hG s(a,b) f (G.mem_edgeSet.mpr hab) (mem_edgeFinset.mp hf) hnef
 have huv:u≠v:=by
   intro H;subst v
   have H:=Walk.isPath_iff_eq_nil.mp hp
   rw [H,Walk.edgeSet_nil] at hep
   exact Set.notMem_empty _ hep
 have hpu:Odd (G.degree u):=by
   rcases Sym2.mem_iff.mp hu with rfl|rfl
   · exact ha
   · exact hb
 exact ⟨u,v,p,hp,huv,acyclicOfMissingPair G T hT hEF p hep hfp,hpu⟩

theorem evenPairForest {n:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 (x y:Fin n)(hxy:x≠y)
 (hodd:∀ w,w≠x→w≠y→Odd (G.degree w))
 (hbridges:∀ a b:Fin n,G.Adj a b→Odd (G.degree a)→Odd (G.degree b)→G.IsBridge s(a,b)):
 ∃ H:SimpleGraph (Fin n),H≤G∧H.IsAcyclic∧
    (∀ a b,G.Adj a b→¬H.Adj a b→(a=x∧Odd (G.degree b))∨(b=x∧Odd (G.degree a))) :=by
 classical
 let H:SimpleGraph (Fin n):={
   Adj:=fun a b=>G.Adj a b∧¬((a=x∧Odd (G.degree b))∨(b=x∧Odd (G.degree a)))
   symm:=by constructor; intro a b h;exact ⟨h.1.symm,fun t=>h.2 t.symm⟩
   loopless:=by constructor; intro a h;exact G.loopless.irrefl a h.1 }
 have hle:H≤G:=fun _ _ h=>h.1
 have hmissing:∀ a b,G.Adj a b→¬H.Adj a b→(a=x∧Odd (G.degree b))∨(b=x∧Odd (G.degree a)):=by
   intro a b hab h
   by_contra Hnot
   exact h ⟨hab,Hnot⟩
 refine ⟨H,hle,?_,hmissing⟩
 intro u p hp
 have hpg (e:Sym2 (Fin n))(he:e∈p.edges):e∈G.edgeSet:=edgeSet_mono hle (p.edges_subset_edgeSet he)
 have hpG:(p.transfer G hpg).IsCycle:=hp.transfer hpg
 have hstar:∀ e,e∈p.edges→e∈(starGraph y).edgeSet:=by
   intro e
   refine Sym2.ind (fun a b he=>?_) e
   have hH:H.Adj a b:=H.mem_edgeSet.mp (p.edges_subset_edgeSet he)
   have hGab:=hle hH
   apply (starGraph y).mem_edgeSet.mpr
   rw [starGraph_adj]
   refine ⟨hGab.ne,?_⟩
   by_contra hy
   have hay:a≠y:=fun h=>hy (Or.inl h)
   have hby:b≠y:=fun h=>hy (Or.inr h)
   have hax:a≠x:=by
     intro h
     have hbx:b≠x:=fun hh=>hGab.ne (h.trans hh.symm)
     exact hH.2 (Or.inl ⟨h,hodd b hbx hby⟩)
   have hbx:b≠x:=by
     intro h
     exact hH.2 (Or.inr ⟨h,hodd a hax hay⟩)
   have hb:=hbridges a b hGab (hodd a hax hay) (hodd b hbx hby)
   exact hb.notMem_edges_of_isCycle hpG (by simpa using he)
 exact (isAcyclic_starGraph y) (p.transfer _ hstar) (hp.transfer hstar)

theorem twoEvenFeedback {n:ℕ}(G:SimpleGraph (Fin n))[DecidableRel G.Adj]
 (hG:G.Connected)(hcard:G.edgeFinset.card=n+1)
 (hE:(univ.filter fun w=>Even (G.degree w)).card=2):
 ∃ (u v:Fin n)(p:G.Walk u v),p.IsPath∧u≠v∧(G.deleteEdges p.edgeSet).IsAcyclic∧
    (Odd (G.degree u)∨Odd (G.degree v)):=by
 classical
 by_cases h:∃ a b:Fin n,G.Adj a b∧Odd (G.degree a)∧Odd (G.degree b)∧¬G.IsBridge s(a,b)
 · obtain ⟨a,b,hab,ha,hb,hbr⟩:=h
   obtain ⟨u,v,p,hp,huv,hac,ho⟩:=oddNonbridgeFeedback G hG hcard a b hab ha hb hbr
   exact ⟨u,v,p,hp,huv,hac,Or.inl ho⟩
 have hbr:∀ a b:Fin n,G.Adj a b→Odd (G.degree a)→Odd (G.degree b)→G.IsBridge s(a,b):=by
   intro a b hab ha hb
   by_contra H
   exact h ⟨a,b,hab,ha,hb,H⟩
 obtain ⟨x,y,hxy,heq⟩:=Finset.card_eq_two.mp hE
 have hodd:∀ w,w≠x→w≠y→Odd (G.degree w):=by
   intro w hx hy
   apply Nat.not_even_iff_odd.mp
   intro he
   have H:w∈(univ:Finset (Fin n)).filter (fun w=>Even (G.degree w)):=mem_filter.mpr ⟨mem_univ _,he⟩
   rw [heq] at H
   simp [hx,hy] at H
 obtain ⟨H,hHG,hH,hmissing⟩:=evenPairForest G x y hxy hodd hbr
 obtain ⟨T,hHT,hTG,hT⟩:=hG.exists_isTree_le_of_le_of_isAcyclic hHG hH
 letI:DecidableRel T.Adj:=Classical.decRel _
 obtain ⟨e,f,hef,hEF⟩:=missingPairTree G T hTG hT hG hcard
 have hextra (r:Sym2 (Fin n))(hr:r∈G.edgeFinset\T.edgeFinset):
    ∃ a:Fin n,r=s(x,a)∧Odd (G.degree a)∧G.Adj x a:=by
   revert hr
   refine Sym2.ind (fun a b hr=>?_) r
   have hab:=G.mem_edgeSet.mp (mem_edgeFinset.mp (mem_sdiff.mp hr).1)
   have hnot:¬H.Adj a b:=fun h=> (mem_sdiff.mp hr).2 (mem_edgeFinset.mpr (T.mem_edgeSet.mpr (hHT h)))
   rcases hmissing a b hab hnot with ⟨rfl,hb⟩|⟨rfl,ha⟩
   · exact ⟨b,rfl,hb,hab⟩
   · exact ⟨a,Sym2.eq_swap,ha,hab.symm⟩
 have he:e∈G.edgeFinset\T.edgeFinset:=by rw [hEF];simp
 have hf:f∈G.edgeFinset\T.edgeFinset:=by rw [hEF];simp
 obtain ⟨a,ha,hoa,hxa⟩:=hextra e he
 obtain ⟨b,hb,hob,hxb⟩:=hextra f hf
 have hab:a≠b:=fun h=>hef (ha.trans (h ▸ hb).symm)
 let p:G.Walk a b:=Walk.cons hxa.symm hxb.toWalk
 have hp:p.IsPath:=hxb.isPath_toWalk.cons (by simp [hab,hxa.ne.symm])
 have hep:e∈p.edgeSet:=by rw [ha];simp [p,Sym2.eq_swap]
 have hfp:f∈p.edgeSet:=by rw [hb];simp [p]
 exact ⟨a,b,p,hp,hab,acyclicOfMissingPair G T hT hEF p hep hfp,Or.inl hoa⟩

end E583Bicyclic


open SimpleGraph Finset

namespace E583Bicyclic
theorem exactBicyclic : OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1.H1:=by
 classical
 intro n hn G _ hG hcyc hdense htwin hleaf heven htwo hsmall hbudget hcard
 by_cases he:3≤(univ.filter fun w=>Even (G.degree w)).card
 · obtain ⟨u,v,p,hp,huv,hac⟩:=existsFeedbackPath G hG hcard
   exact pathBudgetOfEven G p hp huv hac htwo (Or.inl he)
 · obtain ⟨u,v,p,hp,huv,hac,ho⟩:=twoEvenFeedback G hG hcard (by omega)
   exact pathBudgetOfEven G p hp huv hac htwo (Or.inr ho)
end E583Bicyclic

theorem OMA.solution : OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1_H2_R1.H1 := E583Bicyclic.exactBicyclic
