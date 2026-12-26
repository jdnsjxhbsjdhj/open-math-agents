import OMAReductions.R_Erdos583_erdos_583_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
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

private def oddSet {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => Odd (F.degree v))

private theorem extend_start_to_leaf {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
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

private theorem extend_path_to_leaves {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.IsAcyclic) {u v : Fin n} (p : F.Walk u v) (hp : p.IsPath) (hl : 1 ≤ p.length) :
    ∃ (u' v' : Fin n) (q : F.Walk u' v'),
      q.IsPath ∧ 1 ≤ q.length ∧ F.degree u' = 1 ∧ F.degree v' = 1 := by
  obtain ⟨u', q₁, hq₁, hl₁, hdeg₁⟩ := extend_start_to_leaf F hF (n - p.length) p hp hl le_rfl
  have hrev_path : q₁.reverse.IsPath := (Walk.isPath_reverse_iff q₁).mpr hq₁
  have hrev_len : 1 ≤ q₁.reverse.length := by simpa using hl₁
  obtain ⟨v', q₂, hq₂, hl₂, hdeg₂⟩ :=
    extend_start_to_leaf F hF (n - q₁.reverse.length) q₁.reverse hrev_path hrev_len le_rfl
  exact ⟨u', v', q₂.reverse, (Walk.isPath_reverse_iff q₂).mpr hq₂, by simpa using hl₂, hdeg₁, hdeg₂⟩

private theorem degree_deleteEdges_singleton {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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

private theorem degree_deleteEdges_path {n : ℕ} {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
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

private theorem forest_path_decomp :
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

theorem OMA.solution : OMA.R_Erdos583_erdos_583_R1_H2_R2_H1_R1.H1 := by
  intro n T _ hT
  obtain ⟨D, hpaths, hdec, hcard⟩ :=
    Erdos583TreeDecomp.forest_path_decomp T.edgeFinset.card n T hT.isAcyclic rfl
  exact ⟨D, hpaths, hdec, by
    change 2 * D.card ≤ _ at hcard
    unfold Erdos583TreeDecomp.oddSet at hcard
    omega⟩
