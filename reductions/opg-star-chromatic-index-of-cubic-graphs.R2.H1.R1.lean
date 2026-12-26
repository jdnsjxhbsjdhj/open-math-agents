import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R2

-- Reduction opg-star-chromatic-index-of-cubic-graphs.R2.H1.R1 of step opg-star-chromatic-index-of-cubic-graphs.R2.H1

/-!
# Refinement of `opg-star-chromatic-index-of-cubic-graphs.R2.H1`: small edge sets, `Δ ≤ 2` multigraphs, and simple vs. parallel-edge split

`R2.H1` states that every loopless subcubic multigraph `G : Graph (Fin n) (Fin m)` with `7 ≤ m`
and at least one vertex of degree `≤ 2` admits a star 6-edge-coloring.

This reduction unconditionally discharges two infinite families in-file:
1. All graphs with `G.edgeSet.ncard ≤ 6` (closing the gap between the index bound `7 ≤ m` and the
   actual edge count `G.edgeSet.ncard`), via an injective coloring into `Fin 6`.
2. All loopless multigraphs of maximum degree `≤ 2` (`∀ v, (G.incidenceSet v).ncard ≤ 2`, covering
   all paths, cycles, and 2-cycles of parallel edges), via direct induction on `G.edgeSet.ncard`:
   deleting an edge `e0 = uv` leaves at most 4 edges at distance `≤ 2` from `e0`, so `e0` can be
   colored outside those `≤ 4` colors in `Fin 6`, ruling out both adjacent conflicts and any
   bichromatic `P_5` or `C_4` containing `e0`.

The remaining open cases are cleanly split into two disjoint, strictly weaker hypotheses:
* `H1`: simple subcubic loopless graphs with `7 ≤ G.edgeSet.ncard`, at least one vertex of degree
  `≤ 2`, and at least one vertex of degree `3`;
* `H2`: non-simple subcubic loopless multigraphs with `7 ≤ G.edgeSet.ncard`, at least one vertex of
  degree `≤ 2`, at least one vertex of degree `3`, and at least one pair of parallel edges.
-/

namespace OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2_H1_R1

open OMA.S_opg_star_chromatic_index_of_cubic_graphs

private lemma ncard_ge_three_of_triple {α : Type*} {s : Set α} {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hfin : s.Finite) :
    3 ≤ s.ncard := by
  have hsub : ({a, b, c} : Set α) ⊆ s := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac])]
    rw [Set.ncard_insert_of_notMem (by simp [hbc])]
    simp
  calc 3 = ({a, b, c} : Set α).ncard := hcard.symm
    _ ≤ s.ncard := Set.ncard_le_ncard hsub hfin

private lemma starColorable_of_ncard_le_six {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hcard : G.edgeSet.ncard ≤ 6) :
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col := by
  classical
  have hfin : Fintype.card G.edgeSet ≤ 6 := by
    simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hcard
  let e := Fintype.equivFin G.edgeSet
  refine ⟨fun x => Fin.castLE hfin (e x),
    OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2.injective_isStarEdgeColoring G _ ?_⟩
  intro x y h
  apply e.injective
  exact Fin.ext (by simpa using congrArg Fin.val h)

private lemma exists_dist_le_two_cover {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    (hdeg : ∀ v, (G.incidenceSet v).ncard ≤ 2) {e0 : Fin m} {u : Fin n}
    (he0 : G.Inc e0 u) :
    ∃ S : Finset (Fin m), S.card ≤ 2 ∧
      ∀ g ∈ (G.deleteEdges {e0}).edgeSet,
        ((G.deleteEdges {e0}).Inc g u ∨
          ∃ f ∈ (G.deleteEdges {e0}).edgeSet, (G.deleteEdges {e0}).Inc f u ∧
            ∃ w, (G.deleteEdges {e0}).Inc f w ∧ (G.deleteEdges {e0}).Inc g w) → g ∈ S := by
  classical
  let G' := G.deleteEdges {e0}
  by_cases hemp : (G'.incidenceSet u).Nonempty
  · obtain ⟨f0, hf0⟩ := hemp
    have hf0_inc : G'.Inc f0 u := by rw [Graph.mem_incidenceSet] at hf0; exact hf0
    have hf0_ne : f0 ≠ e0 := by
      have := (Graph.deleteEdges_inc.mp hf0_inc).2
      simpa using this
    have huniq : ∀ f, G'.Inc f u → f = f0 := by
      intro f hf
      by_contra hne
      have hf_ne : f ≠ e0 := by
        have := (Graph.deleteEdges_inc.mp hf).2
        simpa using this
      have hsub : ({e0, f0, f} : Set (Fin m)) ⊆ G.incidenceSet u := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · rw [Graph.mem_incidenceSet]; exact he0
        · rw [Graph.mem_incidenceSet]; exact (Graph.deleteEdges_inc.mp hf0_inc).1
        · rw [Graph.mem_incidenceSet]; exact (Graph.deleteEdges_inc.mp hf).1
      have hcard3 : ({e0, f0, f} : Set (Fin m)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hf0_ne, Ne.symm hf_ne])]
        rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hne])]
        simp
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hu := hdeg u
      omega
    obtain ⟨w, hw⟩ := hf0_inc
    have hw_G : G.IsLink f0 u w := by
      have h := hw
      rw [Graph.deleteEdges_isLink] at h
      exact h.1
    refine ⟨(G.incidenceSet w).toFinset, ?_, ?_⟩
    · simpa [Set.ncard_eq_toFinset_card'] using hdeg w
    · intro g _ hg
      rcases hg with hgu | ⟨f, _, hfu, x, hfx, hgx⟩
      · have hgf0 : g = f0 := huniq g hgu
        rw [hgf0]
        exact Set.mem_toFinset.mpr (by rw [Graph.mem_incidenceSet]; exact hw_G.inc_right)
      · have hff0 : f = f0 := huniq f hfu
        rw [hff0] at hfx
        have hxu_or_w : x = u ∨ x = w := by
          obtain ⟨y, hy⟩ := hfx
          rcases hw.eq_and_eq_or_eq_and_eq hy with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        rcases hxu_or_w with rfl | rfl
        · have hgf0 : g = f0 := huniq g hgx
          rw [hgf0]
          exact Set.mem_toFinset.mpr (by rw [Graph.mem_incidenceSet]; exact hw_G.inc_right)
        · have hgw : G.Inc g x := (Graph.deleteEdges_inc.mp hgx).1
          exact Set.mem_toFinset.mpr (by rw [Graph.mem_incidenceSet]; exact hgw)
  · refine ⟨∅, by simp, ?_⟩
    intro g _ hg
    rcases hg with hgu | ⟨f, _, hfu, _⟩
    · exact False.elim (hemp ⟨g, by rw [Graph.mem_incidenceSet]; exact hgu⟩)
    · exact False.elim (hemp ⟨f, by rw [Graph.mem_incidenceSet]; exact hfu⟩)

private lemma path_edges_injective {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {v : Fin 5 → Fin n} {e : Fin 4 → G.edgeSet} (hv : Function.Injective v)
    (hlink : ∀ i : Fin 4, G.IsLink (e i).val (v i.castSucc) (v i.succ)) :
    Function.Injective e := by
  intro i j hij
  have hi := hlink i
  have hj := hlink j
  rw [hij] at hi
  rcases hi.eq_and_eq_or_eq_and_eq hj with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := hv h1
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · have hval1 := congrArg Fin.val (hv h1)
    have hval2 := congrArg Fin.val (hv h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at hval1 hval2
    omega

private lemma cycle_edges_injective {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {v : Fin 4 → Fin n} {e : Fin 4 → G.edgeSet} (hv : Function.Injective v)
    (hlink : ∀ i : Fin 4, G.IsLink (e i).val (v i) (v (i + 1))) :
    Function.Injective e := by
  intro i j hij
  have hi := hlink i
  have hj := hlink j
  rw [hij] at hi
  rcases hi.eq_and_eq_or_eq_and_eq hj with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hv h1
  · have h1' := hv h1
    have h2' := hv h2
    have h2step : j + 1 + 1 = j := by rw [← h1', h2']
    fin_cases j <;> simp at h2step

private lemma starColorable_of_maxDeg_le_two_aux {n m : ℕ} :
    ∀ k : ℕ, ∀ G : Graph (Fin n) (Fin m), G.edgeSet.ncard = k → G.Loopless →
      (∀ v, (G.incidenceSet v).ncard ≤ 2) →
      ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col := by
  classical
  intro k
  induction k with
  | zero =>
    intro G hcard _ _
    have hemp : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hcard
    refine ⟨fun e => False.elim (by simpa [hemp] using e.2), ?_, ?_, ?_⟩
    · intro e; exact False.elim (by simpa [hemp] using e.2)
    · intro _ e; exact False.elim (by simpa [hemp] using (e 0).2)
    · intro _ e; exact False.elim (by simpa [hemp] using (e 0).2)
  | succ k ih =>
    intro G hcard hloop hdeg
    have hne : G.edgeSet.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Set.ncard_empty] at hcard
      omega
    obtain ⟨e0, he0_mem⟩ := hne
    let G' := G.deleteEdges {e0}
    have hcard' : G'.edgeSet.ncard = k := by
      have h1 : G'.edgeSet = G.edgeSet \ {e0} := Graph.edgeSet_deleteEdges G {e0}
      rw [h1, Set.ncard_sdiff_singleton_of_mem he0_mem]
      omega
    have hloop' : G'.Loopless := hloop.anti Graph.deleteEdges_le
    have hdeg' : ∀ v, (G'.incidenceSet v).ncard ≤ 2 := by
      intro v
      have hsub : G'.incidenceSet v ⊆ G.incidenceSet v := by
        intro e he
        rw [Graph.mem_incidenceSet] at he ⊢; exact (Graph.deleteEdges_inc.mp he).1
      exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (hdeg v)
    obtain ⟨col', hcol'⟩ := ih G' hcard' hloop' hdeg'
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he0_mem
    obtain ⟨Su, hSu_card, hSu⟩ := exists_dist_le_two_cover hdeg huv.inc_left
    obtain ⟨Sv, hSv_card, hSv⟩ := exists_dist_le_two_cover hdeg huv.inc_right
    let badEdges : Finset (Fin m) := Su ∪ Sv
    have hbad_card : badEdges.card ≤ 4 := by
      calc (Su ∪ Sv).card ≤ Su.card + Sv.card := Finset.card_union_le Su Sv
        _ ≤ 2 + 2 := Nat.add_le_add hSu_card hSv_card
        _ = 4 := rfl
    let badColors : Finset (Fin 6) :=
      (badEdges.filter (fun x : Fin m => x ∈ G'.edgeSet)).image
        (fun x : Fin m => if h : x ∈ G'.edgeSet then col' ⟨x, h⟩ else 0)
    have hbadCol_card : badColors.card ≤ 4 := by
      calc badColors.card
          ≤ (badEdges.filter (fun x : Fin m => x ∈ G'.edgeSet)).card := Finset.card_image_le
        _ ≤ badEdges.card := Finset.card_filter_le _ _
        _ ≤ 4 := hbad_card
    have hex_col : ∃ c : Fin 6, c ∉ badColors := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin 6)) ⊆ badColors := fun c _ => hall c
      have h6 : 6 ≤ badColors.card := by
        simpa using Finset.card_le_card hsub
      omega
    obtain ⟨c0, hc0⟩ := hex_col
    have hc0_ne : ∀ g : G'.edgeSet, g.1 ∈ badEdges → col' g ≠ c0 := by
      intro g hg hEq
      apply hc0
      rw [← hEq]
      refine Finset.mem_image.mpr ⟨g.1, Finset.mem_filter.mpr ⟨hg, g.2⟩, ?_⟩
      simp [g.2]
    let col : G.edgeSet → Fin 6 := fun e =>
      if h : e.1 = e0 then c0 else col' ⟨e.1, by
        rw [Graph.edgeSet_deleteEdges]
        exact ⟨e.2, by simpa using h⟩⟩
    have hcol_e0 : ∀ e : G.edgeSet, e.1 = e0 → col e = c0 := by
      intro e he; simp [col, he]
    have hcol_ne : ∀ (e : G.edgeSet) (h : e.1 ≠ e0),
        col e = col' ⟨e.1, by rw [Graph.edgeSet_deleteEdges]; exact ⟨e.2, by simpa using h⟩⟩ := by
      intro e h; simp [col, h]
    have h_e0_inc_uv : ∀ x, G.Inc e0 x → x = u ∨ x = v := by
      intro x hx
      obtain ⟨y, hy⟩ := hx
      rcases huv.eq_and_eq_or_eq_and_eq hy with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    have h_adj_ne : ∀ (e g : G.edgeSet), e.1 = e0 → g.1 ≠ e0 →
        (∃ x, G.Inc e.1 x ∧ G.Inc g.1 x) → col e ≠ col g := by
      intro e g he hg ⟨x, hxe, hxg⟩
      rw [hcol_e0 e he, hcol_ne g hg]
      rw [he] at hxe
      have hg' : g.1 ∈ G'.edgeSet := by rw [Graph.edgeSet_deleteEdges]; exact ⟨g.2, by simpa using hg⟩
      have hxg' : G'.Inc g.1 x := Graph.deleteEdges_inc.mpr ⟨hxg, by simpa using hg⟩
      have hbad : g.1 ∈ badEdges := by
        rcases h_e0_inc_uv x hxe with rfl | rfl
        · exact Finset.mem_union_left _ (hSu g.1 hg' (Or.inl hxg'))
        · exact Finset.mem_union_right _ (hSv g.1 hg' (Or.inl hxg'))
      exact (hc0_ne ⟨g.1, hg'⟩ hbad).symm
    have h_d2_ne : ∀ (e f g : G.edgeSet), e.1 = e0 → f.1 ≠ e0 → g.1 ≠ e0 →
        (∃ x, G.Inc e.1 x ∧ G.Inc f.1 x) → (∃ y, G.Inc f.1 y ∧ G.Inc g.1 y) → col e ≠ col g := by
      intro e f g he hf hg ⟨x, hxe, hxf⟩ ⟨y, hyf, hyg⟩
      rw [hcol_e0 e he, hcol_ne g hg]
      rw [he] at hxe
      have hf' : f.1 ∈ G'.edgeSet := by rw [Graph.edgeSet_deleteEdges]; exact ⟨f.2, by simpa using hf⟩
      have hg' : g.1 ∈ G'.edgeSet := by rw [Graph.edgeSet_deleteEdges]; exact ⟨g.2, by simpa using hg⟩
      have hxf' : G'.Inc f.1 x := Graph.deleteEdges_inc.mpr ⟨hxf, by simpa using hf⟩
      have hyf' : G'.Inc f.1 y := Graph.deleteEdges_inc.mpr ⟨hyf, by simpa using hf⟩
      have hyg' : G'.Inc g.1 y := Graph.deleteEdges_inc.mpr ⟨hyg, by simpa using hg⟩
      have hbad : g.1 ∈ badEdges := by
        rcases h_e0_inc_uv x hxe with rfl | rfl
        · exact Finset.mem_union_left _ (hSu g.1 hg' (Or.inr ⟨f.1, hf', hxf', y, hyf', hyg'⟩))
        · exact Finset.mem_union_right _ (hSv g.1 hg' (Or.inr ⟨f.1, hf', hxf', y, hyf', hyg'⟩))
      exact (hc0_ne ⟨g.1, hg'⟩ hbad).symm
    have hproper : ∀ e f : G.edgeSet, e ≠ f →
        (∃ x, G.Inc e.val x ∧ G.Inc f.val x) → col e ≠ col f := by
      intro e f hef ⟨x, hxe, hxf⟩
      by_cases he : e.1 = e0
      · have hf : f.1 ≠ e0 := fun h => hef (Subtype.ext (by rw [he, h]))
        exact h_adj_ne e f he hf ⟨x, hxe, hxf⟩
      · by_cases hf : f.1 = e0
        · exact (h_adj_ne f e hf he ⟨x, hxf, hxe⟩).symm
        · rw [hcol_ne e he, hcol_ne f hf]
          have he' : e.1 ∈ G'.edgeSet := by rw [Graph.edgeSet_deleteEdges]; exact ⟨e.2, by simpa using he⟩
          have hf' : f.1 ∈ G'.edgeSet := by rw [Graph.edgeSet_deleteEdges]; exact ⟨f.2, by simpa using hf⟩
          exact hcol'.1 ⟨e.1, he'⟩ ⟨f.1, hf'⟩
            (fun h => hef (Subtype.ext (congrArg (fun z : G'.edgeSet => z.1) h)))
            ⟨x, Graph.deleteEdges_inc.mpr ⟨hxe, by simpa using he⟩,
                Graph.deleteEdges_inc.mpr ⟨hxf, by simpa using hf⟩⟩
    refine ⟨col, hproper, ?_, ?_⟩
    · intro vp ep hv hlink
      have he_inj := path_edges_injective hv hlink
      by_cases hex : ∃ i : Fin 4, (ep i).1 = e0
      · obtain ⟨k, hk⟩ := hex
        have hne_k : ∀ j : Fin 4, j ≠ k → (ep j).1 ≠ e0 := fun j hjk h =>
          hjk (he_inj (Subtype.ext (by rw [h, hk])))
        have hadj : ∀ i : Fin 3, col (ep i.castSucc) ≠ col (ep i.succ) := fun i =>
          hproper (ep i.castSucc) (ep i.succ)
            (fun h => by have := he_inj h; fin_cases i <;> simp at this)
            ⟨vp i.succ.castSucc, (hlink i.castSucc).inc_right, (hlink i.succ).inc_left⟩
        fin_cases k
        · have hc01 : col (ep 0) ≠ col (ep 1) := hadj 0
          have hc12 : col (ep 1) ≠ col (ep 2) := hadj 1
          have hc02 : col (ep 0) ≠ col (ep 2) :=
            h_d2_ne (ep 0) (ep 1) (ep 2) hk (hne_k 1 (by decide)) (hne_k 2 (by decide))
              ⟨vp 1, (hlink 0).inc_right, (hlink 1).inc_left⟩
              ⟨vp 2, (hlink 1).inc_right, (hlink 2).inc_left⟩
          exact ncard_ge_three_of_triple ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ hc01 hc12 hc02 (Set.toFinite _)
        · have hc12 : col (ep 1) ≠ col (ep 2) := hadj 1
          have hc23 : col (ep 2) ≠ col (ep 3) := hadj 2
          have hc13 : col (ep 1) ≠ col (ep 3) :=
            h_d2_ne (ep 1) (ep 2) (ep 3) hk (hne_k 2 (by decide)) (hne_k 3 (by decide))
              ⟨vp 2, (hlink 1).inc_right, (hlink 2).inc_left⟩
              ⟨vp 3, (hlink 2).inc_right, (hlink 3).inc_left⟩
          exact ncard_ge_three_of_triple ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ hc12 hc23 hc13 (Set.toFinite _)
        · have hc01 : col (ep 0) ≠ col (ep 1) := hadj 0
          have hc12 : col (ep 1) ≠ col (ep 2) := hadj 1
          have hc20 : col (ep 2) ≠ col (ep 0) :=
            h_d2_ne (ep 2) (ep 1) (ep 0) hk (hne_k 1 (by decide)) (hne_k 0 (by decide))
              ⟨vp 2, (hlink 2).inc_left, (hlink 1).inc_right⟩
              ⟨vp 1, (hlink 1).inc_left, (hlink 0).inc_right⟩
          exact ncard_ge_three_of_triple ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ hc01 hc12 hc20.symm (Set.toFinite _)
        · have hc12 : col (ep 1) ≠ col (ep 2) := hadj 1
          have hc23 : col (ep 2) ≠ col (ep 3) := hadj 2
          have hc31 : col (ep 3) ≠ col (ep 1) :=
            h_d2_ne (ep 3) (ep 2) (ep 1) hk (hne_k 2 (by decide)) (hne_k 1 (by decide))
              ⟨vp 3, (hlink 3).inc_left, (hlink 2).inc_right⟩
              ⟨vp 2, (hlink 2).inc_left, (hlink 1).inc_right⟩
          exact ncard_ge_three_of_triple ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨3, rfl⟩ hc12 hc23 hc31.symm (Set.toFinite _)
      · push Not at hex
        let ep' : Fin 4 → G'.edgeSet := fun i =>
          ⟨(ep i).1, by rw [Graph.edgeSet_deleteEdges]; exact ⟨(ep i).2, by simpa using hex i⟩⟩
        have hlink' : ∀ i : Fin 4, G'.IsLink (ep' i).val (vp i.castSucc) (vp i.succ) := fun i => by
          rw [Graph.deleteEdges_isLink]
          exact ⟨hlink i, by simpa using hex i⟩
        have hcomp : col ∘ ep = col' ∘ ep' := by
          funext i
          exact hcol_ne (ep i) (hex i)
        rw [hcomp]
        exact hcol'.2.1 vp ep' hv hlink'
    · intro vc ec hv hlink
      have he_inj := cycle_edges_injective hv hlink
      by_cases hex : ∃ i : Fin 4, (ec i).1 = e0
      · obtain ⟨k, hk⟩ := hex
        have hne_k : ∀ j : Fin 4, j ≠ k → (ec j).1 ≠ e0 := fun j hjk h =>
          hjk (he_inj (Subtype.ext (by rw [h, hk])))
        have hk1 : k + 1 ≠ k := by fin_cases k <;> decide
        have hk2 : k + 2 ≠ k := by fin_cases k <;> decide
        have hk12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
        have hc01 : col (ec k) ≠ col (ec (k + 1)) :=
          hproper (ec k) (ec (k + 1)) (fun h => hk1 (he_inj h).symm)
            ⟨vc (k + 1), (hlink k).inc_right, (hlink (k + 1)).inc_left⟩
        have hc12 : col (ec (k + 1)) ≠ col (ec (k + 2)) :=
          hproper (ec (k + 1)) (ec (k + 2)) (fun h => hk12 (he_inj h))
            ⟨vc (k + 2), by simpa [add_assoc] using (hlink (k + 1)).inc_right,
                         (hlink (k + 2)).inc_left⟩
        have hc02 : col (ec k) ≠ col (ec (k + 2)) :=
          h_d2_ne (ec k) (ec (k + 1)) (ec (k + 2)) hk (hne_k (k + 1) hk1) (hne_k (k + 2) hk2)
            ⟨vc (k + 1), (hlink k).inc_right, (hlink (k + 1)).inc_left⟩
            ⟨vc (k + 2), by simpa [add_assoc] using (hlink (k + 1)).inc_right,
                         (hlink (k + 2)).inc_left⟩
        exact ncard_ge_three_of_triple ⟨k, rfl⟩ ⟨k + 1, rfl⟩ ⟨k + 2, rfl⟩
          hc01 hc12 hc02 (Set.toFinite _)
      · push Not at hex
        let ec' : Fin 4 → G'.edgeSet := fun i =>
          ⟨(ec i).1, by rw [Graph.edgeSet_deleteEdges]; exact ⟨(ec i).2, by simpa using hex i⟩⟩
        have hlink' : ∀ i : Fin 4, G'.IsLink (ec' i).val (vc i) (vc (i + 1)) := fun i => by
          rw [Graph.deleteEdges_isLink]
          exact ⟨hlink i, by simpa using hex i⟩
        have hcomp : col ∘ ec = col' ∘ ec' := by
          funext i
          exact hcol_ne (ec i) (hex i)
        rw [hcomp]
        exact hcol'.2.2 vc ec' hv hlink'

private lemma starColorable_of_maxDeg_le_two {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hloop : G.Loopless) (hdeg : ∀ v, (G.incidenceSet v).ncard ≤ 2) :
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col :=
  starColorable_of_maxDeg_le_two_aux G.edgeSet.ncard G rfl hloop hdeg

/-- Simple subcubic loopless graphs with `7 ≤ G.edgeSet.ncard`, at least one vertex of degree `≤ 2`,
and at least one vertex of degree `3`. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), 7 ≤ G.edgeSet.ncard → G.Loopless →
    (∀ v, (G.incidenceSet v).ncard ≤ 3) →
    (∃ v, (G.incidenceSet v).ncard ≤ 2) →
    (∃ v, (G.incidenceSet v).ncard = 3) →
    (∀ e f : G.edgeSet, e ≠ f → ¬ ∃ u v, G.IsLink e.val u v ∧ G.IsLink f.val u v) →
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col

/-- Non-simple subcubic loopless multigraphs with `7 ≤ G.edgeSet.ncard`, at least one vertex of
degree `≤ 2`, at least one vertex of degree `3`, and at least one pair of parallel edges. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)), 7 ≤ G.edgeSet.ncard → G.Loopless →
    (∀ v, (G.incidenceSet v).ncard ≤ 3) →
    (∃ v, (G.incidenceSet v).ncard ≤ 2) →
    (∃ v, (G.incidenceSet v).ncard = 3) →
    (∃ e f : G.edgeSet, e ≠ f ∧ ∃ u v, G.IsLink e.val u v ∧ G.IsLink f.val u v) →
    ∃ col : G.edgeSet → Fin 6, IsStarEdgeColoring G col

theorem main : H1 → H2 → OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2.H1 := by
  intro h1 h2 n m G _hm hloop hdeg hsub
  by_cases hcard : G.edgeSet.ncard ≤ 6
  · exact starColorable_of_ncard_le_six G hcard
  · have hcard7 : 7 ≤ G.edgeSet.ncard := by omega
    by_cases hdeg2 : ∀ v, (G.incidenceSet v).ncard ≤ 2
    · exact starColorable_of_maxDeg_le_two G hloop hdeg2
    · push Not at hdeg2
      obtain ⟨v3, hv3⟩ := hdeg2
      have hdeg3 : ∃ v, (G.incidenceSet v).ncard = 3 :=
        ⟨v3, by have := hdeg v3; omega⟩
      by_cases hpar : ∃ e f : G.edgeSet, e ≠ f ∧ ∃ u v, G.IsLink e.val u v ∧ G.IsLink f.val u v
      · exact h2 n m G hcard7 hloop hdeg hsub hdeg3 hpar
      · exact h1 n m G hcard7 hloop hdeg hsub hdeg3 (fun e f hef h => hpar ⟨e, f, hef, h⟩)

end OMA.R_opg_star_chromatic_index_of_cubic_graphs_R2_H1_R1
