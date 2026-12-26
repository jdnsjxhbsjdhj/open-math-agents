import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1

-- Credit: @leonardofz
open Finset SimpleGraph Arxiv.«2607.06396»

private lemma exists_cycle_of_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hev : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  classical
  by_contra hno
  push_neg at hno
  have hac : G.IsAcyclic := fun u c hc => hno u c hc
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have hbound : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩
    exact hp.length_lt.le
  have h1 : P 1 := ⟨a, b, Walk.cons hab Walk.nil, by simp [hab.ne], by simp⟩
  have hN : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec (hbound 1 h1) h1
  have hN1 : 1 ≤ Nat.findGreatest P (Fintype.card V) := Nat.le_findGreatest (hbound 1 h1) h1
  obtain ⟨u, v, p, hp, hlen⟩ := hN
  have hnil : ¬ p.Nil := by
    intro h
    rw [Walk.nil_iff_length_eq] at h
    omega
  obtain ⟨w, hw, hvw⟩ : ∃ w, G.Adj v w ∧ w ≠ p.penultimate := by
    have hdeg_pos : 0 < G.degree v := by
      have hpen : G.Adj v p.penultimate := (p.adj_penultimate hnil).symm
      exact Finset.card_pos.mpr ⟨p.penultimate, (mem_neighborFinset G v _).mpr hpen⟩
    have hdeg2 : 2 ≤ G.degree v := by
      rcases hev v with ⟨k, hk⟩
      omega
    have hne : ((G.neighborFinset v).erase p.penultimate).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase p.penultimate).card :=
        Finset.pred_card_le_card_erase
      rw [card_neighborFinset_eq_degree] at h1
      omega
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, (mem_neighborFinset G v w).mp (Finset.mem_of_mem_erase hw), (Finset.mem_erase.mp hw).1⟩
  by_cases hmem : w ∈ p.support
  · exfalso
    set q : G.Walk w v := p.dropUntil w hmem with hq_def
    have hq_path : q.IsPath := hp.dropUntil hmem
    have hcy : (Walk.cons hw q).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hq_path, ?_⟩
      intro he
      have hq_supp := hq_path.support_nodup
      cases hq_eq : q with
      | nil =>
        exact hw.ne rfl
      | @cons x y z hxy rest =>
        rw [hq_eq] at he hq_supp
        simp only [Walk.edges_cons, List.mem_cons] at he
        rcases he with heq | hrest
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hv, _⟩ | ⟨hy, _⟩
          · exact hw.ne hv
          · subst hy
            have hrest_nil : rest.Nil := by
              cases rest with
              | nil => exact Walk.Nil.nil
              | cons _ rest' =>
                exfalso
                simp only [Walk.support_cons, List.nodup_cons] at hq_supp
                exact hq_supp.2.1 (Walk.end_mem_support rest')
            have hpen_append : ∀ {a b c : V} (r : G.Walk a b) (hbc : G.Adj b c),
                (r.append (Walk.cons hbc Walk.nil)).penultimate = b := by
              intro a b c r hbc
              induction r with
              | nil => rfl
              | cons _ rest ih =>
                cases rest with
                | nil => rfl
                | cons _ _ => exact ih hbc
            have hp_eq : p = (p.takeUntil w hmem).append q :=
              (Walk.take_spec p hmem).symm
            cases rest with
            | nil =>
              rw [hq_eq] at hp_eq
              have hpen : p.penultimate = w := by
                rw [hp_eq]
                exact hpen_append (p.takeUntil w hmem) hxy
              exact hvw hpen.symm
            | cons _ _ => exact absurd hrest_nil Walk.not_nil_cons
        · have hmem_w : w ∈ rest.support :=
            Walk.snd_mem_support_of_mem_edges rest hrest
          simp only [Walk.support_cons, List.nodup_cons] at hq_supp
          exact hq_supp.1 hmem_w
    exact hac (Walk.cons hw q) hcy
  · have hp' : (p.concat hw).IsPath := hp.concat hmem hw
    have hPsucc : P (Nat.findGreatest P (Fintype.card V) + 1) :=
      ⟨u, w, p.concat hw, hp', by rw [Walk.length_concat, hlen]⟩
    have hle : Nat.findGreatest P (Fintype.card V) + 1 ≤ Nat.findGreatest P (Fintype.card V) :=
      Nat.le_findGreatest (hbound _ hPsucc) hPsucc
    omega

private lemma veblen_local {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      #G.edgeFinset = n → (∀ v, Even (G.degree v)) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ totalLength C ≤ #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ hn hev
    classical
    by_cases hemp : G.edgeFinset = ∅
    · refine ⟨0, ?_, by simp⟩
      intro e he
      rw [hemp] at he
      exact absurd he (Finset.notMem_empty e)
    · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨a, b, hab⟩ : ∃ a b : V, G.Adj a b := by
        induction e0 using Sym2.ind with
        | _ x y => exact ⟨x, y, mem_edgeFinset.mp he0⟩
      obtain ⟨u, w, hw⟩ := exists_cycle_of_even G hev hab
      let c : Cycle G := ⟨u, w, hw⟩
      let S : Finset (Sym2 V) := w.edges.toFinset
      let H : SimpleGraph V := G.deleteEdges (S : Set (Sym2 V))
      have hHle : H ≤ G := SimpleGraph.deleteEdges_le _
      have hSsub : S ⊆ G.edgeFinset := by
        intro e he
        exact mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
      have hHE : H.edgeFinset = G.edgeFinset \ S := by
        ext e
        simp only [H, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_diff, mem_sdiff, Finset.mem_coe]
      have hScard : #S = w.length := by
        rw [List.toFinset_card_of_nodup hw.edges_nodup, Walk.length_edges]
      have hScard_pos : 0 < #S := by
        rw [hScard]
        exact hw.three_le_length.trans_lt' (by omega)
      have hHcard : #H.edgeFinset < n := by
        rw [hHE, Finset.card_sdiff_of_subset hSsub, hn]
        have : #S ≤ #G.edgeFinset := Finset.card_le_card hSsub
        omega
      have hHdeg : ∀ v, Even (H.degree v) := by
        intro v
        have hsplit : (G.edgeFinset.filter (v ∈ ·)).card =
            (H.edgeFinset.filter (v ∈ ·)).card + (S.filter (v ∈ ·)).card := by
          rw [hHE, ← Finset.card_union_of_disjoint]
          · congr 1
            ext e
            simp only [mem_filter, mem_union, mem_sdiff]
            constructor
            · intro ⟨h1, h2⟩; by_cases hs : e ∈ S <;> tauto
            · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨hs, h2⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨hSsub hs, h2⟩
          · rw [Finset.disjoint_left]
            intro e h1 h2
            simp only [mem_filter, mem_sdiff] at h1 h2
            exact h1.1.2 h2.1
        have hS_even : Even (S.filter (v ∈ ·)).card := by
          have hcnt : (S.filter (v ∈ ·)).card = w.edges.countP (fun e => decide (v ∈ e)) := by
            have hfeq : S.filter (v ∈ ·) = (w.edges.filter (fun e => decide (v ∈ e))).toFinset := by
              ext e; simp [S]
            rw [hfeq, List.toFinset_card_of_nodup (hw.edges_nodup.filter _),
                List.countP_eq_length_filter]
          have hinc : Even (w.edges.countP (fun e => decide (v ∈ e))) := by
            have htot : ∀ {x y : V} (p : G.Walk x y),
                p.edges.countP (fun e => decide (v ∈ e)) + (if y = v then 1 else 0) =
                2 * p.support.tail.count v + (if x = v then 1 else 0) := by
              intro x y p
              induction p with
              | nil => simp
              | @cons x y z hxy rest ih =>
                have hsupp : rest.support = y :: rest.support.tail := by
                  cases rest <;> rfl
                have hcnt_rest : rest.support.count v = (if y = v then 1 else 0) + rest.support.tail.count v := by
                  rw [hsupp, List.count_cons]
                  by_cases hy : y = v
                  · subst hy; simp; omega
                  · have hy' : v ≠ y := Ne.symm hy
                    simp [hy, hy']
                simp only [Walk.edges_cons, Walk.support_cons, List.tail_cons, List.countP_cons,
                  Sym2.mem_iff]
                rw [hcnt_rest]
                have hne : x ≠ y := hxy.ne
                by_cases hxv : x = v <;> by_cases hyv : y = v
                · exfalso; exact hne (hxv.trans hyv.symm)
                · subst hxv
                  have hyv' : x ≠ y := hne
                  simp [hyv, hyv'] at ih ⊢; omega
                · subst hyv
                  have hxv' : y ≠ x := hne.symm
                  simp [hxv, hxv'] at ih ⊢; omega
                · have hxv' : v ≠ x := Ne.symm hxv
                  have hyv' : v ≠ y := Ne.symm hyv
                  simp [hxv, hyv, hxv', hyv'] at ih ⊢; omega
            have := htot w
            exact ⟨w.support.tail.count v, by omega⟩
          rwa [hcnt]
        have hv := hev v
        rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter] at hv ⊢
        rcases hv with ⟨a, ha⟩
        rcases hS_even with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      obtain ⟨D, hDcov, hDlen⟩ := ih #H.edgeFinset hHcard H rfl hHdeg
      let lift : Cycle H → Cycle G := fun d =>
        ⟨d.base, d.walk.mapLe hHle, (Walk.isCycle_mapLe hHle).mpr d.isCycle⟩
      refine ⟨c ::ₘ D.map lift, ?_, ?_⟩
      · intro e he
        by_cases hes : e ∈ S
        · exact ⟨c, Multiset.mem_cons_self _ _, List.mem_toFinset.mp hes⟩
        · have heH : e ∈ H.edgeFinset := by rw [hHE]; exact mem_sdiff.mpr ⟨he, hes⟩
          obtain ⟨d, hd, hed⟩ := hDcov e heH
          refine ⟨lift d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem lift hd), ?_⟩
          show e ∈ (d.walk.mapLe hHle).edges
          rw [Walk.edges_mapLe_eq_edges]; exact hed
      · have hmap : totalLength (D.map lift) = totalLength D := by
          simp only [totalLength, Multiset.map_map]
          congr 1
          apply Multiset.map_congr rfl
          intro d _
          exact Walk.length_mapLe hHle d.walk
        have hcons : totalLength (c ::ₘ D.map lift) = w.length + totalLength D := by
          have h1 : totalLength (c ::ₘ D.map lift) = c.length + totalLength (D.map lift) := by
            simp only [totalLength, Multiset.map_cons, Multiset.sum_cons]
          rw [h1, hmap]
          rfl
        rw [hcons, ← hScard]
        have hsum : #S + #H.edgeFinset = #G.edgeFinset := by
          rw [hHE, Finset.card_sdiff_of_subset hSsub]
          have := Finset.card_le_card hSsub
          omega
        omega

private lemma cover_of_even_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) (hev : ∀ v, Even (S.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C ≤ #S := by
  classical
  obtain ⟨H, hle, hHset⟩ : ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = (S : Set (Sym2 V)) := by
    refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 V)), ?_, ?_⟩
    · intro a b hab
      rw [fromEdgeSet_adj] at hab
      exact mem_edgeFinset.mp (hS hab.1)
    · ext e
      rw [edgeSet_fromEdgeSet]
      constructor
      · intro h; exact h.1
      · intro h
        exact ⟨h, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS h))⟩
  have hHE : H.edgeFinset = S := by
    ext e; rw [mem_edgeFinset, hHset]; simp
  have hdeg : ∀ v, Even (H.degree v) := by
    intro v
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hHE]
    exact hev v
  obtain ⟨C, hC, hlen⟩ := veblen_local _ H rfl hdeg
  let f : Cycle H → Cycle G := fun d =>
    ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨C.map f, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hd, hed⟩ := hC e (mem_edgeFinset.mpr (by rw [hHset]; exact he))
    refine ⟨f d, Multiset.mem_map_of_mem f hd, ?_⟩
    show e ∈ (d.walk.mapLe hle).edges
    rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : totalLength (C.map f) = totalLength C := by
      simp only [totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    rw [hmap]
    calc _ ≤ _ := hlen
      _ = #S := by congr 1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1.H3 := by
  intro V _ _ G _ ⟨S, T, c, hS, hT, hSe, hTe, hcov, hlen⟩
  classical
  set Z := (S \ T) ∪ (T \ S) with hZdef
  have hZ : Z ⊆ G.edgeFinset := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact hS (mem_sdiff.mp h).1
    · exact hT (mem_sdiff.mp h).1
  have hZe : ∀ v, Even (Z.filter (v ∈ ·)).card := by
    intro v
    have h1 : (Z.filter (v ∈ ·)).card + 2 * ((S ∩ T).filter (v ∈ ·)).card =
        (S.filter (v ∈ ·)).card + (T.filter (v ∈ ·)).card := by
      have a1 : (S.filter (v ∈ ·)).card =
          ((S \ T).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a2 : (T.filter (v ∈ ·)).card =
          ((T \ S).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a3 : (Z.filter (v ∈ ·)).card =
          ((S \ T).filter (v ∈ ·)).card + ((T \ S).filter (v ∈ ·)).card := by
        rw [hZdef, filter_union, card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_filter, mem_sdiff] at h1 h2; tauto
      omega
    rcases hSe v with ⟨a, ha⟩
    rcases hTe v with ⟨b, hb⟩
    exact ⟨a + b - ((S ∩ T).filter (v ∈ ·)).card, by omega⟩
  have hcard_sum : #S + #T + #Z = 2 * #(S ∪ T) := by
    have h1 : #Z = #(S \ T) + #(T \ S) := by
      rw [hZdef, card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [mem_sdiff] at h1 h2; tauto
    have h2 : #S = #(S \ T) + #(S ∩ T) := by
      rw [← card_union_of_disjoint]
      · congr 1; ext e; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_sdiff, mem_inter] at h1 h2; tauto
    have h3 : #T = #(T \ S) + #(S ∩ T) := by
      rw [← card_union_of_disjoint]
      · congr 1; ext e; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_sdiff, mem_inter] at h1 h2; tauto
    have h4 : #(S ∪ T) + #(S ∩ T) = #S + #T := card_union_add_card_inter S T
    omega
  -- Pick the two smallest among S, T, Z
  obtain ⟨A, B, hAsub, hBsub, hAe, hBe, hABu, hABlen⟩ :
      ∃ A B : Finset (Sym2 V), A ⊆ G.edgeFinset ∧ B ⊆ G.edgeFinset ∧
        (∀ v, Even (A.filter (v ∈ ·)).card) ∧ (∀ v, Even (B.filter (v ∈ ·)).card) ∧
        A ∪ B = S ∪ T ∧ 3 * (#A + #B) ≤ 4 * #(S ∪ T) := by
    by_cases h1 : #S + #T ≤ #S + #Z ∧ #S + #T ≤ #T + #Z
    · exact ⟨S, T, hS, hT, hSe, hTe, rfl, by omega⟩
    · by_cases h2 : #S + #Z ≤ #T + #Z
      · refine ⟨S, Z, hS, hZ, hSe, hZe, ?_, by omega⟩
        ext e; simp only [hZdef, mem_union, mem_sdiff]; tauto
      · refine ⟨T, Z, hT, hZ, hTe, hZe, ?_, by omega⟩
        ext e; simp only [hZdef, mem_union, mem_sdiff]; tauto
  obtain ⟨CA, hCAcov, hCAlen⟩ := cover_of_even_subset G A hAsub hAe
  obtain ⟨CB, hCBcov, hCBlen⟩ := cover_of_even_subset G B hBsub hBe
  refine ⟨c ::ₘ (CA + CB), ?_, ?_⟩
  · intro e he
    by_cases hst : e ∈ S ∪ T
    · rw [← hABu, mem_union] at hst
      rcases hst with ha | hb
      · obtain ⟨d, hd, hed⟩ := hCAcov e ha
        exact ⟨d, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hd)), hed⟩
      · obtain ⟨d, hd, hed⟩ := hCBcov e hb
        exact ⟨d, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hd)), hed⟩
    · exact ⟨c, Multiset.mem_cons_self _ _, hcov e he hst⟩
  · have hlen_cons : totalLength (c ::ₘ (CA + CB)) = c.length + totalLength CA + totalLength CB := by
      simp only [totalLength, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add]
      omega
    have hsplit : #(G.edgeFinset \ (S ∪ T)) + #(S ∪ T) = #G.edgeFinset := by
      have hsub : S ∪ T ⊆ G.edgeFinset := union_subset hS hT
      rw [Finset.card_sdiff_of_subset hsub]
      have := Finset.card_le_card hsub
      omega
    have hnat : 5 * totalLength (c ::ₘ (CA + CB)) ≤ 7 * #G.edgeFinset := by
      rw [hlen_cons]
      omega
    have hq : (5 : ℚ) * (totalLength (c ::ₘ (CA + CB)) : ℚ) ≤ 7 * (G.edgeFinset.card : ℚ) := by
      exact_mod_cast hnat
    linarith
