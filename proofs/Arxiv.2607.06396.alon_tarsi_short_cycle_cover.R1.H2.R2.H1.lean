import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2

/-!
# Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R2.H1

Supereulerian graphs admit a cycle cover of total length at most `4/3 |E| ≤ 7/5 |E|`
via Jaeger-Catlin Z/2 edge-set symmetric differences and Veblen's theorem.
-/

-- Credit: @ordinarybob

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H1

open Finset SimpleGraph
open scoped Classical

private lemma card_symmDiff_add_two_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    #(symmDiff A B) + 2 * #(A ∩ B) = #A + #B := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := by
    ext x; simp [symmDiff]
  have hd : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hsd, Finset.card_union_of_disjoint hd]
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private lemma card_symmDiff_add_union {α : Type*} [DecidableEq α] (A B : Finset α) :
    #A + #B + #(symmDiff A B) = 2 * #(A ∪ B) := by
  have h1 := card_symmDiff_add_two_inter A B
  have h2 := Finset.card_union_add_card_inter A B
  omega

private lemma even_card_symmDiff {α : Type*} [DecidableEq α] {A B : Finset α}
    (hA : Even #A) (hB : Even #B) : Even #(symmDiff A B) := by
  have h := card_symmDiff_add_two_inter A B
  obtain ⟨k, hk⟩ := hA
  obtain ⟨l, hl⟩ := hB
  refine ⟨k + l - #(A ∩ B), ?_⟩
  omega

private lemma filter_symmDiff {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (A B : Finset α) :
    (symmDiff A B).filter p = symmDiff (A.filter p) (B.filter p) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_symmDiff]
  tauto

private lemma even_countP_edges_walk {V : Type} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (x : V),
      Even (p.edges.countP fun e => decide (x ∈ e)) ↔ (x = a ↔ x = b)
  | a, _, .nil, x => by simp
  | a, c, .cons (v := b) hab p', x => by
    have ih := even_countP_edges_walk p' x
    simp only [Walk.edges_cons, List.countP_cons, Sym2.mem_iff]
    by_cases hxa : x = a
    · subst hxa
      have hne : x ≠ b := hab.ne
      simp only [true_or, decide_true, ite_true, true_iff] at ih ⊢
      rw [Nat.even_add_one]
      have hxb : ¬ (x = b) := hne
      simp only [hxb, false_iff] at ih
      tauto
    · by_cases hxb : x = b
      · subst hxb
        simp only [or_true, decide_true, ite_true, hxa, false_iff] at ih ⊢
        rw [Nat.even_add_one]
        simp only [true_iff] at ih
        tauto
      · simp only [hxa, hxb, or_self, decide_false, Bool.false_eq_true, ite_false,
          add_zero, false_iff] at ih ⊢
        exact ih

private lemma even_edge_cycle_of_path {V : Type} [Fintype V] [DecidableEq V]
    {G S : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel S.Adj]
    (hSG : S ≤ G) (hSconn : S.Connected) {a b : V}
    (habG : G.Adj a b) (habNS : ¬ S.Adj a b) :
    ∃ B : Finset (Sym2 V),
      B ⊆ G.edgeFinset ∧
      (∀ e, e ∉ S.edgeFinset → (e ∈ B ↔ e = s(a, b))) ∧
      (∀ x : V, Even (B.filter (x ∈ ·)).card) := by
  let p := (hSconn a b).some.toPath
  let P : Finset (Sym2 V) := p.1.edges.toFinset
  let B : Finset (Sym2 V) := insert s(a, b) P
  have hPS : P ⊆ S.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (p.1.edges_subset_edgeSet he)
  have hab_not_P : s(a, b) ∉ P := fun hmem => habNS (mem_edgeFinset.mp (hPS hmem))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heP
    · exact mem_edgeFinset.mpr habG
    · exact mem_edgeFinset.mpr (edgeSet_mono hSG (mem_edgeFinset.mp (hPS heP)))
  · intro e heNS
    simp only [B, Finset.mem_insert]
    constructor
    · rintro (rfl | heP)
      · rfl
      · exact absurd (hPS heP) heNS
    · intro h; exact Or.inl h
  · intro x
    have hPcnt : (P.filter (x ∈ ·)).card = p.1.edges.countP (fun e => decide (x ∈ e)) := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (p.2.isTrail.edges_nodup.filter _)]
      congr 1
      ext e
      simp [P]
    have hPev : Even (P.filter (x ∈ ·)).card ↔ (x = a ↔ x = b) := by
      rw [hPcnt]
      exact even_countP_edges_walk p.1 x
    have hBf : B.filter (x ∈ ·) =
        if x ∈ s(a, b) then insert s(a, b) (P.filter (x ∈ ·)) else P.filter (x ∈ ·) := by
      ext e
      by_cases hx : x ∈ s(a, b)
      · simp only [if_pos hx, Finset.mem_filter, Finset.mem_insert, B]
        constructor
        · rintro ⟨rfl | h, hxe⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h, hxe⟩
        · rintro (rfl | ⟨h, hxe⟩)
          · exact ⟨Or.inl rfl, hx⟩
          · exact ⟨Or.inr h, hxe⟩
      · simp only [if_neg hx, Finset.mem_filter, Finset.mem_insert, B]
        constructor
        · rintro ⟨rfl | h, hxe⟩
          · exact absurd hxe hx
          · exact ⟨h, hxe⟩
        · rintro ⟨h, hxe⟩
          exact ⟨Or.inr h, hxe⟩
    rw [hBf]
    split_ifs with hx
    · rw [Finset.card_insert_of_notMem (by simp [hab_not_P]), Nat.even_add_one]
      have hne : a ≠ b := habG.ne
      rw [Sym2.mem_iff] at hx
      rw [hPev]
      rcases hx with rfl | rfl
      · simp [hne]
      · simp [hne.symm]
    · rw [Sym2.mem_iff, not_or] at hx
      rw [hPev]
      simp [hx.1, hx.2]

private lemma exists_even_extending_outside {V : Type} [Fintype V] [DecidableEq V]
    {G S : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel S.Adj]
    (hSG : S ≤ G) (hSconn : S.Connected) :
    ∀ F : Finset (Sym2 V), F ⊆ G.edgeFinset \ S.edgeFinset →
      ∃ A : Finset (Sym2 V),
        A ⊆ G.edgeFinset ∧
        (∀ e, e ∉ S.edgeFinset → (e ∈ A ↔ e ∈ F)) ∧
        (∀ x : V, Even (A.filter (x ∈ ·)).card) := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨∅, Finset.empty_subset _, fun _ _ => by simp, fun _ => by simp⟩
  | @insert e F heF ih =>
    intro hsub
    have hsubF : F ⊆ G.edgeFinset \ S.edgeFinset :=
      Finset.Subset.trans (Finset.subset_insert e F) hsub
    obtain ⟨A, hAG, hAout, hAev⟩ := ih hsubF
    have heGS : e ∈ G.edgeFinset \ S.edgeFinset := hsub (Finset.mem_insert_self e F)
    have heG : e ∈ G.edgeFinset := (Finset.mem_sdiff.mp heGS).1
    have heNS : e ∉ S.edgeFinset := (Finset.mem_sdiff.mp heGS).2
    induction e using Sym2.ind with
    | _ a b =>
    have habG : G.Adj a b := mem_edgeFinset.mp heG
    have habNS : ¬ S.Adj a b := fun h => heNS (mem_edgeFinset.mpr h)
    obtain ⟨B, hBG, hBout, hBev⟩ := even_edge_cycle_of_path hSG hSconn habG habNS
    refine ⟨symmDiff A B, ?_, ?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_symmDiff.mp he' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hAG h1
      · exact hBG h1
    · intro e' he'NS
      rw [Finset.mem_symmDiff, hAout e' he'NS, hBout e' he'NS, Finset.mem_insert]
      constructor
      · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr h1
        · exact Or.inl rfl
      · rintro (rfl | h1)
        · exact Or.inr ⟨rfl, heF⟩
        · exact Or.inl ⟨h1, fun heq => heF (heq ▸ h1)⟩
    · intro x
      rw [filter_symmDiff]
      exact even_card_symmDiff (hAev x) (hBev x)

private def graphOfEdges {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) : SimpleGraph V where
  Adj u v := s(u, v) ∈ E
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h => by
    have hadj : G.Adj u u := mem_edgeFinset.mp (hE h)
    exact hadj.ne rfl⟩

private lemma graphOfEdges_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) :
    graphOfEdges E hE ≤ G := fun _ _ h => mem_edgeFinset.mp (hE h)

private lemma graphOfEdges_edgeFinset {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) :
    (graphOfEdges E hE).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
  rw [mem_edgeFinset]
  rfl

private lemma graphOfEdges_degree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) (x : V) :
    (graphOfEdges E hE).degree x = (E.filter (x ∈ ·)).card := by
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, graphOfEdges_edgeFinset]

private lemma cover_of_even_edges {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset)
    (hEv : ∀ x : V, Even (E.filter (x ∈ ·)).card) :
    ∃ D : Multiset (Cycle G),
      (∀ e ∈ E, ∃ c ∈ D, e ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength D ≤ #E := by
  let H := graphOfEdges E hE
  have hHle : H ≤ G := graphOfEdges_le E hE
  have hHE : H.edgeFinset = E := graphOfEdges_edgeFinset E hE
  have hHev : ∀ x : V, Even (H.degree x) := fun x => by
    rw [graphOfEdges_degree]; exact hEv x
  obtain ⟨C, hCcov, hClen⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.veblen #H.edgeFinset H rfl hHev
  let lift : Cycle H → Cycle G := fun c =>
    ⟨c.base, c.walk.mapLe hHle, (Walk.isCycle_mapLe hHle).mpr c.isCycle⟩
  refine ⟨C.map lift, ?_, ?_⟩
  · intro e he
    have heH : e ∈ H.edgeFinset := by rwa [hHE]
    obtain ⟨c, hcC, hec⟩ := hCcov e heH
    refine ⟨lift c, Multiset.mem_map_of_mem lift hcC, ?_⟩
    show e ∈ (c.walk.mapLe hHle).edges
    rw [Walk.edges_mapLe_eq_edges]
    exact hec
  · have hlen : Arxiv.«2607.06396».totalLength (C.map lift) =
        Arxiv.«2607.06396».totalLength C := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro c _
      exact Walk.length_mapLe hHle c.walk
    rw [hlen, ← hHE]
    exact hClen

private lemma h1_main :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.H1 := by
  intro V _ _ G _ ⟨S, hSG, hSconn, hSev⟩
  obtain ⟨E₁, hE1sub, hE1out, hE1ev⟩ :=
    exists_even_extending_outside hSG hSconn (G.edgeFinset \ S.edgeFinset) (Finset.Subset.refl _)
  let E₂ : Finset (Sym2 V) := S.edgeFinset
  have hE2sub : E₂ ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (edgeSet_mono hSG (mem_edgeFinset.mp he))
  have hE2ev : ∀ x : V, Even (E₂.filter (x ∈ ·)).card := by
    intro x
    have hdeg : (E₂.filter (x ∈ ·)).card = S.degree x := by
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
    rw [hdeg]
    exact hSev x
  let E₃ : Finset (Sym2 V) := symmDiff E₁ E₂
  have hE3sub : E₃ ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hE1sub h1
    · exact hE2sub h1
  have hE3ev : ∀ x : V, Even (E₃.filter (x ∈ ·)).card := by
    intro x
    rw [filter_symmDiff]
    exact even_card_symmDiff (hE1ev x) (hE2ev x)
  have hU12 : E₁ ∪ E₂ = G.edgeFinset := by
    ext e
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact hE1sub h
      · exact hE2sub h
    · intro heG
      by_cases heS : e ∈ E₂
      · exact Or.inr heS
      · exact Or.inl ((hE1out e heS).mpr (Finset.mem_sdiff.mpr ⟨heG, heS⟩))
  have hU13 : E₁ ∪ E₃ = G.edgeFinset := by
    ext e
    simp only [Finset.mem_union, E₃, Finset.mem_symmDiff]
    have h := Finset.ext_iff.mp hU12 e
    simp only [Finset.mem_union] at h
    tauto
  have hU23 : E₂ ∪ E₃ = G.edgeFinset := by
    ext e
    simp only [Finset.mem_union, E₃, Finset.mem_symmDiff]
    have h := Finset.ext_iff.mp hU12 e
    simp only [Finset.mem_union] at h
    tauto
  have hsum : #E₁ + #E₂ + #E₃ = 2 * #G.edgeFinset := by
    have h := card_symmDiff_add_union E₁ E₂
    rw [hU12] at h
    exact h
  obtain ⟨D₁, hD1cov, hD1len⟩ := cover_of_even_edges E₁ hE1sub hE1ev
  obtain ⟨D₂, hD2cov, hD2len⟩ := cover_of_even_edges E₂ hE2sub hE2ev
  obtain ⟨D₃, hD3cov, hD3len⟩ := cover_of_even_edges E₃ hE3sub hE3ev
  have hcomb : ∀ (A B : Finset (Sym2 V)) (DA DB : Multiset (Cycle G)),
      A ∪ B = G.edgeFinset →
      (∀ e ∈ A, ∃ c ∈ DA, e ∈ c.edges) →
      (∀ e ∈ B, ∃ c ∈ DB, e ∈ c.edges) →
      Arxiv.«2607.06396».totalLength DA ≤ #A →
      Arxiv.«2607.06396».totalLength DB ≤ #B →
      3 * (#A + #B) ≤ 4 * #G.edgeFinset →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
    intro A B DA DB hU hAc hBc hAl hBl h34
    refine ⟨DA + DB, ?_, ?_⟩
    · intro e he
      rw [← hU, Finset.mem_union] at he
      rcases he with heA | heB
      · obtain ⟨c, hc, hec⟩ := hAc e heA
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hec⟩
      · obtain ⟨c, hc, hec⟩ := hBc e heB
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hec⟩
    · rw [Arxiv.«2607.06396».totalLength_le_seven_fifths_iff,
        Arxiv.«2607.06396».totalLength_add]
      omega
  by_cases h12 : 3 * (#E₁ + #E₂) ≤ 4 * #G.edgeFinset
  · exact hcomb E₁ E₂ D₁ D₂ hU12 hD1cov hD2cov hD1len hD2len h12
  by_cases h13 : 3 * (#E₁ + #E₃) ≤ 4 * #G.edgeFinset
  · exact hcomb E₁ E₃ D₁ D₃ hU13 hD1cov hD3cov hD1len hD3len h13
  · exact hcomb E₂ E₃ D₂ D₃ hU23 hD2cov hD3cov hD2len hD3len (by omega)

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.H1 :=
  OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H1.h1_main
