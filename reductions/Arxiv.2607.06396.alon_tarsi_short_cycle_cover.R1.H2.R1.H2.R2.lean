import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2

/-- Edge-disjoint subgraphs contribute separate edge budgets. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G A B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj],
    Disjoint A B → A ⊔ B = G →
    ∀ (CA : Multiset (Cycle A)) (CB : Multiset (Cycle B)),
    IsCycleCover A CA → 5 * totalLength CA ≤ 7 * A.edgeFinset.card →
    IsCycleCover B CB → 5 * totalLength CB ≤ 7 * B.edgeFinset.card →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

/-- An even subgraph can overlap the first subgraph when its length fits the remaining budget. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G A B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj],
    A ⊔ B = G → (∀ v, Even (B.degree v)) →
    5 * B.edgeFinset.card + 7 * A.edgeFinset.card ≤ 7 * G.edgeFinset.card →
    ∀ (CA : Multiset (Cycle A)), IsCycleCover A CA → 5 * totalLength CA ≤ 7 * A.edgeFinset.card →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

/-- A balanced table of parity-preserving edge classes gives the bound by averaging.
The ten Petersen covers provide one choice of table. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Fin 10 → Fin 4 → Finset (Fin 15)) (φ : Sym2 V → Fin 15),
    (∀ j x, ∃ i, x ∈ T j i) →
    (∀ x, ∑ j, (univ.filter (fun i => x ∈ T j i)).card = 14) →
    (∀ j i v, Even ((G.edgeFinset.filter (fun e => φ e ∈ T j i)).filter (v ∈ ·)).card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

/-- The remaining bridgeless graphs have no admissible split, even subgraph, or balanced table. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∃ v, Odd (G.degree v)) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ A B : SimpleGraph V,
      A ≠ ⊥ ∧ B ≠ ⊥ ∧ A.IsBridgeless ∧ B.IsBridgeless ∧ Disjoint A B ∧ A ⊔ B = G) →
    (¬ ∃ (A B : SimpleGraph V) (dA : DecidableRel A.Adj) (dB : DecidableRel B.Adj),
      letI := dA
      letI := dB
      A < G ∧ A ≠ ⊥ ∧ A.IsBridgeless ∧ A ⊔ B = G ∧ (∀ v, Even (B.degree v)) ∧
        5 * B.edgeFinset.card + 7 * A.edgeFinset.card ≤ 7 * G.edgeFinset.card) →
    (¬ ∃ (T : Fin 10 → Fin 4 → Finset (Fin 15)) (φ : Sym2 V → Fin 15),
      (∀ j x, ∃ i, x ∈ T j i) ∧
      (∀ x, ∑ j, (univ.filter (fun i => x ∈ T j i)).card = 14) ∧
      (∀ j i v, Even ((G.edgeFinset.filter (fun e => φ e ∈ T j i)).filter (v ∈ ·)).card)) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

theorem edgeFinset_of_sup {V : Type} [Fintype V] [DecidableEq V]
    {G A B : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj]
    (h : A ⊔ B = G) : G.edgeFinset = A.edgeFinset ∪ B.edgeFinset := by
  ext e
  simp only [mem_union, mem_edgeFinset, ← h, edgeSet_sup, Set.mem_union]

theorem sup_card {V : Type} [Fintype V] [DecidableEq V]
    {G A B : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj]
    (h : A ⊔ B = G) (hd : Disjoint A B) :
    G.edgeFinset.card = A.edgeFinset.card + B.edgeFinset.card := by
  rw [edgeFinset_of_sup h, card_union_of_disjoint (disjoint_edgeFinset.mpr hd)]


private theorem lift_cover {V : Type} [Fintype V] [DecidableEq V] {A G : SimpleGraph V}
    [DecidableRel A.Adj] (h : A ≤ G) {CA : Multiset (Cycle A)} (hCA : IsCycleCover A CA) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ A.edgeFinset, ∃ c ∈ C, e ∈ c.edges) ∧
      totalLength C = totalLength CA := by
  let lift (c : Cycle A) : Cycle G :=
    ⟨c.base, c.walk.mapLe h, (Walk.isCycle_mapLe h).mpr c.isCycle⟩
  refine ⟨CA.map lift, ?_, ?_⟩
  · intro e he
    obtain ⟨c, hc, hce⟩ := hCA e he
    refine ⟨lift c, Multiset.mem_map_of_mem lift hc, ?_⟩
    show e ∈ (c.walk.mapLe h).edges
    rwa [Walk.edges_mapLe_eq_edges]
  · simp only [totalLength, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    exact Walk.length_mapLe h c.walk

theorem join_covers {V : Type} [Fintype V] [DecidableEq V]
    {G A B : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel A.Adj] [DecidableRel B.Adj]
    (hG : A ⊔ B = G) {CA : Multiset (Cycle A)} {CB : Multiset (Cycle B)}
    (hCA : IsCycleCover A CA) (hCB : IsCycleCover B CB) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ totalLength C = totalLength CA + totalLength CB := by
  have ha : A ≤ G := hG ▸ le_sup_left
  have hb : B ≤ G := hG ▸ le_sup_right
  obtain ⟨DA, hDA, hLA⟩ := lift_cover ha hCA
  obtain ⟨DB, hDB, hLB⟩ := lift_cover hb hCB
  refine ⟨DA + DB, ?_, by rw [totalLength_add, hLA, hLB]⟩
  intro e he
  rw [edgeFinset_of_sup hG] at he
  rcases mem_union.mp he with he | he
  · obtain ⟨c, hc, hce⟩ := hDA e he
    exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
  · obtain ⟨c, hc, hce⟩ := hDB e he
    exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.H2 := by
  intro glue patch average core V _ _ G _ hbr _ _ _
  classical
  let short (F : SimpleGraph V) [DecidableRel F.Adj] :=
    ∃ C : Multiset (Cycle F), IsCycleCover F C ∧ 5 * totalLength C ≤ 7 * F.edgeFinset.card
  have cover (n : ℕ) (F : SimpleGraph V) [DecidableRel F.Adj]
      (hn : F.edgeFinset.card = n) (hb : F.IsBridgeless) : short F := by
    induction n using Nat.strong_induction_on generalizing F with
    | h n ih =>
      by_cases heven : ∀ v, Even (F.degree v)
      · obtain ⟨C, hC, hl⟩ :=
          OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.veblen n F hn heven
        exact ⟨C, hC, by omega⟩
      have hodd : ∃ v, Odd (F.degree v) := by
        simpa only [not_forall, Nat.not_even_iff_odd] using heven
      by_cases hflow : ∃ S T : Finset (Sym2 V),
          S ⊆ F.edgeFinset ∧ T ⊆ F.edgeFinset ∧ S ∪ T = F.edgeFinset ∧
          (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)
      · obtain ⟨S, T, hS, hT, hU, hs, ht⟩ := hflow
        obtain ⟨C, hC, hl⟩ :=
          OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.cover_of_two_even
            F S T hS hT hU hs ht
        exact ⟨C, hC, by omega⟩
      by_cases hs : ∃ A B : SimpleGraph V,
          A ≠ ⊥ ∧ B ≠ ⊥ ∧ A.IsBridgeless ∧ B.IsBridgeless ∧ Disjoint A B ∧ A ⊔ B = F
      · obtain ⟨A, B, hA, hB, hAb, hBb, hd, hsup⟩ := hs
        have hApos : 0 < A.edgeFinset.card := card_pos.mpr (edgeFinset_nonempty.mpr hA)
        have hBpos : 0 < B.edgeFinset.card := card_pos.mpr (edgeFinset_nonempty.mpr hB)
        have hsum := sup_card hsup hd
        obtain ⟨CA, hCA, hLA⟩ := ih _ (by omega) A rfl hAb
        obtain ⟨CB, hCB, hLB⟩ := ih _ (by omega) B rfl hBb
        exact glue V F A B hd hsup CA CB hCA hLA hCB hLB
      by_cases hp : ∃ (A B : SimpleGraph V) (dA : DecidableRel A.Adj) (dB : DecidableRel B.Adj),
          letI := dA
          letI := dB
          A < F ∧ A ≠ ⊥ ∧ A.IsBridgeless ∧ A ⊔ B = F ∧ (∀ v, Even (B.degree v)) ∧
            5 * B.edgeFinset.card + 7 * A.edgeFinset.card ≤ 7 * F.edgeFinset.card
      · obtain ⟨A, B, dA, dB, hAF, _, hAb, hsup, hBe, hcost⟩ := hp
        letI := dA
        letI := dB
        have hlt := card_lt_card (edgeFinset_strict_mono hAF)
        obtain ⟨CA, hCA, hLA⟩ := ih _ (hn ▸ hlt) A rfl hAb
        exact patch V F A B hsup hBe hcost CA hCA hLA
      by_cases ht : ∃ (T : Fin 10 → Fin 4 → Finset (Fin 15)) (φ : Sym2 V → Fin 15),
          (∀ j x, ∃ i, x ∈ T j i) ∧
          (∀ x, ∑ j, (univ.filter (fun i => x ∈ T j i)).card = 14) ∧
          (∀ j i v, Even ((F.edgeFinset.filter (fun e => φ e ∈ T j i)).filter (v ∈ ·)).card)
      · obtain ⟨T, φ, hcover, hbalance, hparity⟩ := ht
        exact average V F T φ hcover hbalance hparity
      · exact core V F hb hodd hflow hs hp ht
  obtain ⟨C, hC, hl⟩ := cover G.edgeFinset.card G rfl hbr
  exact ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr hl⟩

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2
