import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2
import Mathlib

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R2.H3.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R2.H3
-- Credit: @bigdegenenergy

/-!
# Alon-Tarsi 2-connected edge-indecomposable non-supereulerian core: reduction to subcubic non-4-flow cores

Starting from `R1.H2.R2.H3` (connected, 2-vertex-connected, edge-indecomposable, non-supereulerian
bridgeless graphs with minimum degree at least 2 and at least 4 odd-degree vertices), we prove
directly:

* Bermond-Jackson-Jaeger (1983) 4-flow bound (`cover_of_two_even`): if `E(G)` is covered by two
  even edge sets `S` and `T`, then `G` has a cycle cover of total length at most `4/3 |E| <= 7/5 |E|`.
* Hagglund-Markstrom (2013) near-4-flow bound (`cover_of_near_two_even`): if `S`, `T` are even edge
  sets and a cycle multiset `D` covers `E(G) \ (S ∪ T)` with `15 * totalLength D <= |E(G)|`, then
  `G` has a cycle cover of total length at most `7/5 |E(G)|`.
* Steffen (2015) 4-perfect-matching bound (`four_matchings`): a 3-regular graph whose edges are
  covered by four perfect matchings has a cycle cover of total length at most `4/3 |E| <= 7/5 |E|`.
* Full invariance of all `R1.H2.R2.H3` hypotheses under vertex splitting (`pushSplit`): moving two
  edges `vu`, `vw` at a vertex `v` of degree at least 4 to a new vertex `none` preserves
  minimum degree at least 2, edge-indecomposability, connectedness, 2-vertex-connectedness,
  non-supereulerianity, and the number of odd-degree vertices, while cycle covers pull back at no
  cost via Veblen's theorem (`cover_transfer`).

By strong induction on `∑ x, (G.degree x - 3)`, we reduce `R1.H2.R2.H3` to three hypotheses:

* `H1`: Fleischner's splitting lemma (1990), classical and directly provable.
* `H2`: the remaining subcubic non-4-flow core with a vertex of degree 2.
* `H3`: the remaining 3-regular (cubic) snark core with no 4-flow, no near-4-flow, and no cover by
  four perfect matchings.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1

noncomputable section

/-- Fleischner's splitting lemma: at a vertex `v` of degree at least four in a bridgeless graph,
some two edges `vu`, `vw` can be moved to a new vertex (`none`) without creating a bridge. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → ∀ v : V, 4 ≤ G.degree v →
      ∃ u w : V, u ≠ w ∧ G.Adj v u ∧ G.Adj v w ∧
        (SimpleGraph.fromRel (fun x y : Option V => match x, y with
          | some a, some b => G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w)
          | none, some b => b = u ∨ b = w
          | _, _ => False)).IsBridgeless

/-- Subcubic core with a vertex of degree two: connected, 2-vertex-connected, edge-indecomposable,
non-supereulerian bridgeless graphs with degrees in `{2, 3}`, at least one degree-2 vertex, at
least 4 odd-degree vertices, no 4-flow, and no near-4-flow. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ 3) →
    (∃ v, G.degree v = 2) →
    (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
    4 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- 3-regular (cubic) snark core: connected, 2-vertex-connected, edge-indecomposable,
non-supereulerian bridgeless 3-regular graphs with at least 4 vertices, no 4-flow, no near-4-flow,
and no cover by four perfect matchings. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, G.degree v = 3) →
    (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
    4 ≤ Fintype.card V →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset) →
    (¬ ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i)) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

lemma even_set_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (hev : ∀ v, Even (S.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ #S := by
  let H : SimpleGraph V :=
    { Adj := fun a b => s(a, b) ∈ S
      symm := ⟨fun _ _ h => by rw [Sym2.eq_swap]; exact h⟩
      loopless := ⟨fun a h =>
        G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS h)) (Sym2.mk_isDiag_iff.mpr rfl)⟩ }
  have hle : H ≤ G := fun _ _ hab => mem_edgeFinset.mp (hS hab)
  have hHE : H.edgeFinset = S := by
    ext e
    induction e using Sym2.ind with
    | _ a b => rw [mem_edgeFinset]; rfl
  have hdeg : ∀ v, Even (H.degree v) := by
    intro v
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hHE]
    exact hev v
  obtain ⟨C, hC, hlen⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.veblen _ H rfl hdeg
  let f : Cycle H → Cycle G := fun d =>
    ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨C.map f, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hd, hed⟩ := hC e (by rw [hHE]; exact he)
    refine ⟨f d, Multiset.mem_map_of_mem f hd, ?_⟩
    show e ∈ (d.walk.mapLe hle).edges
    rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C.map f) = Arxiv.«2607.06396».totalLength C := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    rw [hmap, ← hHE]
    exact hlen

lemma cover_union_two_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hSe : ∀ v, Even (S.filter (v ∈ ·)).card) (hTe : ∀ v, Even (T.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ S ∪ T, ∃ c ∈ C, e ∈ c.edges) ∧
      3 * Arxiv.«2607.06396».totalLength C ≤ 4 * #(S ∪ T) := by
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
  have hsum : #S + #T + #Z = 2 * #(S ∪ T) := by
    have b1 := Finset.card_sdiff_add_card_inter S T
    have b2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at b2
    have b3 : #Z = #(S \ T) + #(T \ S) := by
      rw [hZdef, card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro e h1 h2; simp only [mem_sdiff] at h1 h2; tauto
    have b4 := Finset.card_union_add_card_inter S T
    omega
  have pair (X Y : Finset (Sym2 V)) (hX : X ⊆ G.edgeFinset) (hY : Y ⊆ G.edgeFinset)
      (hXe : ∀ v, Even (X.filter (v ∈ ·)).card) (hYe : ∀ v, Even (Y.filter (v ∈ ·)).card)
      (hXY : ∀ e ∈ S ∪ T, e ∈ X ∨ e ∈ Y) (hsz : 3 * (#X + #Y) ≤ 4 * #(S ∪ T)) :
      ∃ C : Multiset (Cycle G), (∀ e ∈ S ∪ T, ∃ c ∈ C, e ∈ c.edges) ∧
        3 * Arxiv.«2607.06396».totalLength C ≤ 4 * #(S ∪ T) := by
    obtain ⟨C1, h1, l1⟩ := even_set_cover G X hX hXe
    obtain ⟨C2, h2, l2⟩ := even_set_cover G Y hY hYe
    refine ⟨C1 + C2, ?_, ?_⟩
    · intro e he
      rcases hXY e he with h | h
      · obtain ⟨c, hc, hce⟩ := h1 e h
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
      · obtain ⟨c, hc, hce⟩ := h2 e h
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
    · rw [Arxiv.«2607.06396».totalLength_add]
      omega
  have memZ : ∀ e, e ∈ Z ↔ (e ∈ S ∧ e ∉ T) ∨ (e ∈ T ∧ e ∉ S) := by
    intro e; simp [hZdef, mem_union, mem_sdiff]
  have inU : ∀ e ∈ S ∪ T, e ∈ S ∨ e ∈ T := fun e he => mem_union.mp he
  by_cases c1 : 3 * (#S + #T) ≤ 4 * #(S ∪ T)
  · exact pair S T hS hT hSe hTe inU c1
  by_cases c2 : 3 * (#S + #Z) ≤ 4 * #(S ∪ T)
  · refine pair S Z hS hZ hSe hZe ?_ c2
    intro e he
    rcases inU e he with h | h
    · exact Or.inl h
    · by_cases hs : e ∈ S
      · exact Or.inl hs
      · exact Or.inr ((memZ e).mpr (Or.inr ⟨h, hs⟩))
  · refine pair T Z hT hZ hTe hZe ?_ (by omega)
    intro e he
    rcases inU e he with h | h
    · by_cases ht : e ∈ T
      · exact Or.inl ht
      · exact Or.inr ((memZ e).mpr (Or.inl ⟨h, ht⟩))
    · exact Or.inl h

lemma cover_of_two_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hU : S ∪ T = G.edgeFinset)
    (hSe : ∀ v, Even (S.filter (v ∈ ·)).card) (hTe : ∀ v, Even (T.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      3 * Arxiv.«2607.06396».totalLength C ≤ 4 * #G.edgeFinset := by
  obtain ⟨C, hC, hl⟩ := cover_union_two_even G S T hS hT hSe hTe
  rw [hU] at hC hl
  exact ⟨C, hC, hl⟩

lemma cover_of_near_two_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hSe : ∀ v, Even (S.filter (v ∈ ·)).card) (hTe : ∀ v, Even (T.filter (v ∈ ·)).card)
    (D : Multiset (Cycle G)) (hD : ∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      3 * Arxiv.«2607.06396».totalLength C ≤
        4 * #(S ∪ T) + 3 * Arxiv.«2607.06396».totalLength D := by
  obtain ⟨C, hC, hl⟩ := cover_union_two_even G S T hS hT hSe hTe
  refine ⟨C + D, ?_, ?_⟩
  · intro e he
    by_cases h : e ∈ S ∪ T
    · obtain ⟨c, hc, hce⟩ := hC e h
      exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
    · obtain ⟨c, hc, hce⟩ := hD e he h
      exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
  · rw [Arxiv.«2607.06396».totalLength_add]
    omega

lemma sum_filter_mem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset (Sym2 V)) (hX : X ⊆ G.edgeFinset) :
    ∑ v, (X.filter (v ∈ ·)).card = 2 * #X := by
  simp only [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro e he
  have hne := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hX he))
  induction e using Sym2.ind with
  | _ a b =>
  have hab : a ≠ b := fun h => hne (Sym2.mk_isDiag_iff.mpr h)
  rw [← card_filter]
  have : univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by ext v; simp
  rw [this, card_pair hab]

lemma four_matchings {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3) (M : Fin 4 → Finset (Sym2 V))
    (hM : ∀ i, M i ⊆ G.edgeFinset) (hpm : ∀ i v, ((M i).filter (v ∈ ·)).card = 1)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      3 * Arxiv.«2607.06396».totalLength C ≤ 4 * #G.edgeFinset := by
  set cnt : Sym2 V → ℕ := fun e => (univ.filter (fun i : Fin 4 => e ∈ M i)).card with hcnt
  set E2 := G.edgeFinset.filter (fun e => 2 ≤ cnt e) with hE2
  have hstar : ∀ v, (G.edgeFinset.filter (v ∈ ·)).card = 3 := by
    intro v; rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree, hcub]
  have hsum : ∀ v, ∑ e ∈ G.edgeFinset.filter (v ∈ ·), cnt e = 4 := by
    intro v
    simp only [hcnt, card_filter]
    rw [sum_comm]
    have : ∀ i : Fin 4, (∑ e ∈ G.edgeFinset.filter (v ∈ ·), if e ∈ M i then 1 else 0) = 1 := by
      intro i
      rw [← card_filter, ← hpm i v]
      congr 1; ext e
      simp only [mem_filter, mem_edgeFinset]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨mem_edgeFinset.mp (hM i h1), h2⟩, h1⟩
    simp [this]
  have hpos : ∀ e ∈ G.edgeFinset, 1 ≤ cnt e := by
    intro e he
    obtain ⟨i, hi⟩ := hcov e he
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hv2 : ∀ v, ((G.edgeFinset.filter (v ∈ ·)).filter (fun e => 2 ≤ cnt e)).card = 1 ∧
      ∀ e ∈ G.edgeFinset.filter (v ∈ ·), cnt e ≤ 2 := by
    intro v
    set st := G.edgeFinset.filter (v ∈ ·)
    have h3 : st.card = 3 := hstar v
    have hlow : ∑ e ∈ st, (1 + (if 2 ≤ cnt e then 1 else 0) + (if 3 ≤ cnt e then 1 else 0)) ≤
        ∑ e ∈ st, cnt e := by
      apply sum_le_sum; intro e he
      have := hpos e (mem_filter.mp he).1
      split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, hsum v] at hlow
    simp only [sum_const, smul_eq_mul, mul_one] at hlow
    have hne : (st.filter (fun e => 2 ≤ cnt e)).card ≠ 0 := by
      intro h0
      have hup : ∑ e ∈ st, cnt e ≤ ∑ e ∈ st, 1 := by
        apply sum_le_sum; intro e he
        by_contra hc
        have : e ∈ st.filter (fun e => 2 ≤ cnt e) := mem_filter.mpr ⟨he, by omega⟩
        rw [card_eq_zero.mp h0] at this; simp at this
      rw [hsum v] at hup; simp at hup; omega
    refine ⟨by omega, ?_⟩
    intro e he
    by_contra hc
    have : 0 < (st.filter (fun e => 3 ≤ cnt e)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he, by omega⟩⟩
    have : 0 < (st.filter (fun e => 2 ≤ cnt e)).card :=
      card_pos.mpr ⟨e, mem_filter.mpr ⟨he, by omega⟩⟩
    omega
  set F : Fin 4 → Finset (Sym2 V) := fun i => (M i \ E2) ∪ (E2 \ M i) with hFdef
  have hE2sub : E2 ⊆ G.edgeFinset := filter_subset _ _
  have hFsub : ∀ i, F i ⊆ G.edgeFinset := by
    intro i e he
    rcases mem_union.mp he with h | h
    · exact hM i (mem_sdiff.mp h).1
    · exact hE2sub (mem_sdiff.mp h).1
  have hB : ∀ v, E2.filter (v ∈ ·) = (G.edgeFinset.filter (v ∈ ·)).filter (fun e => 2 ≤ cnt e) := by
    intro v; ext e; simp only [hE2, mem_filter]; tauto
  have hFv : ∀ i v, ((F i).filter (v ∈ ·)).card +
      2 * (((M i).filter (v ∈ ·)) ∩ E2.filter (v ∈ ·)).card = 2 := by
    intro i v
    have hBc : (E2.filter (v ∈ ·)).card = 1 := by rw [hB]; exact (hv2 v).1
    have hA : ((M i).filter (v ∈ ·)).card = 1 := hpm i v
    set A := (M i).filter (v ∈ ·)
    set B := E2.filter (v ∈ ·)
    have h1 : (F i).filter (v ∈ ·) = (A \ B) ∪ (B \ A) := by
      ext e; simp only [hFdef, A, B, mem_filter, mem_sdiff, mem_union]; tauto
    have hd : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro e h1 h2; simp only [mem_sdiff] at h1 h2; tauto
    rw [h1, card_union_of_disjoint hd]
    have a1 := card_sdiff_add_card_inter A B
    have a2 := card_sdiff_add_card_inter B A
    rw [inter_comm] at a2
    omega
  have hFe : ∀ i, ∀ v, Even ((F i).filter (v ∈ ·)).card := by
    intro i v
    have := hFv i v
    exact ⟨1 - (((M i).filter (v ∈ ·)) ∩ E2.filter (v ∈ ·)).card, by omega⟩
  have hcnt2 : ∀ e ∈ G.edgeFinset, cnt e ≤ 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
    exact (hv2 a).2 _ (mem_filter.mpr ⟨he, Sym2.mem_mk_left _ _⟩)
  have hcovF : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ F i := by
    intro e he
    by_cases h2 : 2 ≤ cnt e
    · have heE2 : e ∈ E2 := mem_filter.mpr ⟨he, h2⟩
      by_contra hall
      push Not at hall
      have hin : ∀ i, e ∈ M i := by
        intro i; by_contra hi
        exact hall i (mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨heE2, hi⟩)))
      have : cnt e = 4 := by
        simp only [hcnt]; rw [filter_true_of_mem (fun i _ => hin i)]; rfl
      have := hcnt2 e he; omega
    · obtain ⟨i, hi⟩ := hcov e he
      refine ⟨i, mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hi, fun h => h2 (mem_filter.mp h).2⟩))⟩
  have hvsum : ∀ v, ∑ i, ((F i).filter (v ∈ ·)).card = 4 := by
    intro v
    obtain ⟨e0, he0⟩ := card_eq_one.mp (hv2 v).1
    have he0m : e0 ∈ (G.edgeFinset.filter (v ∈ ·)).filter (fun e => 2 ≤ cnt e) := by
      rw [he0]; exact mem_singleton_self _
    simp only [mem_filter] at he0m
    have hc0 : cnt e0 = 2 := le_antisymm (hcnt2 e0 he0m.1.1) he0m.2
    have hk : ∀ i, (((M i).filter (v ∈ ·)) ∩ E2.filter (v ∈ ·)).card =
        if e0 ∈ M i then 1 else 0 := by
      intro i
      rw [hB v, he0]
      split_ifs with h
      · rw [card_eq_one]; refine ⟨e0, ?_⟩
        ext e; simp only [mem_inter, mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨h, he0m.1.2⟩, rfl⟩
      · rw [card_eq_zero]; ext e; simp only [mem_inter, mem_filter, mem_singleton]
        simp only [Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hm, _⟩ rfl; exact h hm
    have hs : ∑ i, (((M i).filter (v ∈ ·)) ∩ E2.filter (v ∈ ·)).card = 2 := by
      simp only [hk]; rw [← card_filter]; exact hc0
    have htot : ∑ i, (((F i).filter (v ∈ ·)).card +
        2 * (((M i).filter (v ∈ ·)) ∩ E2.filter (v ∈ ·)).card) = 8 := by
      simp only [hFv]; simp
    rw [sum_add_distrib, ← mul_sum, hs] at htot
    omega
  have hsize : 3 * ∑ i, (F i).card = 4 * #G.edgeFinset := by
    have h1 : ∑ i, 2 * (F i).card = ∑ v : V, 4 := by
      rw [← sum_congr rfl (fun i _ => sum_filter_mem G (F i) (hFsub i)), sum_comm]
      exact sum_congr rfl (fun v _ => hvsum v)
    have h2 := G.sum_degrees_eq_twice_card_edges
    simp only [hcub, sum_const, card_univ, smul_eq_mul] at h1 h2
    rw [← mul_sum] at h1
    omega
  obtain ⟨C0, c0, l0⟩ := even_set_cover G (F 0) (hFsub 0) (hFe 0)
  obtain ⟨C1, c1, l1⟩ := even_set_cover G (F 1) (hFsub 1) (hFe 1)
  obtain ⟨C2, c2, l2⟩ := even_set_cover G (F 2) (hFsub 2) (hFe 2)
  obtain ⟨C3, c3, l3⟩ := even_set_cover G (F 3) (hFsub 3) (hFe 3)
  refine ⟨C0 + C1 + C2 + C3, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := hcovF e he
    fin_cases i
    · obtain ⟨c, hc, hce⟩ := c0 e hi; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := c1 e hi; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := c2 e hi; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := c3 e hi; exact ⟨c, by simp [hc], hce⟩
  · simp only [Arxiv.«2607.06396».totalLength_add]
    rw [Fin.sum_univ_four] at hsize
    omega

lemma trail_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} (c : G.Walk u u) (hc : c.IsTrail) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ c.edges, ∃ d ∈ C, e ∈ d.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ c.length := by
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hev : ∀ x, Even (S.filter (x ∈ ·)).card := by
    intro x
    have hcnt : Even (c.edges.countP fun e => decide (x ∈ e)) :=
      (hc.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
    have hcnt' : (c.edges.countP fun e => decide (x ∈ e)) = (S.filter (x ∈ ·)).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _),
        hS, List.toFinset_filter]
      congr 1; ext e; simp
    rw [← hcnt']; exact hcnt
  obtain ⟨C, hC, hl⟩ := even_set_cover G S hsub hev
  refine ⟨C, fun e he => hC e (by rw [hS, List.mem_toFinset]; exact he), ?_⟩
  have : #S = c.length := by
    rw [hS, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  omega

lemma cover_transfer {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (f : G' →g G)
    (hinj : ∀ e₁ ∈ G'.edgeSet, ∀ e₂ ∈ G'.edgeSet, e₁.map f = e₂.map f → e₁ = e₂)
    (hsurj : ∀ e ∈ G.edgeSet, ∃ e' ∈ G'.edgeSet, e'.map f = e)
    (C' : Multiset (Cycle G')) (hC' : Arxiv.«2607.06396».IsCycleCover G' C') :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      Arxiv.«2607.06396».totalLength C ≤ Arxiv.«2607.06396».totalLength C' := by
  have key : ∀ D : Multiset (Cycle G'), ∃ C : Multiset (Cycle G),
      (∀ d ∈ D, ∀ e ∈ d.edges, ∃ c ∈ C, Sym2.map f e ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ Arxiv.«2607.06396».totalLength D := by
    intro D
    induction D using Multiset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | cons d D ih =>
      obtain ⟨C, hC, hl⟩ := ih
      have htr : (d.walk.map f).IsTrail := by
        rw [Walk.isTrail_def, Walk.edges_map]
        refine List.Nodup.map_on ?_ d.isCycle.isTrail.edges_nodup
        intro x hx y hy hxy
        exact hinj x (d.walk.edges_subset_edgeSet hx) y (d.walk.edges_subset_edgeSet hy) hxy
      obtain ⟨E, hE, hlE⟩ := trail_cover G _ htr
      refine ⟨E + C, ?_, ?_⟩
      · intro d' hd' e he
        rcases Multiset.mem_cons.mp hd' with h | h
        · subst h
          obtain ⟨c, hc, hce⟩ := hE (Sym2.map f e) (by
            rw [Walk.edges_map]; exact List.mem_map_of_mem he)
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
        · obtain ⟨c, hc, hce⟩ := hC d' h e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
      · rw [Arxiv.«2607.06396».totalLength_add]
        simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons] at hl hlE ⊢
        rw [Walk.length_map] at hlE
        have : d.length = d.walk.length := rfl
        omega
  obtain ⟨C, hC, hl⟩ := key C'
  refine ⟨C, ?_, hl⟩
  intro e he
  obtain ⟨e', he', rfl⟩ := hsurj e (mem_edgeFinset.mp he)
  obtain ⟨d, hd, hde⟩ := hC' e' (mem_edgeFinset.mpr he')
  exact hC d hd e' hde

lemma sp_adj_sn {V : Type} (G' : SimpleGraph (Option V)) (u w : V)
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (b : V) :
    G'.Adj (some b) none ↔ b = u ∨ b = w := by
  rw [adj_comm]; exact hns b

lemma sp_adj_map {V : Type} (G : SimpleGraph V) (v u w : V) (G' : SimpleGraph (Option V))
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    {x y : Option V} (h : G'.Adj x y) : G.Adj (x.getD v) (y.getD v) := by
  rcases x with _ | a <;> rcases y with _ | b
  · exact absurd h G'.irrefl
  · rcases (hns b).mp h with rfl | rfl <;> assumption
  · rcases (sp_adj_sn G' u w hns a).mp h with rfl | rfl
    · exact hu.symm
    · exact hw.symm
  · exact ((hss a b).mp h).1

lemma sp_map_mem {V : Type} (G : SimpleGraph V) (v u w : V) (G' : SimpleGraph (Option V))
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (e : Sym2 (Option V)) (he : e ∈ G'.edgeSet) :
    e.map (fun x => x.getD v) ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ x y => exact sp_adj_map G v u w G' hss hns hu hw he

lemma sp_map_injOn {V : Type} [DecidableEq V] (G : SimpleGraph V) (v u w : V)
    (G' : SimpleGraph (Option V))
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (huw : u ≠ w) :
    ∀ e₁ ∈ G'.edgeSet, ∀ e₂ ∈ G'.edgeSet,
      e₁.map (fun x => x.getD v) = e₂.map (fun x => x.getD v) → e₁ = e₂ := by
  have hvw : s(v, w) ≠ s(v, u) := by
    intro h; rcases Sym2.eq_iff.mp h with h | h
    · exact huw h.2.symm
    · exact huw (h.1.symm.trans h.2.symm)
  have key : ∀ e ∈ G'.edgeSet, (fun f : Sym2 V => if f = s(v, u) then s(none, some u) else
      if f = s(v, w) then s(none, some w) else f.map some) (e.map (fun x => x.getD v)) = e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
    rw [mem_edgeSet] at he
    rcases x with _ | a <;> rcases y with _ | b
    · exact absurd he G'.irrefl
    · rcases (hns b).mp he with rfl | rfl
      · simp
      · simp [hvw]
    · rcases (sp_adj_sn G' u w hns a).mp he with rfl | rfl
      · simp [Sym2.eq_swap]
      · simp [Sym2.eq_swap, hvw]
    · obtain ⟨_, h1, h2⟩ := (hss a b).mp he
      simp [h1, h2]
  intro e₁ h₁ e₂ h₂ h
  rw [← key e₁ h₁, ← key e₂ h₂, h]

lemma sp_map_surj {V : Type} (G : SimpleGraph V) (v u w : V) (G' : SimpleGraph (Option V))
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) :
    ∀ e ∈ G.edgeSet, ∃ e' ∈ G'.edgeSet, e'.map (fun x => x.getD v) = e := by
  intro e he
  by_cases h1 : e = s(v, u)
  · subst h1
    exact ⟨s(none, some u), (hns u).mpr (Or.inl rfl), by simp⟩
  by_cases h2 : e = s(v, w)
  · subst h2
    exact ⟨s(none, some w), (hns w).mpr (Or.inr rfl), by simp⟩
  induction e using Sym2.ind with
  | _ a b =>
  exact ⟨s(some a, some b), (hss a b).mpr ⟨he, h1, h2⟩, by simp⟩

lemma sp_deg_eq_filter {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (x : W) : H.degree x = #(H.edgeFinset.filter (x ∈ ·)) := by
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]

lemma sp_image_edgeFinset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w) :
    G'.edgeFinset.image (Sym2.map (fun x => x.getD v)) = G.edgeFinset := by
  ext e
  simp only [mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact sp_map_mem G v u w G' hss hns hu hw e' he'
  · intro he
    exact sp_map_surj G v u w G' hss hns e he

lemma sp_card_edgeFinset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (huw : u ≠ w) : #G'.edgeFinset = #G.edgeFinset := by
  rw [← sp_image_edgeFinset G v u w G' hss hns hu hw, card_image_of_injOn]
  intro a ha b hb h
  exact sp_map_injOn G v u w G' hss hns huw a (mem_edgeFinset.mp ha) b (mem_edgeFinset.mp hb) h

lemma sp_filter_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (huw : u ≠ w) (x : V) :
    #(G.edgeFinset.filter (x ∈ ·)) =
      #(G'.edgeFinset.filter (fun e => x ∈ e.map (fun y => y.getD v))) := by
  rw [← sp_image_edgeFinset G v u w G' hss hns hu hw, filter_image, card_image_of_injOn]
  intro a ha b hb h
  exact sp_map_injOn G v u w G' hss hns huw a (mem_edgeFinset.mp (mem_filter.mp ha).1) b
    (mem_edgeFinset.mp (mem_filter.mp hb).1) h

lemma sp_degree_some {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (huw : u ≠ w) (x : V) (hx : x ≠ v) : G'.degree (some x) = G.degree x := by
  rw [sp_deg_eq_filter, sp_deg_eq_filter, sp_filter_card G v u w G' hss hns hu hw huw]
  congr 1
  apply filter_congr
  intro e _
  rw [Sym2.mem_map]
  constructor
  · intro h; exact ⟨some x, h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rcases y with _ | z
    · exact absurd hyx.symm hx
    · have : z = x := hyx
      subst this; exact hy

lemma sp_degree_none {V : Type} [Fintype V] [DecidableEq V] (u w : V)
    (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (huw : u ≠ w) : G'.degree none = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have : G'.neighborFinset none = {some u, some w} := by
    ext y
    rw [mem_neighborFinset]
    rcases y with _ | b
    · simp
    · rw [hns]; simp
  rw [this, card_pair (by simpa using huw)]

lemma sp_degree_v {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (huw : u ≠ w) : G.degree v = G'.degree (some v) + 2 := by
  rw [← sp_degree_none u w G' hns huw, sp_deg_eq_filter, sp_deg_eq_filter, sp_deg_eq_filter,
    sp_filter_card G v u w G' hss hns hu hw huw, ← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_filter, mem_union, Sym2.mem_map]
    constructor
    · rintro ⟨he, y, hy, hyv⟩
      rcases y with _ | z
      · exact Or.inr ⟨he, hy⟩
      · have : z = v := hyv
        subst this; exact Or.inl ⟨he, hy⟩
    · rintro (⟨he, hy⟩ | ⟨he, hy⟩)
      · exact ⟨he, some v, hy, rfl⟩
      · exact ⟨he, none, hy, rfl⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_edgeFinset] at h1 h2
    have hne : (some v : Option V) ≠ none := by simp
    have : e = s(some v, none) := (Sym2.mem_and_mem_iff hne).mp ⟨h1.2, h2.2⟩
    rw [this, mem_edgeSet, sp_adj_sn G' u w hns] at h1
    rcases h1.1 with h | h
    · exact hu.ne h
    · exact hw.ne h

lemma pushSplit_indecomp {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (huw : u ≠ w)
    (hind : ¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) :
    ¬ ∃ A B : SimpleGraph (Option V),
      A ≤ G' ∧ B ≤ G' ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G'.edgeFinset := by
  rintro ⟨A', B', hA', hB', hAbr, hBbr, hAne, hBne, hDisj, hUnion⟩
  let push (H' : SimpleGraph (Option V)) : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ ∃ x y : Option V, x.getD v = a ∧ y.getD v = b ∧ H'.Adj x y
      symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, h⟩ => ⟨hne.symm, y, x, hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hpush_le : ∀ H' : SimpleGraph (Option V), H' ≤ G' → push H' ≤ G := by
    intro H' hH' a b ⟨_, x, y, hx, hy, h⟩
    rw [← hx, ← hy]
    exact sp_adj_map G v u w G' hss hns hu hw (hH' h)
  have hpush_adj : ∀ (H' : SimpleGraph (Option V)), H' ≤ G' →
      ∀ {x y : Option V}, H'.Adj x y → (push H').Adj (x.getD v) (y.getD v) :=
    fun H' hH' _ _ h => ⟨(sp_adj_map G v u w G' hss hns hu hw (hH' h)).ne, _, _, rfl, rfl, h⟩
  have hpush_edge : ∀ H' : SimpleGraph (Option V), H' ≤ G' →
      (push H').edgeFinset = H'.edgeFinset.image (Sym2.map (fun x => x.getD v)) := by
    intro H' hH'
    ext e
    simp only [mem_image, mem_edgeFinset]
    constructor
    · induction e using Sym2.ind with
      | _ a b =>
      rintro ⟨_, x, y, hx, hy, h⟩
      refine ⟨s(x, y), h, ?_⟩
      simp [hx, hy]
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ x y =>
      exact hpush_adj H' hH' he'
  have hpush_br : ∀ H' : SimpleGraph (Option V), H' ≤ G' → H'.IsBridgeless →
      (push H').IsBridgeless := by
    intro H' hH' hbr e he hbrP
    induction e using Sym2.ind with
    | _ a b =>
    obtain ⟨_, x, y, hx, hy, hxy⟩ := he
    have hnb : ¬ H'.IsBridge s(x, y) := hbr s(x, y) hxy
    rw [isBridge_iff_forall_walk_mem_edges] at hnb hbrP
    push Not at hnb
    obtain ⟨p, hp⟩ := hnb
    let hom : H' →g push H' := ⟨fun z => z.getD v, fun h => hpush_adj H' hH' h⟩
    subst hx hy
    have hmem := hbrP (p.map hom)
    rw [Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e', he', heq⟩ := hmem
    have he'G : e' ∈ G'.edgeSet :=
      SimpleGraph.edgeSet_mono hH' (p.edges_subset_edgeSet he')
    have hxyG : s(x, y) ∈ G'.edgeSet := hH' hxy
    have hsame : e' = s(x, y) :=
      sp_map_injOn G v u w G' hss hns huw e' he'G s(x, y) hxyG (by simpa [hom] using heq)
    rw [hsame] at he'
    exact hp he'
  have hAE := hpush_edge A' hA'
  have hBE := hpush_edge B' hB'
  refine hind ⟨push A', push B', hpush_le A' hA', hpush_le B' hB',
    hpush_br A' hA' hAbr, hpush_br B' hB' hBbr, ?_, ?_, ?_, ?_⟩
  · have : (push A').edgeFinset.Nonempty := by
      rw [hAE]; exact hAne.image (Sym2.map (fun x : Option V => x.getD v))
    convert this
  · have : (push B').edgeFinset.Nonempty := by
      rw [hBE]; exact hBne.image (Sym2.map (fun x : Option V => x.getD v))
    convert this
  · rw [Finset.disjoint_left]
    intro e heA heB
    have heA' : e ∈ A'.edgeFinset.image (Sym2.map (fun x : Option V => x.getD v)) := by
      rw [← hAE]; convert heA
    have heB' : e ∈ B'.edgeFinset.image (Sym2.map (fun x : Option V => x.getD v)) := by
      rw [← hBE]; convert heB
    obtain ⟨e1, he1, rfl⟩ := mem_image.mp heA'
    obtain ⟨e2, he2, heq⟩ := mem_image.mp heB'
    have h1G : e1 ∈ G'.edgeSet := SimpleGraph.edgeSet_mono hA' (mem_edgeFinset.mp he1)
    have h2G : e2 ∈ G'.edgeSet := SimpleGraph.edgeSet_mono hB' (mem_edgeFinset.mp he2)
    have h12 : e2 = e1 := sp_map_injOn G v u w G' hss hns huw e2 h2G e1 h1G heq
    rw [h12] at he2
    exact Finset.disjoint_left.mp hDisj he1 he2
  · have hU : (push A').edgeFinset ∪ (push B').edgeFinset = G.edgeFinset := by
      rw [hAE, hBE, ← Finset.image_union, hUnion]
      exact sp_image_edgeFinset G v u w G' hss hns hu hw
    convert hU

lemma pushSplit_not_supereulerian {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (huw : u ≠ w)
    (hnsup : ¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ x, Even (S.degree x)) :
    ¬ ∃ S' : SimpleGraph (Option V), S' ≤ G' ∧ S'.Connected ∧ ∀ z, Even (S'.degree z) := by
  rintro ⟨S', hS', hS'conn, hS'ev⟩
  let S : SimpleGraph V :=
    { Adj := fun a b => a ≠ b ∧ ∃ x y : Option V, x.getD v = a ∧ y.getD v = b ∧ S'.Adj x y
      symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, h⟩ => ⟨hne.symm, y, x, hy, hx, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hS : S ≤ G := by
    intro a b ⟨_, x, y, hx, hy, h⟩
    rw [← hx, ← hy]
    exact sp_adj_map G v u w G' hss hns hu hw (hS' h)
  have hSadj : ∀ {x y : Option V}, S'.Adj x y → S.Adj (x.getD v) (y.getD v) :=
    fun h => ⟨(sp_adj_map G v u w G' hss hns hu hw (hS' h)).ne, _, _, rfl, rfl, h⟩
  have hSE : S.edgeFinset = S'.edgeFinset.image (Sym2.map (fun x => x.getD v)) := by
    ext e
    simp only [mem_image, mem_edgeFinset]
    constructor
    · induction e using Sym2.ind with
      | _ a b =>
      rintro ⟨_, x, y, hx, hy, h⟩
      refine ⟨s(x, y), h, ?_⟩
      simp [hx, hy]
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ x y =>
      exact hSadj he'
  have hSconn : S.Connected := by
    have : Nonempty V := ⟨v⟩
    let hom : S' →g S := ⟨fun z => z.getD v, fun h => hSadj h⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hS'conn (some a) (some b)
    exact ⟨p.map hom⟩
  have hSfilt : ∀ a : V, #(S.edgeFinset.filter (a ∈ ·)) =
      #(S'.edgeFinset.filter (fun e => a ∈ e.map (fun y => y.getD v))) := by
    intro a
    rw [hSE, filter_image, card_image_of_injOn]
    intro e1 he1 e2 he2 heq
    have h1G : e1 ∈ G'.edgeSet :=
      SimpleGraph.edgeSet_mono hS' (mem_edgeFinset.mp (mem_filter.mp he1).1)
    have h2G : e2 ∈ G'.edgeSet :=
      SimpleGraph.edgeSet_mono hS' (mem_edgeFinset.mp (mem_filter.mp he2).1)
    exact sp_map_injOn G v u w G' hss hns huw e1 h1G e2 h2G heq
  have hSev : ∀ a : V, Even (S.degree a) := by
    intro a
    rw [sp_deg_eq_filter, hSfilt a]
    by_cases hav : a = v
    · subst hav
      have hdisj : Disjoint (S'.edgeFinset.filter (some a ∈ ·))
          (S'.edgeFinset.filter (none ∈ ·)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [mem_filter, mem_edgeFinset] at h1 h2
        have hne : (some a : Option V) ≠ none := by simp
        have heq : e = s(some a, none) := (Sym2.mem_and_mem_iff hne).mp ⟨h1.2, h2.2⟩
        have hmemS' : s(some a, none) ∈ S'.edgeSet := by rw [← heq]; exact h1.1
        have hadj : G'.Adj (some a) none := hS' hmemS'
        rcases (sp_adj_sn G' u w hns a).mp hadj with h | h
        · exact hu.ne h
        · exact hw.ne h
      have hunion : S'.edgeFinset.filter (fun e => a ∈ e.map (fun y => y.getD a)) =
          S'.edgeFinset.filter (some a ∈ ·) ∪ S'.edgeFinset.filter (none ∈ ·) := by
        ext e
        simp only [mem_filter, mem_union, Sym2.mem_map]
        constructor
        · rintro ⟨he, y, hy, hya⟩
          rcases y with _ | z
          · exact Or.inr ⟨he, hy⟩
          · have : z = a := hya
            subst this; exact Or.inl ⟨he, hy⟩
        · rintro (⟨he, hy⟩ | ⟨he, hy⟩)
          · exact ⟨he, some a, hy, rfl⟩
          · exact ⟨he, none, hy, rfl⟩
      rw [hunion, card_union_of_disjoint hdisj, ← sp_deg_eq_filter, ← sp_deg_eq_filter]
      exact (hS'ev (some a)).add (hS'ev none)
    · have hfilt : S'.edgeFinset.filter (fun e => a ∈ e.map (fun y => y.getD v)) =
          S'.edgeFinset.filter (some a ∈ ·) := by
        apply filter_congr
        intro e _
        rw [Sym2.mem_map]
        constructor
        · rintro ⟨y, hy, hya⟩
          rcases y with _ | z
          · exact absurd hya.symm hav
          · have : z = a := hya
            subst this; exact hy
        · intro h; exact ⟨some a, h, rfl⟩
      rw [hfilt, ← sp_deg_eq_filter]
      exact hS'ev (some a)
  exact hnsup ⟨S, hS, hSconn, fun x => by convert hSev x⟩

lemma sp_card_odd {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v u w : V) (G' : SimpleGraph (Option V)) [DecidableRel G'.Adj]
    (hss : ∀ a b, G'.Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w))
    (hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w) (hu : G.Adj v u) (hw : G.Adj v w)
    (huw : u ≠ w) :
    (Finset.univ.filter (fun z : Option V => Odd (G'.degree z))).card =
      (Finset.univ.filter (fun x : V => Odd (G.degree x))).card := by
  have hdv := sp_degree_v G v u w G' hss hns hu hw huw
  have hds := sp_degree_some G v u w G' hss hns hu hw huw
  have hdn := sp_degree_none u w G' hns huw
  symm
  refine Finset.card_bij (fun x _ => some x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_cases hxv : x = v
    · subst hxv
      rw [hdv] at hx
      rcases hx with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    · rw [hds x hxv]; exact hx
  · intro a _ b _ h
    exact Option.some.inj h
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rcases y with _ | x
    · rw [hdn] at hy
      rcases hy with ⟨k, hk⟩
      omega
    · refine ⟨x, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      by_cases hxv : x = v
      · subst hxv
        rw [hdv]
        rcases hy with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [← hds x hxv]; exact hy

lemma all_cases (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∑ x, (G.degree x - 3) = n →
      G.IsBridgeless → G.Connected → (∀ v, 2 ≤ G.degree v) →
      (∀ v, (G.induce {u | u ≠ v}).Connected) →
      (¬ ∃ A B : SimpleGraph V,
        A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
        A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
        Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
      (¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
      4 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card →
        ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
          (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hμ hbr hconn hmin h2conn hind hnsup h4odd
  by_cases h2e : ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card)
  · obtain ⟨S, T, hS, hT, hU, hSe, hTe⟩ := h2e
    obtain ⟨C, hC, hl⟩ := cover_of_two_even G S T hS hT hU hSe hTe
    refine ⟨C, hC, ?_⟩
    have hq : (3 * Arxiv.«2607.06396».totalLength C : ℚ) ≤ 4 * #G.edgeFinset := by exact_mod_cast hl
    have : (0 : ℚ) ≤ #G.edgeFinset := by positivity
    linarith
  by_cases hnear : ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧
      T ⊆ G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset
  · obtain ⟨S, T, D, hS, hT, hSe, hTe, hD, hl⟩ := hnear
    obtain ⟨C, hC, hlC⟩ := cover_of_near_two_even G S T hS hT hSe hTe D hD
    refine ⟨C, hC, ?_⟩
    have hU : #(S ∪ T) ≤ #G.edgeFinset := card_le_card (union_subset hS hT)
    have : 15 * Arxiv.«2607.06396».totalLength C ≤ 21 * #G.edgeFinset := by omega
    have hq : (15 * Arxiv.«2607.06396».totalLength C : ℚ) ≤ 21 * #G.edgeFinset := by
      exact_mod_cast this
    linarith
  by_cases hsub : ∀ v, G.degree v ≤ 3
  · by_cases hdeg2 : ∃ v, G.degree v = 2
    · exact h2 V G hbr hconn hmin hsub hdeg2 h2conn hind hnsup h4odd h2e hnear
    · push Not at hdeg2
      have hcub : ∀ v, G.degree v = 3 := by
        intro v
        have hlo := hmin v
        have hhi := hsub v
        have hne := hdeg2 v
        omega
      by_cases h4m : ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
          (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i)
      · obtain ⟨M, hM, hpm, hcov⟩ := h4m
        obtain ⟨C, hC, hl⟩ := four_matchings G hcub M hM hpm hcov
        refine ⟨C, hC, ?_⟩
        have hq : (3 * Arxiv.«2607.06396».totalLength C : ℚ) ≤ 4 * #G.edgeFinset := by
          exact_mod_cast hl
        have : (0 : ℚ) ≤ #G.edgeFinset := by positivity
        linarith
      · have h4V : 4 ≤ Fintype.card V := by
          calc 4 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card := h4odd
            _ ≤ Finset.univ.card := card_filter_le _ _
            _ = Fintype.card V := Finset.card_univ
        exact h3 V G hbr hconn hcub h2conn hind hnsup h4V h2e hnear h4m
  push Not at hsub
  obtain ⟨v, hv⟩ := hsub
  obtain ⟨u, w, huw, hu, hw, hbr'⟩ := h1 V G hbr v hv
  set G' : SimpleGraph (Option V) := SimpleGraph.fromRel (fun x y : Option V => match x, y with
          | some a, some b => G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w)
          | none, some b => b = u ∨ b = w
          | _, _ => False) with hG'
  have hss : ∀ a b, G'.Adj (some a) (some b) ↔
      G.Adj a b ∧ s(a, b) ≠ s(v, u) ∧ s(a, b) ≠ s(v, w) := by
    intro a b
    rw [hG', fromRel_adj]
    simp only [ne_eq, Option.some.injEq]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · refine ⟨h.1.symm, ?_, ?_⟩
        · rw [Sym2.eq_swap]; exact h.2.1
        · rw [Sym2.eq_swap]; exact h.2.2
    · intro h
      exact ⟨h.1.ne, Or.inl h⟩
  have hns : ∀ b, G'.Adj none (some b) ↔ b = u ∨ b = w := by
    intro b
    rw [hG', fromRel_adj]
    simp
  have hdv := sp_degree_v G v u w G' hss hns hu hw huw
  have hds := sp_degree_some G v u w G' hss hns hu hw huw
  have hdn := sp_degree_none u w G' hns huw
  have hlt : ∑ x, (G'.degree x - 3) < n := by
    rw [Fintype.sum_option, hdn, ← hμ, Nat.zero_add]
    apply Finset.sum_lt_sum
    · intro x _
      by_cases hx : x = v
      · subst hx; omega
      · rw [hds x hx]
    · exact ⟨v, mem_univ _, by omega⟩
  have hmin' : ∀ z : Option V, 2 ≤ G'.degree z := by
    intro z
    rcases z with _ | x
    · omega
    · by_cases hxv : x = v
      · subst hxv; omega
      · rw [hds x hxv]; exact hmin x
  have hind' := pushSplit_indecomp G v u w G' hss hns hu hw huw hind
  have hconn' : G'.Connected :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.connected_of_indecomp
      G' hbr' hmin' ⟨none⟩ hind'
  have h2conn' : ∀ z : Option V, (G'.induce {y | y ≠ z}).Connected :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.two_connected_of_indecomp
      G' hbr' hmin' hind'
  have hnsup' := pushSplit_not_supereulerian G v u w G' hss hns hu hw huw hnsup
  have h4odd' : 4 ≤ (Finset.univ.filter (fun z : Option V => Odd (G'.degree z))).card := by
    rw [sp_card_odd G v u w G' hss hns hu hw huw]
    exact h4odd
  obtain ⟨C', hC', hl'⟩ := ih _ hlt (Option V) G' rfl hbr' hconn' hmin' h2conn' hind' hnsup' h4odd'
  obtain ⟨C, hC, hl⟩ := cover_transfer G G'
    ⟨fun x => x.getD v, fun h => sp_adj_map G v u w G' hss hns hu hw h⟩
    (sp_map_injOn G v u w G' hss hns huw) (sp_map_surj G v u w G' hss hns) C' hC'
  refine ⟨C, hC, ?_⟩
  rw [sp_card_edgeFinset G v u w G' hss hns hu hw huw] at hl'
  have : (Arxiv.«2607.06396».totalLength C : ℚ) ≤ Arxiv.«2607.06396».totalLength C' := by
    exact_mod_cast hl
  linarith

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2.H3 := by
  intro h1 h2 h3 V _ _ G _ hbr hconn hmin h2conn hind hnsup h4odd
  exact all_cases h1 h2 h3 _ V G rfl hbr hconn hmin h2conn hind hnsup h4odd

end

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1
