import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R2
-- Credit: @bigdegenenergy

/-!
# Alon-Tarsi snark core: connected cubic reduction, Petersen colourings, and sparse Berge-Fulkerson covers

In `main`, we eliminate isolated vertices (bridgelessness rules out degree one, so every vertex has
degree zero or three) and induct on `#G.edgeFinset` to decompose `G` into connected, bridgeless,
strictly cubic components. On each component we close 4-flow, sharp near-4-flow
(`20 * #(S ∪ T) + 15 * totalLength D ≤ 21 * #E`), and 4-perfect-matching covers, leaving:
* `H1`: connected bridgeless cubic graphs admitting a Petersen colouring;
* `H2`: connected bridgeless cubic graphs admitting a Berge-Fulkerson 6-PM double cover with a
  low-overlap pair (`30 * #(M 0 ∩ M 1) ≤ #E`);
* `H3`: connected bridgeless cubic snarks with none of the above structures.
-/

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2

/-- A bridgeless graph has no vertex of degree one. -/
lemma degree_ne_one_of_isBridgeless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbr : G.IsBridgeless) (v : V) :
    G.degree v ≠ 1 := by
  intro hdeg
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨u, hu⟩ := hdeg
  have hvu : G.Adj v u := by
    rw [← mem_neighborFinset, hu]
    exact mem_singleton_self u
  have hnb : ¬ G.IsBridge s(v, u) := hbr s(v, u) (G.mem_edgeSet.mpr hvu)
  rw [isBridge_iff_forall_walk_mem_edges] at hnb
  push Not at hnb
  obtain ⟨p, hp⟩ := hnb
  cases p with
  | nil => exact G.ne_of_adj hvu rfl
  | @cons _ w _ hvw q =>
    have hw : w = u := by
      have : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
      rw [hu, mem_singleton] at this
      exact this
    subst hw
    exact hp (by simp [Walk.edges_cons])

/-- A walk starting in a set closed under adjacency lifts to the induced subgraph. -/
lemma exists_liftWalkToInduce {V : Type} {G : SimpleGraph V} (S : Set V)
    (hclosed : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) :
    ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      ∃ q : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        q.edges.map (Sym2.map Subtype.val) = p.edges := by
  intro u v p
  induction p with
  | nil =>
    intro hu hv
    exact ⟨.nil, rfl⟩
  | @cons a b c hab p ih =>
    intro ha hc
    have hb : b ∈ S := hclosed ha hab
    obtain ⟨q, hq⟩ := ih hb hc
    exact ⟨Walk.cons (show (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) q,
      by simp [Walk.edges_cons, hq]⟩

/-- An induced subgraph on a set closed under adjacency inherits bridgelessness. -/
lemma induce_isBridgeless {V : Type} {G : SimpleGraph V} (hbr : G.IsBridgeless)
    (S : Set V) (hclosed : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) :
    (G.induce S).IsBridgeless := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
  have huv : G.Adj u.1 v.1 := (G.induce S).mem_edgeSet.mp he
  have hnb : ¬ G.IsBridge s(u.1, v.1) := hbr s(u.1, v.1) (G.mem_edgeSet.mpr huv)
  rw [isBridge_iff_forall_walk_mem_edges] at hnb ⊢
  push Not at hnb ⊢
  obtain ⟨p, hp⟩ := hnb
  obtain ⟨q, hq⟩ := exists_liftWalkToInduce S hclosed p u.2 v.2
  refine ⟨q, fun hmem => hp ?_⟩
  rw [← hq]
  exact List.mem_map.mpr ⟨s(u, v), hmem, rfl⟩

/-- Degrees are preserved on an induced subgraph closed under adjacency. -/
lemma induce_degree_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (hclosed : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) (u : S) :
    (G.induce S).degree u = G.degree u.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : S) _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨⟨w, hclosed u.2 hw⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩

/-- Lifting a cycle family from an induced subgraph preserves total length and maps covered edges. -/
lemma lift_cycle_family {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (C : Multiset (Cycle (G.induce S))) :
    ∃ C' : Multiset (Cycle G),
      (∀ (u v : S), (∃ c ∈ C, s(u, v) ∈ c.edges) → ∃ c' ∈ C', s(u.1, v.1) ∈ c'.edges) ∧
      Arxiv.«2607.06396».totalLength C' = Arxiv.«2607.06396».totalLength C := by
  let emb : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  let f : Cycle (G.induce S) → Cycle G := fun c =>
    ⟨emb c.base, c.walk.map emb.toHom, c.isCycle.map emb.injective⟩
  refine ⟨C.map f, ?_, ?_⟩
  · intro u v ⟨c, hc, hce⟩
    refine ⟨f c, Multiset.mem_map_of_mem f hc, ?_⟩
    show s(u.1, v.1) ∈ (c.walk.map emb.toHom).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨s(u, v), hce, rfl⟩
  · simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    exact Walk.length_map emb.toHom c.walk

/-- Splitting edges across a set closed under adjacency preserves the edge count. -/
lemma card_edges_induce_split {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (hclosed : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S) :
    #(G.induce S).edgeFinset + #(G.induce Sᶜ).edgeFinset = #G.edgeFinset := by
  classical
  set E1 : Finset (Sym2 V) := (G.induce S).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  set E2 : Finset (Sym2 V) := (G.induce Sᶜ).edgeFinset.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have h1 : #E1 = #(G.induce S).edgeFinset := Finset.card_map _
  have h2 : #E2 = #(G.induce Sᶜ).edgeFinset := Finset.card_map _
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_map] at he1 he2
    obtain ⟨e1, _, rfl⟩ := he1
    obtain ⟨e2, _, hEq⟩ := he2
    induction e1 using Sym2.ind with
    | _ u1 v1 =>
    induction e2 using Sym2.ind with
    | _ u2 v2 =>
    simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq, Sym2.rel_iff',
      Prod.mk.injEq, Prod.swap_prod_mk] at hEq
    rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
    · exact u2.2 (h ▸ u1.2)
    · exact u2.2 (h ▸ v1.2)
  have hunion : E1 ∪ E2 = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
    simp only [E1, E2, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro (⟨e1, he1, hEq⟩ | ⟨e2, he2, hEq⟩)
      · induction e1 using Sym2.ind with
        | _ u v =>
        simp only [Sym2.map_mk] at hEq
        rw [← G.mem_edgeSet, ← hEq]; exact he1
      · induction e2 using Sym2.ind with
        | _ u v =>
        simp only [Sym2.map_mk] at hEq
        rw [← G.mem_edgeSet, ← hEq]; exact he2
    · intro hxy
      by_cases hx : x ∈ S
      · left
        have hy : y ∈ S := hclosed hx hxy
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
      · right
        have hy : y ∉ S := fun hy => hx (hclosed hy hxy.symm)
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
  rw [← h1, ← h2, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Connected bridgeless cubic graphs admitting a Petersen colouring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 3) →
    (∃ φ : Sym2 V → Fin 15, ∀ v : V, (G.incidenceFinset v).image φ ∈
      ({({0, 4, 5} : Finset (Fin 15)), {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
        {5, 10, 14}, {6, 12, 13}, {7, 10, 11}, {8, 13, 14}, {9, 11, 12}} :
          Finset (Finset (Fin 15)))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Connected bridgeless cubic graphs admitting a sparse-overlap Berge-Fulkerson cover. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 3) →
    (∃ M : Fin 6 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧
      (∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2) ∧
      30 * #(M 0 ∩ M 1) ≤ #G.edgeFinset) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Connected bridgeless cubic snark core with none of the above structures. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 3) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      20 * #(S ∪ T) + 15 * Arxiv.«2607.06396».totalLength D ≤ 21 * #G.edgeFinset) →
    (¬ ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i)) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ v : V, (G.incidenceFinset v).image φ ∈
      ({({0, 4, 5} : Finset (Fin 15)), {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
        {5, 10, 14}, {6, 12, 13}, {7, 10, 11}, {8, 13, 14}, {9, 11, 12}} :
          Finset (Finset (Fin 15)))) →
    (¬ ∃ M : Fin 6 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧
      (∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2) ∧
      30 * #(M 0 ∩ M 1) ≤ #G.edgeFinset) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Solving a connected bridgeless cubic graph from `H1`, `H2`, `H3` and parent theorems. -/
lemma solve_connected_cubic (h1 : H1) (h2 : H2) (h3 : H3)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hbr : G.IsBridgeless) (hcub : ∀ v, G.degree v = 3) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  by_cases htwo : ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card)
  · obtain ⟨S, T, hS, hT, hU, hSe, hTe⟩ := htwo
    obtain ⟨C, hC, hl⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.cover_of_two_even
        G S T hS hT hU hSe hTe
    refine ⟨C, hC, ?_⟩
    have hq : (3 : ℚ) * Arxiv.«2607.06396».totalLength C ≤ 4 * #G.edgeFinset := by
      exact_mod_cast hl
    have h0 : (0 : ℚ) ≤ #G.edgeFinset := by positivity
    linarith
  by_cases hnear : ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      20 * #(S ∪ T) + 15 * Arxiv.«2607.06396».totalLength D ≤ 21 * #G.edgeFinset
  · obtain ⟨S, T, D, hS, hT, hSe, hTe, hD, hl⟩ := hnear
    obtain ⟨C, hC, hlC⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.cover_of_near_two_even
        G S T hS hT hSe hTe D hD
    refine ⟨C, hC, ?_⟩
    have h15 : 15 * Arxiv.«2607.06396».totalLength C ≤ 21 * #G.edgeFinset := by omega
    have hq : (15 : ℚ) * Arxiv.«2607.06396».totalLength C ≤ 21 * #G.edgeFinset := by
      exact_mod_cast h15
    linarith
  by_cases h4 : ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i)
  · obtain ⟨M, hM, hpm, hcov⟩ := h4
    obtain ⟨C, hC, hl⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.four_matchings
        G hcub M hM hpm hcov
    refine ⟨C, hC, ?_⟩
    have hq : (3 : ℚ) * Arxiv.«2607.06396».totalLength C ≤ 4 * #G.edgeFinset := by
      exact_mod_cast hl
    have h0 : (0 : ℚ) ≤ #G.edgeFinset := by positivity
    linarith
  by_cases hpet : ∃ φ : Sym2 V → Fin 15, ∀ v : V, (G.incidenceFinset v).image φ ∈
      ({({0, 4, 5} : Finset (Fin 15)), {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
        {5, 10, 14}, {6, 12, 13}, {7, 10, 11}, {8, 13, 14}, {9, 11, 12}} :
          Finset (Finset (Fin 15)))
  · exact h1 V G hconn hbr hcub hpet
  by_cases hbf : ∃ M : Fin 6 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧
      (∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2) ∧
      30 * #(M 0 ∩ M 1) ≤ #G.edgeFinset
  · exact h2 V G hconn hbr hcub hbf
  exact h3 V G hconn hbr hcub htwo hnear h4 hpet hbf

/-- Strong induction on `#G.edgeFinset`: any bridgeless graph with degrees in `{0, 3}` has a `7/5` cover. -/
lemma solve_zero_three (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      #G.edgeFinset = n → G.IsBridgeless → (∀ v, G.degree v = 0 ∨ G.degree v = 3) →
        ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
          (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hbr hdeg
  classical
  by_cases hE : G.edgeFinset = ∅
  · exact Arxiv.«2607.06396».exists_cover_of_edgeFinset_eq_empty G hE
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  induction e0 using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := G.mem_edgeFinset.mp he0
  let S : Set V := {v | G.Reachable a v}
  have hclosedS : ∀ ⦃x y : V⦄, x ∈ S → G.Adj x y → y ∈ S :=
    fun _ _ hx hxy => hx.trans hxy.reachable
  have hclosedSc : ∀ ⦃x y : V⦄, x ∈ Sᶜ → G.Adj x y → y ∈ Sᶜ :=
    fun _ _ hx hxy hy => hx (hy.trans hxy.symm.reachable)
  have : Nonempty S := ⟨⟨a, Reachable.refl a⟩⟩
  set G1 := G.induce S
  set G2 := G.induce Sᶜ
  have hbr1 : G1.IsBridgeless := induce_isBridgeless hbr S hclosedS
  have hbr2 : G2.IsBridgeless := induce_isBridgeless hbr Sᶜ hclosedSc
  have hdeg1 : ∀ u : S, G1.degree u = 3 := by
    rintro ⟨x, hx⟩
    rw [induce_degree_eq G S hclosedS ⟨x, hx⟩]
    rcases hdeg x with h0 | h3
    · exfalso
      have hne0 : G.degree x ≠ 0 := by
        by_cases hua : x = a
        · rw [hua, ← card_neighborFinset_eq_degree]
          exact Finset.card_ne_zero.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
        · obtain ⟨p⟩ := hx
          have hnil : ¬ p.Nil := fun h => hua (by cases h; rfl)
          have hpen := p.adj_penultimate hnil
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_ne_zero.mpr ⟨p.penultimate, (G.mem_neighborFinset _ _).mpr hpen.symm⟩
      exact hne0 h0
    · exact h3
  have hdeg2 : ∀ u : ↑(Sᶜ), G2.degree u = 0 ∨ G2.degree u = 3 := by
    intro u
    rw [induce_degree_eq G Sᶜ hclosedSc u]
    exact hdeg u.1
  have hconn1 : G1.Connected := by
    refine ⟨fun u v => ?_⟩
    have ha : a ∈ S := Reachable.refl a
    have hreach : ∀ w : S, G1.Reachable ⟨a, ha⟩ w := by
      intro w
      obtain ⟨p⟩ := w.2
      obtain ⟨q, _⟩ := exists_liftWalkToInduce S hclosedS p ha w.2
      exact ⟨q⟩
    exact (hreach u).symm.trans (hreach v)
  have hsplit : #G1.edgeFinset + #G2.edgeFinset = #G.edgeFinset :=
    card_edges_induce_split G S hclosedS
  have hpos1 : 0 < #G1.edgeFinset := by
    refine Finset.card_pos.mpr ⟨s(⟨a, Reachable.refl a⟩, ⟨b, hab.reachable⟩), ?_⟩
    rw [mem_edgeFinset]
    exact hab
  have hlt2 : #G2.edgeFinset < n := by omega
  obtain ⟨C1, hC1, hl1⟩ := solve_connected_cubic h1 h2 h3 G1 hconn1 hbr1 hdeg1
  obtain ⟨C2, hC2, hl2⟩ := ih #G2.edgeFinset hlt2 ↑(Sᶜ) G2 rfl hbr2 hdeg2
  obtain ⟨C1', hcov1, hlen1⟩ := lift_cycle_family G S C1
  obtain ⟨C2', hcov2, hlen2⟩ := lift_cycle_family G Sᶜ C2
  refine ⟨C1' + C2', ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : G.Adj x y := G.mem_edgeFinset.mp he
    by_cases hx : x ∈ S
    · have hy : y ∈ S := hclosedS hx hxy
      obtain ⟨c, hc, hce⟩ := hcov1 ⟨x, hx⟩ ⟨y, hy⟩ (hC1 _ (G1.mem_edgeFinset.mpr hxy))
      exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
    · have hy : y ∈ Sᶜ := hclosedSc hx hxy
      obtain ⟨c, hc, hce⟩ := hcov2 ⟨x, hx⟩ ⟨y, hy⟩ (hC2 _ (G2.mem_edgeFinset.mpr hxy))
      exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
  · rw [Arxiv.«2607.06396».totalLength_add, hlen1, hlen2]
    have hsplitq : (#G1.edgeFinset : ℚ) + (#G2.edgeFinset : ℚ) = #G.edgeFinset := by
      exact_mod_cast hsplit
    push_cast
    linarith

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 V _ _ G _ hbr _ hle3 hne2 _ _ _
  refine solve_zero_three h1 h2 h3 #G.edgeFinset V G rfl hbr (fun v => ?_)
  have h1v := degree_ne_one_of_isBridgeless G hbr v
  have h2v := hne2 v
  have h3v := hle3 v
  omega

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R2
