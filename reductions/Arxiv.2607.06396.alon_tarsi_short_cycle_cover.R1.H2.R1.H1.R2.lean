import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R2
-- Credit: @bigdegenenergy

/-!
Alon-Tarsi short cycle cover, subcubic non-4-flow case: reduction to the connected 2-3-degree
snark core, split by Petersen colourability (Jaeger 1988), generalized 4-T-join covers
(after Steffen 2015), and one-cycle near-4-flows (after Hagglund and Markstrom 2013).

Proved in `main` by strong induction on vertex count: any bridgeless subcubic graph reduces to
connected bridgeless graphs whose vertices all have degree two or three, with at least one vertex
of degree three and no cover by two even edge sets. The remaining connected core is split into:
* `H1`: graphs admitting a subcubic Petersen colouring;
* `H2`: graphs admitting a generalized 4-T-join cover of total size at most `7/5 |E|`;
* `H3`: graphs admitting two even edge sets and one cycle covering the rest within the credit bound;
* `H4`: the remaining open core satisfying none of `H1`, `H2`, `H3`.
-/

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2

/-- A bridgeless graph has no vertex of degree one. -/
lemma degree_ne_one_of_isBridgeless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbr : G.IsBridgeless) (v : V) :
    G.degree v ≠ 1 := by
  intro hdeg
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (by rw [hw]; simp)
  have hnb : ¬ G.IsBridge s(v, w) := hbr s(v, w) hvw
  rw [isBridge_iff] at hnb
  push Not at hnb
  obtain ⟨p⟩ := hnb
  cases p with
  | nil => exact hvw.ne rfl
  | @cons _ u _ hvu _ =>
    rw [deleteEdges_adj] at hvu
    have hu : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu.1
    rw [hw, Finset.mem_singleton] at hu
    subst hu
    exact hvu.2 (Set.mem_singleton _)

/-- A connected graph with an edge has no isolated vertex. -/
lemma degree_ne_zero_of_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {u : V} (hu : 0 < G.degree u) (v : V) : G.degree v ≠ 0 := by
  intro hdeg
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero] at hdeg
  have hv_adj : ∀ x, ¬ G.Adj v x := by
    intro x h
    have hx : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).mpr h
    rw [hdeg] at hx
    exact Finset.notMem_empty x hx
  have hv_reach : ∀ x, G.Reachable v x → x = v := by
    intro x ⟨p⟩
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hv_adj _)
  have huv : u = v := hv_reach u (hconn v u)
  subst huv
  rw [← card_neighborFinset_eq_degree, hdeg] at hu
  simp at hu

/-- Lift a walk in `G.deleteEdges {e}` staying inside a closed-under-adjacency set `S`
to a walk in `(G.induce S).deleteEdges {e'}`. -/
lemma walk_lift_induce_delete {V : Type} {G : SimpleGraph V}
    {S : Set V} (hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S)
    {x y : S} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (p : (G.deleteEdges {s(x.1, y.1)}).Walk a b) :
    ((G.induce S).deleteEdges {s(x, y)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u w v huw q ih =>
    rw [deleteEdges_adj] at huw
    have hw : w ∈ S := hclosed u ha w huw.1
    have hne : s((⟨u, ha⟩ : S), (⟨w, hw⟩ : S)) ∉ ({s(x, y)} : Set (Sym2 S)) := by
      intro hmem
      rw [Set.mem_singleton_iff] at hmem
      apply huw.2
      rw [Set.mem_singleton_iff]
      have := congrArg (Sym2.map Subtype.val) hmem
      simpa using this
    have hadj : ((G.induce S).deleteEdges {s(x, y)}).Adj ⟨u, ha⟩ ⟨w, hw⟩ :=
      deleteEdges_adj.mpr ⟨huw.1, hne⟩
    exact (Adj.reachable hadj).trans (ih hw hb)

/-- A subgraph induced on a union of connected components is bridgeless if `G` is. -/
lemma induce_isBridgeless {V : Type} {G : SimpleGraph V}
    (hbr : G.IsBridgeless) {S : Set V} (hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) :
    (G.induce S).IsBridgeless := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x.1 y.1 := he
    have hnb : ¬ G.IsBridge s(x.1, y.1) := hbr s(x.1, y.1) hxy
    rw [isBridge_iff] at hnb ⊢
    push Not at hnb ⊢
    obtain ⟨p⟩ := hnb
    exact walk_lift_induce_delete hclosed x.2 y.2 p

/-- Degree is preserved on a union of connected components. -/
lemma induce_degree_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) (x : S) :
    (G.induce S).degree x = G.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro b hb
    rw [mem_neighborFinset] at hb
    exact ⟨⟨b, hclosed x.1 x.2 b hb⟩, (mem_neighborFinset _ _ _).mpr hb, rfl⟩

/-- Edge count splits additively across a clopen vertex set `S` and its complement. -/
lemma card_edgeFinset_split {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    [DecidableRel (G.induce S).Adj] [DecidableRel (G.induce Sᶜ).Adj]
    (hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) :
    #(G.induce S).edgeFinset + #(G.induce Sᶜ).edgeFinset = #G.edgeFinset := by
  classical
  let f1 : Sym2 S ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let f2 : Sym2 (Sᶜ : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E1 := (G.induce S).edgeFinset.map f1
  let E2 := (G.induce Sᶜ).edgeFinset.map f2
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_map] at h1 h2
    obtain ⟨e1, _, rfl⟩ := h1
    obtain ⟨e2, _, hEq⟩ := h2
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ c d =>
        simp only [f1, f2, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at hEq
        rcases hEq with ⟨hca, _⟩ | ⟨hcb, _⟩
        · exact c.2 (hca.symm ▸ a.2)
        · exact c.2 (hcb.symm ▸ b.2)
  have hunion : E1 ∪ E2 = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [E1, E2, f1, f2, Finset.mem_union, Finset.mem_map, mem_edgeFinset,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨e1, he1, heq⟩ | ⟨e2, he2, heq⟩)
        · induction e1 using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he1
            · exact he1.symm
        · induction e2 using Sym2.ind with
          | _ x y =>
            simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he2
            · exact he2.symm
      · intro hab
        by_cases ha : a ∈ S
        · have hb : b ∈ S := hclosed a ha b hab
          exact Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
        · have hb : b ∉ S := fun hb => ha (hclosed b hb a hab.symm)
          exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Strong induction on vertex count reducing any bridgeless subcubic graph to the connected
2-3-degree non-4-flow core. -/
lemma subcubic_cover_of_core
    (hcore : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
      (∃ v, G.degree v = 3) →
      (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
        ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
          (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsBridgeless → (∀ v, G.degree v ≤ 3) →
        ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
          5 * Arxiv.«2607.06396».totalLength C ≤ 7 * #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hcard hbr hsub
    classical
    by_cases hev : ∀ v, Even (G.degree v)
    · have hev' : ∀ v, Even (G.edgeFinset.filter (v ∈ ·)).card := by
        intro v
        rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
        exact hev v
      obtain ⟨C, hC, hlen⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
          G G.edgeFinset Subset.rfl hev'
      exact ⟨C, hC, by omega⟩
    by_cases h4 : ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
        S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
        (∀ v, Even (T.filter (v ∈ ·)).card)
    · obtain ⟨S, T, hS, hT, hU, hSe, hTe⟩ := h4
      obtain ⟨C, hC, hlen⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.cover_of_two_even
          G S T hS hT hU hSe hTe
      exact ⟨C, hC, by omega⟩
    push Not at hev
    obtain ⟨v_odd, hv_odd⟩ := hev
    have hv_odd' : Odd (G.degree v_odd) := Nat.not_even_iff_odd.mp hv_odd
    by_cases hconn : G.Connected
    · have hdeg23 : ∀ v, G.degree v = 2 ∨ G.degree v = 3 := by
        intro v
        have hle := hsub v
        have hne1 := degree_ne_one_of_isBridgeless G hbr v
        have hpos : 0 < G.degree v_odd := by
          obtain ⟨k, hk⟩ := hv_odd'
          omega
        have hne0 := degree_ne_zero_of_connected G hconn hpos v
        omega
      have hv3 : G.degree v_odd = 3 := by
        rcases hdeg23 v_odd with h2 | h3
        · exfalso; rw [h2] at hv_odd; exact hv_odd ⟨1, rfl⟩
        · exact h3
      obtain ⟨C, hC, hq⟩ := hcore V G hconn hbr hdeg23 ⟨v_odd, hv3⟩ h4
      exact ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G C).mp hq⟩
    · have hne : Nonempty V := ⟨v_odd⟩
      have hnp : ¬ G.Preconnected := fun hp => hconn ⟨hp⟩
      rw [Preconnected] at hnp
      push Not at hnp
      obtain ⟨u0, u1, hnr⟩ := hnp
      let S : Set V := {v | G.Reachable u0 v}
      have hclosedS : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S := fun a ha b hab =>
        ha.trans (Adj.reachable hab)
      have hclosedSc : ∀ a ∈ Sᶜ, ∀ b, G.Adj a b → b ∈ Sᶜ := fun a ha b hab hb =>
        ha (hb.trans (Adj.reachable hab.symm))
      have hlt1 : Fintype.card S < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun hsurj => by
            obtain ⟨⟨x, hx⟩, hxu⟩ := hsurj u1
            dsimp only at hxu
            change G.Reachable u0 x at hx
            rw [hxu] at hx
            exact hnr hx)
      have hlt2 : Fintype.card (Sᶜ : Set V) < n := by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          (fun hsurj => by
            obtain ⟨⟨x, hx⟩, hxu⟩ := hsurj u0
            dsimp only at hxu
            change ¬ G.Reachable u0 x at hx
            rw [hxu] at hx
            exact hx (Reachable.refl u0))
      have hbr1 : (G.induce S).IsBridgeless := induce_isBridgeless hbr hclosedS
      have hbr2 : (G.induce Sᶜ).IsBridgeless := induce_isBridgeless hbr hclosedSc
      have hsub1 : ∀ x : S, (G.induce S).degree x ≤ 3 := fun x =>
        (induce_degree_eq G hclosedS x).le.trans (hsub x.1)
      have hsub2 : ∀ x : (Sᶜ : Set V), (G.induce Sᶜ).degree x ≤ 3 := fun x =>
        (induce_degree_eq G hclosedSc x).le.trans (hsub x.1)
      obtain ⟨C1, hC1, hl1⟩ := ih (Fintype.card S) hlt1 S (G.induce S) rfl hbr1 hsub1
      obtain ⟨C2, hC2, hl2⟩ := ih (Fintype.card (Sᶜ : Set V)) hlt2 (Sᶜ : Set V)
        (G.induce Sᶜ) rfl hbr2 hsub2
      let embS : G.induce S ↪g G := Embedding.induce S
      let embSc : G.induce Sᶜ ↪g G := Embedding.induce Sᶜ
      let liftS : Cycle (G.induce S) → Cycle G := fun c =>
        ⟨c.base.1, c.walk.map embS.toHom, c.isCycle.map embS.injective⟩
      let liftSc : Cycle (G.induce Sᶜ) → Cycle G := fun c =>
        ⟨c.base.1, c.walk.map embSc.toHom, c.isCycle.map embSc.injective⟩
      refine ⟨C1.map liftS + C2.map liftSc, ?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp he
          by_cases ha : a ∈ S
          · have hb : b ∈ S := hclosedS a ha b hab
            obtain ⟨c, hc, hce⟩ := hC1 s(⟨a, ha⟩, ⟨b, hb⟩) (mem_edgeFinset.mpr hab)
            refine ⟨liftS c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hc)), ?_⟩
            show s(a, b) ∈ (c.walk.map embS.toHom).edges
            rw [Walk.edges_map]
            exact List.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hce, rfl⟩
          · have hb : b ∉ S := fun hb => ha (hclosedS b hb a hab.symm)
            obtain ⟨c, hc, hce⟩ := hC2 s(⟨a, ha⟩, ⟨b, hb⟩) (mem_edgeFinset.mpr hab)
            refine ⟨liftSc c, Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hc)), ?_⟩
            show s(a, b) ∈ (c.walk.map embSc.toHom).edges
            rw [Walk.edges_map]
            exact List.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hce, rfl⟩
      · have hm1 : Arxiv.«2607.06396».totalLength (C1.map liftS) =
            Arxiv.«2607.06396».totalLength C1 := by
          simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
          congr 1; apply Multiset.map_congr rfl; intro c _
          exact Walk.length_map embS.toHom c.walk
        have hm2 : Arxiv.«2607.06396».totalLength (C2.map liftSc) =
            Arxiv.«2607.06396».totalLength C2 := by
          simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
          congr 1; apply Multiset.map_congr rfl; intro c _
          exact Walk.length_map embSc.toHom c.walk
        rw [Arxiv.«2607.06396».totalLength_add, hm1, hm2]
        have hsplit := card_edgeFinset_split G S hclosedS
        omega

/-- Connected 2-3-degree non-4-flow core with a subcubic Petersen colouring (Jaeger 1988). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (∃ v, G.degree v = 3) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (let PE : Finset (Sym2 (Fin 10)) :=
      {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
       s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
    ∃ φ : Sym2 V → Sym2 (Fin 10),
      (∀ e ∈ G.edgeFinset, φ e ∈ PE) ∧
      (∀ v, G.degree v = 2 →
        ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
      (∀ v, G.degree v = 3 →
        ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Connected 2-3-degree non-4-flow core with a generalized 4-T-join cover (after Steffen 2015). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (∃ v, G.degree v = 3) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (∃ M : Fin 4 → Finset (Sym2 V),
      (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∉ M i) ∧
      5 * (∑ i : Fin 4, #(M i)) ≤ 7 * #G.edgeFinset) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Connected 2-3-degree non-4-flow core with a one-cycle near-4-flow within the credit bound. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (∃ v, G.degree v = 3) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (∃ (S T : Finset (Sym2 V)) (c : Cycle G),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Open connected 2-3-degree snark core satisfying none of `H1`, `H2`, `H3`. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (∃ v, G.degree v = 3) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ let PE : Finset (Sym2 (Fin 10)) :=
      {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
       s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
    ∃ φ : Sym2 V → Sym2 (Fin 10),
      (∀ e ∈ G.edgeFinset, φ e ∈ PE) ∧
      (∀ v, G.degree v = 2 →
        ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
      (∀ v, G.degree v = 3 →
        ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))) →
    (¬ ∃ M : Fin 4 → Finset (Sym2 V),
      (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∉ M i) ∧
      5 * (∑ i : Fin 4, #(M i)) ≤ 7 * #G.edgeFinset) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 V _ _ G _ hbr _ hsub _
  have hcore : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → H.IsBridgeless → (∀ v, H.degree v = 2 ∨ H.degree v = 3) →
      (∃ v, H.degree v = 3) →
      (¬ ∃ S T : Finset (Sym2 W), S ⊆ H.edgeFinset ∧ T ⊆ H.edgeFinset ∧ S ∪ T = H.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
        ∃ C : Multiset (Cycle H), Arxiv.«2607.06396».IsCycleCover H C ∧
          (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #H.edgeFinset := by
    intro W _ _ H _ hconn hbrH hdeg h3v h4f
    by_cases hp :
      let PE : Finset (Sym2 (Fin 10)) :=
        {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
         s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
      ∃ φ : Sym2 W → Sym2 (Fin 10),
        (∀ e ∈ H.edgeFinset, φ e ∈ PE) ∧
        (∀ v, H.degree v = 2 →
          ∀ e₁ ∈ H.incidenceFinset v, ∀ e₂ ∈ H.incidenceFinset v, φ e₁ = φ e₂) ∧
        (∀ v, H.degree v = 3 →
          ∃ w : Fin 10, (H.incidenceFinset v).image φ = PE.filter (w ∈ ·))
    · exact h1 W H hconn hbrH hdeg h3v h4f hp
    by_cases hm :
      ∃ M : Fin 4 → Finset (Sym2 W),
        (∀ i, M i ⊆ H.edgeFinset) ∧
        (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (H.degree v)) ∧
        (∀ e ∈ H.edgeFinset, ∃ i, e ∈ M i) ∧
        (∀ e ∈ H.edgeFinset, ∃ i, e ∉ M i) ∧
        5 * (∑ i : Fin 4, #(M i)) ≤ 7 * #H.edgeFinset
    · exact h2 W H hconn hbrH hdeg h3v h4f hm
    by_cases hn :
      ∃ (S T : Finset (Sym2 W)) (c : Cycle H),
        S ⊆ H.edgeFinset ∧ T ⊆ H.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
        (∀ e ∈ H.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
        15 * c.length ≤ #H.edgeFinset + 20 * #(H.edgeFinset \ (S ∪ T))
    · exact h3 W H hconn hbrH hdeg h3v h4f hn
    exact h4 W H hconn hbrH hdeg h3v h4f hp hm hn
  obtain ⟨C, hC, hlen⟩ := subcubic_cover_of_core hcore (Fintype.card V) V G rfl hbr hsub
  exact ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G C).mpr hlen⟩

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2
