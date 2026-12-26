import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1
import Mathlib

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R2 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2
-- Credit: @bigdegenenergy

/-!
# Alon-Tarsi with an odd vertex: 2-connected edge-indecomposable reduction to supereulerian,
two-odd-vertex, and core cases

By strong induction on the number of edges, Veblen's theorem handles all even-degree graphs, and
any decomposition into two nonempty edge-disjoint bridgeless subgraphs combines inductively.
Removing isolated vertices from an edge-indecomposable graph with an odd-degree vertex leaves a
connected, 2-vertex-connected, edge-indecomposable bridgeless graph with minimum degree at least 2.
By the handshaking lemma, the number of odd-degree vertices is even and at least 2. We split into:

* `H1`: supereulerian graphs (containing a spanning connected even subgraph), provable via
  Jaeger-Catlin's 4-flow theorem (giving total length at most `4/3 |E|`).
* `H2`: bridgeless graphs with exactly two vertices of odd degree, provable via two edge-disjoint
  paths between the odd vertices (Menger's theorem for k = 2, giving total length at most `4/3 |E|`).
* `H3`: the remaining open core: connected, 2-vertex-connected, edge-indecomposable,
  non-supereulerian bridgeless graphs with minimum degree at least 2 and at least 4 odd-degree
  vertices.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2

noncomputable section

/-- Supereulerian graphs: every finite simple graph containing a connected spanning even subgraph
has a cycle cover of total length at most `7/5 |E|`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Bridgeless graphs with exactly two vertices of odd degree have a cycle cover of total length
at most `7/5 |E|`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (Finset.univ.filter (fun v => Odd (G.degree v))).card = 2 →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- The remaining open core: connected, 2-vertex-connected, edge-indecomposable, non-supereulerian
bridgeless graphs with minimum degree at least 2 and at least 4 vertices of odd degree. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, 2 ≤ G.degree v) →
    (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
    4 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

lemma exists_cycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hev : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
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
  have hpen : G.Adj p.penultimate v := p.adj_penultimate hnil
  have hmem : p.penultimate ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; exact hpen.symm
  have h2 : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    have hpos : 0 < G.degree v := by
      rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨_, hmem⟩
    obtain ⟨k, hk⟩ := hev v
    omega
  obtain ⟨w, hw, hwne⟩ := exists_mem_ne h2 p.penultimate
  rw [mem_neighborFinset] at hw
  by_cases hws : w ∈ p.support
  · exact hwne (hac.eq_penultimate_of_adj_end hp hw hws)
  · have hp' : (p.concat hw).IsPath := hp.concat hws hw
    have hP : P (p.length + 1) := ⟨u, w, p.concat hw, hp', by simp⟩
    exact Nat.findGreatest_is_greatest (by omega) (hbound _ hP) hP

lemma even_degree_delete {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hev : ∀ v, Even (G.degree v)) {u : V} (c : G.Walk u u)
    (hc : c.IsTrail) (x : V) :
    Even ((G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree x) := by
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hcnt : Even (c.edges.countP fun e => decide (x ∈ e)) :=
    (hc.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
  have hcnt' : (c.edges.countP fun e => decide (x ∈ e)) = (S.filter (x ∈ ·)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _),
      hS, List.toFinset_filter]
    congr 1
    ext e
    simp
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edgeFinset_deleteEdges]
  have hfs : (G.edgeFinset \ S).filter (x ∈ ·) =
      (G.edgeFinset.filter (x ∈ ·)) \ (S.filter (x ∈ ·)) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have hfsub : S.filter (x ∈ ·) ⊆ G.edgeFinset.filter (x ∈ ·) := filter_subset_filter _ hsub
  rw [hfs, card_sdiff_of_subset hfsub, ← hcnt']
  have hA : Even (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]; exact hev x
  have hle : (c.edges.countP fun e => decide (x ∈ e)) ≤ (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [hcnt']; exact card_le_card hfsub
  exact (Nat.even_sub hle).mpr (iff_of_true hA hcnt)

theorem veblen {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      #G.edgeFinset = n → (∀ v, Even (G.degree v)) →
        ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
          Arxiv.«2607.06396».totalLength C ≤ #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn hev
  by_cases hE : G.edgeFinset = ∅
  · exact ⟨0, (Arxiv.«2607.06396».isCycleCover_zero_iff G).mpr hE, by simp⟩
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hE
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he
  obtain ⟨u, c, hc⟩ := exists_cycle G hev hab
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  set G' := G.deleteEdges (S : Set (Sym2 V)) with hG'
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hScard : #S = c.length := by
    rw [hS, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hE' : G'.edgeFinset = G.edgeFinset \ S := by
    convert edgeFinset_deleteEdges (G := G) S
  have hcard' : #G'.edgeFinset + c.length = #G.edgeFinset := by
    rw [hE', card_sdiff_of_subset hsub, hScard]
    have := card_le_card hsub
    omega
  have hev' : ∀ v, Even (G'.degree v) := fun v => even_degree_delete G hev c hc.isTrail v
  obtain ⟨C', hC', hlen'⟩ := ih #G'.edgeFinset (by omega) G' rfl hev'
  have hle : G' ≤ G := deleteEdges_le _
  let f : Cycle G' → Cycle G := fun d =>
    ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨⟨u, c, hc⟩ ::ₘ C'.map f, ?_, ?_⟩
  · intro e he
    by_cases heS : e ∈ S
    · refine ⟨⟨u, c, hc⟩, Multiset.mem_cons_self _ _, ?_⟩
      rw [hS, List.mem_toFinset] at heS
      exact heS
    · have he' : e ∈ G'.edgeFinset := by rw [hE']; exact mem_sdiff.mpr ⟨he, heS⟩
      obtain ⟨d, hd, hed⟩ := hC' e he'
      refine ⟨f d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem f hd), ?_⟩
      show e ∈ (d.walk.mapLe hle).edges
      rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C'.map f) =
        Arxiv.«2607.06396».totalLength C' := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    have hcons : Arxiv.«2607.06396».totalLength (⟨u, c, hc⟩ ::ₘ C'.map f) =
        c.length + Arxiv.«2607.06396».totalLength (C'.map f) := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons]
      rfl
    rw [hcons, hmap]
    omega

theorem combine_edge_disjoint_covers {V : Type} [Fintype V] [DecidableEq V]
    {G H K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hH : H ≤ G) (hK : K ≤ G)
    (hDisj : Disjoint H.edgeFinset K.edgeFinset)
    (hUnion : H.edgeFinset ∪ K.edgeFinset = G.edgeFinset)
    {C : Multiset (Cycle H)} {D : Multiset (Cycle K)}
    (hC : Arxiv.«2607.06396».IsCycleCover H C) (hD : Arxiv.«2607.06396».IsCycleCover K D)
    (hClen : (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #H.edgeFinset)
    (hDlen : (Arxiv.«2607.06396».totalLength D : ℚ) ≤ 7 / 5 * #K.edgeFinset) :
    ∃ E : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G E ∧
      (Arxiv.«2607.06396».totalLength E : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  let liftCycle {J : SimpleGraph V} (h : J ≤ G) (c : Cycle J) : Cycle G :=
    ⟨c.base, c.walk.mapLe h, (Walk.isCycle_mapLe h).mpr c.isCycle⟩
  have liftLen {J : SimpleGraph V} (h : J ≤ G) (F : Multiset (Cycle J)) :
      Arxiv.«2607.06396».totalLength (F.map (liftCycle h)) = Arxiv.«2607.06396».totalLength F := by
    simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    exact Walk.length_mapLe h c.walk
  refine ⟨C.map (liftCycle hH) + D.map (liftCycle hK), ?_, ?_⟩
  · intro e he
    rw [← hUnion, Finset.mem_union] at he
    rcases he with he | he
    · obtain ⟨c, hc, hce⟩ := hC e he
      refine ⟨liftCycle hH c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hc)), ?_⟩
      show e ∈ (c.walk.mapLe hH).edges
      rw [Walk.edges_mapLe_eq_edges]; exact hce
    · obtain ⟨d, hd, hde⟩ := hD e he
      refine ⟨liftCycle hK d, Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hd)), ?_⟩
      show e ∈ (d.walk.mapLe hK).edges
      rw [Walk.edges_mapLe_eq_edges]; exact hde
  · rw [Arxiv.«2607.06396».totalLength_add, liftLen, liftLen,
      ← hUnion, Finset.card_union_of_disjoint hDisj]
    push_cast
    linarith

lemma even_sum_iff_even_card_odd {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) : Even (∑ x ∈ s, f x) ↔ Even (s.filter (fun x => Odd (f x))).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.even_add, Nat.even_add_one, ← ih]
      have hna : ¬ Even (f a) := Nat.not_even_iff_odd.mpr hodd
      tauto
    · rw [Nat.even_add, ← ih]
      have hae : Even (f a) := Nat.not_odd_iff_even.mp hodd
      tauto

lemma two_le_degree_of_bridgeless {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hbr : G.IsBridgeless)
    {v : V} (hv : G.degree v ≠ 0) : 2 ≤ G.degree v := by
  by_contra hlt
  have h1 : (G.neighborFinset v).card = 1 := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
  have hvw : G.Adj v w := by
    have : w ∈ G.neighborFinset v := by rw [hw]; exact Finset.mem_singleton_self w
    exact (mem_neighborFinset G v w).mp this
  apply hbr s(v, w) hvw
  rw [isBridge_iff_forall_walk_mem_edges]
  intro p
  cases p with
  | nil => exact absurd rfl hvw.ne
  | @cons _ u _ hvu p' =>
    have hu : u = w := by
      have : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hvu
      rw [hw, Finset.mem_singleton] at this
      exact this
    subst hu
    simp [Walk.edges_cons]

lemma mem_support_degree_ne_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) (hne : ¬ p.Nil) :
    ∀ z ∈ p.support, G.degree z ≠ 0 := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons a b c hab p' ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_pos.mpr ⟨b, (mem_neighborFinset G z b).mpr hab⟩).ne'
    · cases p' with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz'
        subst hz'
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨a, (mem_neighborFinset G z a).mpr hab.symm⟩).ne'
      | cons hbc p'' =>
        exact ih (by simp) z hz'

lemma exists_liftWalkSub {V : Type} {G : SimpleGraph V} {P : V → Prop} :
    ∀ {u v : V} (p : G.Walk u v) (hu : P u) (hv : P v) (_ : ∀ z ∈ p.support, P z),
      ∃ p' : (G.induce P).Walk ⟨u, hu⟩ ⟨v, hv⟩, p'.edges.map (Sym2.map Subtype.val) = p.edges := by
  intro u v p
  induction p with
  | nil =>
    intro hu hv _
    exact ⟨Walk.nil, rfl⟩
  | @cons a b c hab p' ih =>
    intro ha hc hP
    have hb : P b := hP b (by simp [Walk.support_cons])
    obtain ⟨q, hq⟩ := ih hb hc (fun z hz => hP z (by simp [Walk.support_cons, hz]))
    have hab' : (G.induce P).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact ⟨Walk.cons hab' q, by simp [Walk.edges_cons, hq]⟩

lemma exists_liftWalkGraph {V : Type} {G H : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (_ : ∀ e ∈ p.edges, e ∈ H.edgeSet),
      ∃ p' : H.Walk u v, p'.edges = p.edges := by
  intro u v p
  induction p with
  | nil =>
    intro _
    exact ⟨Walk.nil, rfl⟩
  | @cons a b c _ p' ih =>
    intro h
    obtain ⟨q, hq⟩ := ih (fun e he => h e (by simp [Walk.edges_cons, he]))
    have hab' : H.Adj a b := h s(a, b) (by simp [Walk.edges_cons])
    exact ⟨Walk.cons hab' q, by simp [Walk.edges_cons, hq]⟩

lemma walk_cross_mem_of_sep {V : Type} {G : SimpleGraph V} (P Q : V → Prop) (v : V)
    (hdisj : ∀ x, ¬ (P x ∧ Q x))
    (hPQ : ∀ a b, G.Adj a b → ¬ (P a ∧ Q b))
    (hcov : ∀ x, P x ∨ Q x ∨ x = v) :
    ∀ {a b : V} (p : G.Walk a b), (P a ∨ a = v) → Q b → v ∈ p.support := by
  intro a b p
  induction p with
  | nil =>
    intro ha hb
    rcases ha with hPa | rfl
    · exact absurd ⟨hPa, hb⟩ (hdisj _)
    · simp
  | @cons x y z hxy p' ih =>
    intro hx hz
    rcases hx with hPx | rfl
    · rcases hcov y with hPy | hQy | rfl
      · exact List.mem_cons_of_mem _ (ih (Or.inl hPy) hz)
      · exact absurd ⟨hPx, hQy⟩ (hPQ x y hxy)
      · exact List.mem_cons_of_mem _ (ih (Or.inr rfl) hz)
    · simp [Walk.support_cons]

lemma connected_of_indecomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbr : G.IsBridgeless) (hmin : ∀ v, 2 ≤ G.degree v) (hneV : Nonempty V)
    (hind : ¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) :
    G.Connected := by
  by_contra hnc
  haveI : Nonempty V := hneV
  obtain ⟨x₀⟩ := hneV
  have hnotall : ¬ ∀ u, G.Reachable x₀ u := by
    intro hall
    exact hnc ⟨fun u w => (hall u).symm.trans (hall w)⟩
  push Not at hnotall
  obtain ⟨y₀, hy₀⟩ := hnotall
  let P : V → Prop := fun u => G.Reachable x₀ u
  let A : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ P a ∧ P b
      symm := ⟨fun _ _ ⟨h, ha, hb⟩ => ⟨h.symm, hb, ha⟩⟩
      loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
  let B : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ ¬ P a ∧ ¬ P b
      symm := ⟨fun _ _ ⟨h, ha, hb⟩ => ⟨h.symm, hb, ha⟩⟩
      loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
  have hA : A ≤ G := fun _ _ h => h.1
  have hB : B ≤ G := fun _ _ h => h.1
  have hPclosed : ∀ a b, G.Adj a b → (P a ↔ P b) := fun a b hab =>
    ⟨fun ha => ha.trans hab.reachable, fun hb => hb.trans hab.symm.reachable⟩
  have hAbr : A.IsBridgeless := by
    intro e he hbrA
    induction e using Sym2.ind with
    | _ a b =>
    have hab : A.Adj a b := he
    have hnb : ¬ G.IsBridge s(a, b) := hbr s(a, b) hab.1
    rw [isBridge_iff_forall_walk_mem_edges] at hnb hbrA
    push_neg at hnb
    obtain ⟨p, hp⟩ := hnb
    have hPwalk : ∀ e' ∈ p.edges, e' ∈ A.edgeSet := by
      have hPsupp : ∀ z ∈ p.support, P z := fun z hz =>
        hab.2.1.trans (p.takeUntil z hz).reachable
      intro e' he'
      induction e' using Sym2.ind with
      | _ u w =>
      have huw : G.Adj u w := p.edges_subset_edgeSet he'
      have hu : u ∈ p.support := Walk.fst_mem_support_of_mem_edges p he'
      have hw : w ∈ p.support := Walk.snd_mem_support_of_mem_edges p he'
      exact ⟨huw, hPsupp u hu, hPsupp w hw⟩
    obtain ⟨p', hp'⟩ := exists_liftWalkGraph p hPwalk
    have := hbrA p'
    rw [hp'] at this
    exact hp this
  have hBbr : B.IsBridgeless := by
    intro e he hbrB
    induction e using Sym2.ind with
    | _ a b =>
    have hab : B.Adj a b := he
    have hnb : ¬ G.IsBridge s(a, b) := hbr s(a, b) hab.1
    rw [isBridge_iff_forall_walk_mem_edges] at hnb hbrB
    push_neg at hnb
    obtain ⟨p, hp⟩ := hnb
    have hQwalk : ∀ e' ∈ p.edges, e' ∈ B.edgeSet := by
      have hQsupp : ∀ z ∈ p.support, ¬ P z := fun z hz hPz =>
        hab.2.1 (hPz.trans (p.takeUntil z hz).reachable.symm)
      intro e' he'
      induction e' using Sym2.ind with
      | _ u w =>
      have huw : G.Adj u w := p.edges_subset_edgeSet he'
      have hu : u ∈ p.support := Walk.fst_mem_support_of_mem_edges p he'
      have hw : w ∈ p.support := Walk.snd_mem_support_of_mem_edges p he'
      exact ⟨huw, hQsupp u hu, hQsupp w hw⟩
    obtain ⟨p', hp'⟩ := exists_liftWalkGraph p hQwalk
    have := hbrB p'
    rw [hp'] at this
    exact hp this
  have hAne : A.edgeFinset.Nonempty := by
    have hpos : 0 < (G.neighborFinset x₀).card := by
      rw [card_neighborFinset_eq_degree]; have := hmin x₀; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hxw : G.Adj x₀ w := (mem_neighborFinset G x₀ w).mp hw
    exact ⟨s(x₀, w), mem_edgeFinset.mpr ⟨hxw, Reachable.refl x₀, hxw.reachable⟩⟩
  have hBne : B.edgeFinset.Nonempty := by
    have hpos : 0 < (G.neighborFinset y₀).card := by
      rw [card_neighborFinset_eq_degree]; have := hmin y₀; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hyw : G.Adj y₀ w := (mem_neighborFinset G y₀ w).mp hw
    have hnw : ¬ P w := fun hPw => hy₀ ((hPclosed y₀ w hyw).mpr hPw)
    exact ⟨s(y₀, w), mem_edgeFinset.mpr ⟨hyw, hy₀, hnw⟩⟩
  have hDisj : Disjoint A.edgeFinset B.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heA heB
    induction e using Sym2.ind with
    | _ a b =>
    exact (mem_edgeFinset.mp heB).2.1 (mem_edgeFinset.mp heA).2.1
  have hUnion : A.edgeFinset ∪ B.edgeFinset = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
    simp only [Finset.mem_union, mem_edgeFinset]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hab
      by_cases hPa : P a
      · exact Or.inl ⟨hab, hPa, (hPclosed a b hab).mp hPa⟩
      · exact Or.inr ⟨hab, hPa, fun hPb => hPa ((hPclosed a b hab).mpr hPb)⟩
  refine hind ⟨A, B, hA, hB, hAbr, hBbr, ?_, ?_, ?_, ?_⟩
  · convert hAne
  · convert hBne
  · convert hDisj
  · convert hUnion

lemma two_connected_of_indecomp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbr : G.IsBridgeless) (hmin : ∀ v, 2 ≤ G.degree v)
    (hind : ¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) :
    ∀ v, (G.induce {u | u ≠ v}).Connected := by
  intro v
  let Gv := G.induce {u | u ≠ v}
  have hneSub : Nonempty ↑({u : V | u ≠ v}) := by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]; have := hmin v; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
    exact ⟨⟨w, hvw.ne.symm⟩⟩
  by_contra hnc
  have : Nonempty ↑({u : V | u ≠ v}) := hneSub
  obtain ⟨x₀⟩ := hneSub
  have hnotall : ¬ ∀ u : ↑({u : V | u ≠ v}), Gv.Reachable x₀ u := by
    intro hall
    exact hnc ⟨fun u w => (hall u).symm.trans (hall w)⟩
  push Not at hnotall
  obtain ⟨y₀, hy₀⟩ := hnotall
  let P : V → Prop := fun u => ∃ hu : u ≠ v, Gv.Reachable x₀ ⟨u, hu⟩
  let Q : V → Prop := fun u => ∃ hu : u ≠ v, ¬ Gv.Reachable x₀ ⟨u, hu⟩
  have hdisjPQ : ∀ u, ¬ (P u ∧ Q u) := by
    rintro u ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩; exact h2 h1
  have hcov : ∀ u, P u ∨ Q u ∨ u = v := by
    intro u
    by_cases huv : u = v
    · exact Or.inr (Or.inr huv)
    · by_cases hr : Gv.Reachable x₀ ⟨u, huv⟩
      · exact Or.inl ⟨huv, hr⟩
      · exact Or.inr (Or.inl ⟨huv, hr⟩)
  have hPQ : ∀ a b, G.Adj a b → ¬ (P a ∧ Q b) := by
    rintro a b hab ⟨⟨ha, hra⟩, ⟨hb, hrb⟩⟩
    have hadj : Gv.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact hrb (hra.trans hadj.reachable)
  have hQP : ∀ a b, G.Adj a b → ¬ (Q a ∧ P b) := fun a b hab ⟨h1, h2⟩ =>
    hPQ b a hab.symm ⟨h2, h1⟩
  let A : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ (P a ∨ a = v) ∧ (P b ∨ b = v)
      symm := ⟨fun _ _ ⟨h, ha, hb⟩ => ⟨h.symm, hb, ha⟩⟩
      loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
  let B : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ (Q a ∨ a = v) ∧ (Q b ∨ b = v)
      symm := ⟨fun _ _ ⟨h, ha, hb⟩ => ⟨h.symm, hb, ha⟩⟩
      loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
  have hA : A ≤ G := fun _ _ h => h.1
  have hB : B ≤ G := fun _ _ h => h.1
  have hSideBr : ∀ (P1 Q1 : V → Prop) (H : SimpleGraph V),
      (∀ u, ¬ (P1 u ∧ Q1 u)) →
      (∀ a b, G.Adj a b → ¬ (P1 a ∧ Q1 b)) →
      (∀ u, P1 u ∨ Q1 u ∨ u = v) →
      (∀ u, Q1 u → u ≠ v) →
      (∀ a b, H.Adj a b ↔ G.Adj a b ∧ (P1 a ∨ a = v) ∧ (P1 b ∨ b = v)) →
      H.IsBridgeless := by
    intro P1 Q1 H hd1 hPQ1 hcov1 hQ1ne hHadj e he hbrH
    induction e using Sym2.ind with
    | _ a b =>
    have hab : H.Adj a b := he
    have hab' := (hHadj a b).mp hab
    have hnb : ¬ G.IsBridge s(a, b) := hbr s(a, b) hab'.1
    rw [isBridge_iff_forall_walk_mem_edges] at hnb hbrH
    push_neg at hnb
    obtain ⟨p, hp⟩ := hnb
    let q := p.toPath
    have hq_not_mem : s(a, b) ∉ q.1.edges := fun hmem => hp (Walk.edges_toPath_subset p hmem)
    have hq_supp : ∀ z ∈ q.1.support, P1 z ∨ z = v := by
      intro z hz
      rcases hcov1 z with hPz | hQz | rfl
      · exact Or.inl hPz
      · exfalso
        have hzv : z ≠ v := hQ1ne z hQz
        let q1 := q.1.takeUntil z hz
        let q2 := q.1.dropUntil z hz
        have hv1 : v ∈ q1.support :=
          walk_cross_mem_of_sep P1 Q1 v hd1 hPQ1 hcov1 q1 hab'.2.1 hQz
        have hv2 : v ∈ q2.support := by
          have := walk_cross_mem_of_sep P1 Q1 v hd1 hPQ1 hcov1 q2.reverse hab'.2.2 hQz
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hv2_tail : v ∈ q2.support.tail := by
          have hcons : q2.support = z :: q2.support.tail := by
            cases q2 <;> simp [Walk.support_nil, Walk.support_cons]
          rw [hcons, List.mem_cons] at hv2
          rcases hv2 with rfl | ht
          · exact absurd rfl hzv
          · exact ht
        have hnodup : q.1.support.Nodup := q.2.support_nodup
        have happ : q1.append q2 = q.1 := Walk.take_spec q.1 hz
        rw [← happ, Walk.support_append] at hnodup
        exact (List.nodup_append.mp hnodup).2.2 v hv1 v hv2_tail rfl
      · exact Or.inr rfl
    have hHedges : ∀ e' ∈ q.1.edges, e' ∈ H.edgeSet := by
      intro e' he'
      induction e' using Sym2.ind with
      | _ u w =>
      have huw : G.Adj u w := q.1.edges_subset_edgeSet he'
      have hu : u ∈ q.1.support := Walk.fst_mem_support_of_mem_edges q.1 he'
      have hw : w ∈ q.1.support := Walk.snd_mem_support_of_mem_edges q.1 he'
      exact (hHadj u w).mpr ⟨huw, hq_supp u hu, hq_supp w hw⟩
    obtain ⟨q', hq'⟩ := exists_liftWalkGraph q.1 hHedges
    have := hbrH q'
    rw [hq'] at this
    exact hq_not_mem this
  have hAbr : A.IsBridgeless :=
    hSideBr P Q A hdisjPQ hPQ hcov (fun _ ⟨hu, _⟩ => hu) (fun _ _ => Iff.rfl)
  have hBbr : B.IsBridgeless :=
    hSideBr Q P B (fun u ⟨h1, h2⟩ => hdisjPQ u ⟨h2, h1⟩) hQP
      (fun u => by rcases hcov u with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
      (fun _ ⟨hu, _⟩ => hu) (fun _ _ => Iff.rfl)
  have hAne : A.edgeFinset.Nonempty := by
    have hpos : 0 < (G.neighborFinset x₀.1).card := by
      rw [card_neighborFinset_eq_degree]; have := hmin x₀.1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hxw : G.Adj x₀.1 w := (mem_neighborFinset G x₀.1 w).mp hw
    have hPx : P x₀.1 := ⟨x₀.2, Reachable.refl x₀⟩
    have hPw : P w ∨ w = v := by
      rcases hcov w with h | h | h
      · exact Or.inl h
      · exact absurd ⟨hPx, h⟩ (hPQ x₀.1 w hxw)
      · exact Or.inr h
    exact ⟨s(x₀.1, w), mem_edgeFinset.mpr ⟨hxw, Or.inl hPx, hPw⟩⟩
  have hBne : B.edgeFinset.Nonempty := by
    have hpos : 0 < (G.neighborFinset y₀.1).card := by
      rw [card_neighborFinset_eq_degree]; have := hmin y₀.1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hyw : G.Adj y₀.1 w := (mem_neighborFinset G y₀.1 w).mp hw
    have hQy : Q y₀.1 := ⟨y₀.2, hy₀⟩
    have hQw : Q w ∨ w = v := by
      rcases hcov w with h | h | h
      · exact absurd ⟨hQy, h⟩ (hQP y₀.1 w hyw)
      · exact Or.inl h
      · exact Or.inr h
    exact ⟨s(y₀.1, w), mem_edgeFinset.mpr ⟨hyw, Or.inl hQy, hQw⟩⟩
  have hDisj : Disjoint A.edgeFinset B.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heA heB
    induction e using Sym2.ind with
    | _ a b =>
    have h1 := mem_edgeFinset.mp heA
    have h2 := mem_edgeFinset.mp heB
    have ha : a = v := by
      rcases h1.2.1 with hPa | rfl
      · rcases h2.2.1 with hQa | rfl
        · exact absurd ⟨hPa, hQa⟩ (hdisjPQ a)
        · rfl
      · rfl
    have hb : b = v := by
      rcases h1.2.2 with hPb | rfl
      · rcases h2.2.2 with hQb | rfl
        · exact absurd ⟨hPb, hQb⟩ (hdisjPQ b)
        · rfl
      · rfl
    subst ha; subst hb
    exact h1.1.ne rfl
  have hUnion : A.edgeFinset ∪ B.edgeFinset = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
    simp only [Finset.mem_union, mem_edgeFinset]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hab
      rcases hcov a with hPa | hQa | rfl
      · rcases hcov b with hPb | hQb | rfl
        · exact Or.inl ⟨hab, Or.inl hPa, Or.inl hPb⟩
        · exact absurd ⟨hPa, hQb⟩ (hPQ a b hab)
        · exact Or.inl ⟨hab, Or.inl hPa, Or.inr rfl⟩
      · rcases hcov b with hPb | hQb | rfl
        · exact absurd ⟨hQa, hPb⟩ (hQP a b hab)
        · exact Or.inr ⟨hab, Or.inl hQa, Or.inl hQb⟩
        · exact Or.inr ⟨hab, Or.inl hQa, Or.inr rfl⟩
      · rcases hcov b with hPb | hQb | rfl
        · exact Or.inl ⟨hab, Or.inr rfl, Or.inl hPb⟩
        · exact Or.inr ⟨hab, Or.inr rfl, Or.inl hQb⟩
        · exact absurd rfl hab.ne
  refine hind ⟨A, B, hA, hB, hAbr, hBbr, ?_, ?_, ?_, ?_⟩
  · convert hAne
  · convert hBne
  · convert hDisj
  · convert hUnion

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ hbr _
  suffices allGraphs : ∀ (n : ℕ) (J : SimpleGraph V) [DecidableRel J.Adj],
      #J.edgeFinset = n → J.IsBridgeless →
        ∃ C : Multiset (Cycle J), Arxiv.«2607.06396».IsCycleCover J C ∧
          (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #J.edgeFinset by
    exact allGraphs _ G rfl hbr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J _ hn hj
  by_cases hev : ∀ v, Even (J.degree v)
  · obtain ⟨C, hC, hlen⟩ := veblen _ J rfl hev
    refine ⟨C, hC, ?_⟩
    have hq : (Arxiv.«2607.06396».totalLength C : ℚ) ≤ #J.edgeFinset := by exact_mod_cast hlen
    have h0 : (0 : ℚ) ≤ #J.edgeFinset := by positivity
    linarith
  by_cases hsplit : ∃ A B : SimpleGraph V,
      A ≤ J ∧ B ≤ J ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = J.edgeFinset
  · obtain ⟨A, B, hA, hB, ha, hb, hneA, hneB, hdisj, hUnion⟩ := hsplit
    have hsum : #A.edgeFinset + #B.edgeFinset = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hUnion, hn]
    have hposA := Finset.card_pos.mpr hneA
    have hposB := Finset.card_pos.mpr hneB
    obtain ⟨CA, hCA, hlenA⟩ := ih #A.edgeFinset (by omega) A rfl ha
    obtain ⟨CB, hCB, hlenB⟩ := ih #B.edgeFinset (by omega) B rfl hb
    exact combine_edge_disjoint_covers hA hB hdisj hUnion hCA hCB hlenA hlenB
  push_neg at hev
  obtain ⟨vodd, hvodd⟩ := hev
  have hvodd' : Odd (J.degree vodd) := Nat.not_even_iff_odd.mp hvodd
  -- Restrict to non-isolated vertices
  let P : V → Prop := fun v => J.degree v ≠ 0
  let V' : Type := {v : V // P v}
  let K : SimpleGraph V' := J.induce P
  have hdeg_eq : ∀ x : V', K.degree x = J.degree x.1 := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact hy
    · intro y1 _ y2 _ h
      exact Subtype.ext h
    · intro y hy
      rw [mem_neighborFinset] at hy
      have hyP : P y := by
        dsimp only [P]
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨x.1, (mem_neighborFinset J y x.1).mpr hy.symm⟩).ne'
      exact ⟨⟨y, hyP⟩, (mem_neighborFinset K x ⟨y, hyP⟩).mpr hy, rfl⟩
  have hedge_card : #K.edgeFinset = #J.edgeFinset := by
    refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
      rw [mem_edgeFinset] at he ⊢
      exact he
    · intro e1 _ e2 _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
      have hab : J.Adj a b := mem_edgeFinset.mp he
      have haP : P a := by
        dsimp only [P]
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨b, (mem_neighborFinset J a b).mpr hab⟩).ne'
      have hbP : P b := by
        dsimp only [P]
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨a, (mem_neighborFinset J b a).mpr hab.symm⟩).ne'
      exact ⟨s(⟨a, haP⟩, ⟨b, hbP⟩), mem_edgeFinset.mpr hab, rfl⟩
  have hKbr : K.IsBridgeless := by
    intro e he hbrK
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : J.Adj x.1 y.1 := he
    have hnb : ¬ J.IsBridge s(x.1, y.1) := hj s(x.1, y.1) hxy
    rw [isBridge_iff_forall_walk_mem_edges] at hnb hbrK
    push Not at hnb
    obtain ⟨p, hp⟩ := hnb
    have hne : ¬ p.Nil := by
      have aux : ∀ {a b : V} (w : J.Walk a b), J.Adj a b → ¬ w.Nil := fun w hab hnil => by
        cases w with
        | nil => exact hab.ne rfl
        | cons _ _ => simp at hnil
      exact aux p hxy
    have hP : ∀ z ∈ p.support, P z := mem_support_degree_ne_zero J p hne
    obtain ⟨p', hp'⟩ := exists_liftWalkSub p x.2 y.2 hP
    have hmem := hbrK p'
    have : s(x.1, y.1) ∈ p.edges := by
      rw [← hp']
      exact List.mem_map_of_mem hmem
    exact hp this
  have hKmin : ∀ x : V', 2 ≤ K.degree x := fun x =>
    two_le_degree_of_bridgeless K hKbr (by rw [hdeg_eq]; exact x.2)
  have hKneV : Nonempty V' := by
    have hne0 : J.degree vodd ≠ 0 := by rcases hvodd' with ⟨k, hk⟩; omega
    exact ⟨⟨vodd, hne0⟩⟩
  have hKind : ¬ ∃ A B : SimpleGraph V',
      A ≤ K ∧ B ≤ K ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = K.edgeFinset := by
    rintro ⟨A', B', hA', hB', hA'br, hB'br, hA'ne, hB'ne, hA'B'disj, hA'B'union⟩
    let push (H' : SimpleGraph V') : SimpleGraph V :=
      { Adj := fun a b => ∃ ha hb, H'.Adj ⟨a, ha⟩ ⟨b, hb⟩
        symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
        loopless := ⟨fun _ ⟨ha, _, h⟩ => h.ne rfl⟩ }
    have hpush_le : ∀ H', H' ≤ K → push H' ≤ J := fun H' hle _ _ ⟨_, _, h⟩ => hle h
    have hpush_br : ∀ H', H'.IsBridgeless → (push H').IsBridgeless := by
      intro H' hbrH' e he hbrP
      induction e using Sym2.ind with
      | _ a b =>
      obtain ⟨ha, hb, hab⟩ := he
      have hnb : ¬ H'.IsBridge s(⟨a, ha⟩, ⟨b, hb⟩) := hbrH' s(⟨a, ha⟩, ⟨b, hb⟩) hab
      rw [isBridge_iff_forall_walk_mem_edges] at hnb hbrP
      push_neg at hnb
      obtain ⟨p, hp⟩ := hnb
      let hom : H' →g push H' := ⟨Subtype.val, fun h => ⟨_, _, h⟩⟩
      have hmem := hbrP (p.map hom)
      rw [Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e', he', heq⟩ := hmem
      have : e' = s(⟨a, ha⟩, ⟨b, hb⟩) := Sym2.map.injective Subtype.val_injective heq
      rw [this] at he'
      exact hp he'
    have hpush_ne : ∀ H', H'.edgeFinset.Nonempty → (push H').edgeFinset.Nonempty := by
      intro H' ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
      exact ⟨s(x.1, y.1), mem_edgeFinset.mpr ⟨x.2, y.2, mem_edgeFinset.mp he⟩⟩
    have hpush_disj : Disjoint (push A').edgeFinset (push B').edgeFinset := by
      rw [Finset.disjoint_left]
      intro e heA heB
      induction e using Sym2.ind with
      | _ a b =>
      obtain ⟨ha, hb, h1⟩ := mem_edgeFinset.mp heA
      obtain ⟨_, _, h2⟩ := mem_edgeFinset.mp heB
      have h1' : s((⟨a, ha⟩ : V'), (⟨b, hb⟩ : V')) ∈ A'.edgeFinset := mem_edgeFinset.mpr h1
      have h2' : s((⟨a, ha⟩ : V'), (⟨b, hb⟩ : V')) ∈ B'.edgeFinset := mem_edgeFinset.mpr h2
      exact Finset.disjoint_left.mp hA'B'disj h1' h2'
    have hpush_union : (push A').edgeFinset ∪ (push B').edgeFinset = J.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
      simp only [Finset.mem_union, mem_edgeFinset]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
        · exact hA' h
        · exact hB' h
      · intro hab
        have haP : P a := by
          dsimp only [P]
          rw [← card_neighborFinset_eq_degree]
          exact (Finset.card_pos.mpr ⟨b, (mem_neighborFinset J a b).mpr hab⟩).ne'
        have hbP : P b := by
          dsimp only [P]
          rw [← card_neighborFinset_eq_degree]
          exact (Finset.card_pos.mpr ⟨a, (mem_neighborFinset J b a).mpr hab.symm⟩).ne'
        have heK : s(⟨a, haP⟩, ⟨b, hbP⟩) ∈ K.edgeFinset := mem_edgeFinset.mpr hab
        rw [← hA'B'union, Finset.mem_union] at heK
        rcases heK with h | h
        · exact Or.inl ⟨haP, hbP, mem_edgeFinset.mp h⟩
        · exact Or.inr ⟨haP, hbP, mem_edgeFinset.mp h⟩
    refine hsplit ⟨push A', push B', hpush_le A' hA', hpush_le B' hB',
      hpush_br A' hA'br, hpush_br B' hB'br, ?_, ?_, ?_, ?_⟩
    · convert hpush_ne A' hA'ne
    · convert hpush_ne B' hB'ne
    · convert hpush_disj
    · convert hpush_union
  have hKconn : K.Connected := connected_of_indecomp K hKbr hKmin hKneV hKind
  have hK2conn : ∀ x : V', (K.induce {u | u ≠ x}).Connected :=
    two_connected_of_indecomp K hKbr hKmin hKind
  -- Obtain a cycle cover of K via H1, H2, or H3
  have hKcover : ∃ C : Multiset (Cycle K), Arxiv.«2607.06396».IsCycleCover K C ∧
      (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #K.edgeFinset := by
    by_cases hsup : ∃ S : SimpleGraph V', S ≤ K ∧ S.Connected ∧ ∀ v, Even (S.degree v)
    · exact h1 V' K hsup
    by_cases h2odd : (Finset.univ.filter (fun v => Odd (K.degree v))).card = 2
    · exact h2 V' K hKbr h2odd
    have heven_odd : Even (Finset.univ.filter (fun v => Odd (K.degree v))).card := by
      rw [← even_sum_iff_even_card_odd, K.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    have hpos_odd : 0 < (Finset.univ.filter (fun v => Odd (K.degree v))).card := by
      have hne0 : J.degree vodd ≠ 0 := by rcases hvodd' with ⟨k, hk⟩; omega
      refine Finset.card_pos.mpr ⟨⟨vodd, hne0⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hdeg_eq]
      exact hvodd'
    have h4odd : 4 ≤ (Finset.univ.filter (fun v => Odd (K.degree v))).card := by
      rcases heven_odd with ⟨m, hm⟩
      omega
    exact h3 V' K hKbr hKconn hKmin hK2conn hKind hsup h4odd
  -- Lift cover from K on V' back to J on V
  obtain ⟨CK, hCK, hCKlen⟩ := hKcover
  let emb : K ↪g J := SimpleGraph.Embedding.induce P
  let liftCycle : Cycle K → Cycle J := fun c =>
    ⟨c.base.1, c.walk.map emb.toHom, c.isCycle.map emb.injective⟩
  refine ⟨CK.map liftCycle, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
    have hab : J.Adj a b := mem_edgeFinset.mp he
    have haP : P a := by
      dsimp only [P]
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_pos.mpr ⟨b, (mem_neighborFinset J a b).mpr hab⟩).ne'
    have hbP : P b := by
      dsimp only [P]
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_pos.mpr ⟨a, (mem_neighborFinset J b a).mpr hab.symm⟩).ne'
    obtain ⟨c, hc, hce⟩ := hCK s(⟨a, haP⟩, ⟨b, hbP⟩) (mem_edgeFinset.mpr hab)
    refine ⟨liftCycle c, Multiset.mem_map_of_mem liftCycle hc, ?_⟩
    show s(a, b) ∈ (c.walk.map emb.toHom).edges
    rw [Walk.edges_map]
    exact List.mem_map_of_mem hce
  · have hmap : Arxiv.«2607.06396».totalLength (CK.map liftCycle) =
        Arxiv.«2607.06396».totalLength CK := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro c _
      exact Walk.length_map emb.toHom c.walk
    rw [hmap, ← hedge_card]
    exact hCKlen

end

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2
