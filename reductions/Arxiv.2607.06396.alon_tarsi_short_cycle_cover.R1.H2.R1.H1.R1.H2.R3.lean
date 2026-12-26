import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
# Alon-Tarsi, subcubic graphs with degree-two vertices: connected components and small cubic core

This reduction decomposes any bridgeless simple subcubic graph into its connected components by
strong induction on the number of edges, proving that every nontrivial connected component has
minimum degree at least 2 (hence every degree is 2 or 3) and an even number of degree-3 vertices.
Components with a 4-flow, a short near-4-flow, or a Petersen pullback are closed directly.
What remains is factored into three hypotheses:

* `H1` (classical, provable): every bridgeless simple subcubic graph with at most 8 vertices of
  degree 3 admits a nowhere-zero 4-flow (union of two even edge sets).
* `H2` (classical, provable): every connected bridgeless simple subcubic graph with all degrees
  in `{2, 3}`, exactly 10 vertices of degree 3, and no 4-flow admits a Petersen pullback (since
  its suppressed cubic multigraph is the Petersen graph).
* `H3` (open core): every connected bridgeless simple subcubic graph with all degrees in `{2, 3}`,
  at least 12 vertices of degree 3, no 4-flow, no short near-4-flow, and no Petersen pullback has
  a cycle cover of total length at most `7/5 |E|`.
-/

open Finset SimpleGraph

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3

/-- Classical: every bridgeless simple subcubic graph with at most 8 vertices of degree 3
admits a nowhere-zero 4-flow (its edges are the union of two even edge sets). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → (∀ v, G.degree v ≤ 3) →
    (Finset.univ.filter (fun v => G.degree v = 3)).card ≤ 8 →
      ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
        (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)

/-- Classical: every connected bridgeless simple subcubic graph with all degrees in `{2, 3}`,
exactly 10 vertices of degree 3, and no 4-flow admits a Petersen pullback. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (Finset.univ.filter (fun v => G.degree v = 3)).card = 10 →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
      ∃ φ : Sym2 V → Fin 15, ∀ K : Finset (Fin 15),
        (∀ w, Even (K ∩
          (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
             {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] :
            Fin 10 → Finset (Fin 15)) w).card) →
        ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card

/-- Open core: connected bridgeless subcubic graphs with all degrees in `{2, 3}`, at least 12
vertices of degree 3, no 4-flow, no short near-4-flow, and no Petersen pullback. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    12 ≤ (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ G.edgeFinset.card) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ K : Finset (Fin 15),
      (∀ w, Even (K ∩
        (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
           {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] :
          Fin 10 → Finset (Fin 15)) w).card) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- Jaeger-style averaging along a Petersen pullback gives a cycle cover of length at most
`7/5 |E|`. -/
lemma pullback_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (pcov : Fin 10 → Fin 4 → Finset (Fin 15))
    (pcov_cover : ∀ j x, ∃ i, x ∈ pcov j i)
    (pcov_uniform : ∀ x, ∑ j : Fin 10, (Finset.univ.filter (fun i => x ∈ pcov j i)).card = 14)
    (φ : Sym2 V → Fin 15)
    (hev : ∀ j i v, Even ((G.edgeFinset.filter (fun e => φ e ∈ pcov j i)).filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      5 * Arxiv.«2607.06396».totalLength C ≤ 7 * G.edgeFinset.card := by
  classical
  set n : Fin 15 → ℕ := fun x => (G.edgeFinset.filter (fun e => φ e = x)).card with hn
  set F : Fin 10 → Fin 4 → Finset (Sym2 V) :=
    fun j i => G.edgeFinset.filter (fun e => φ e ∈ pcov j i) with hF
  have hFsub : ∀ j i, F j i ⊆ G.edgeFinset := fun j i => filter_subset _ _
  have hFev : ∀ j i v, Even ((F j i).filter (v ∈ ·)).card := fun j i => hev j i
  have hFcard : ∀ j i, (F j i).card = ∑ x, if x ∈ pcov j i then n x else 0 := by
    intro j i
    rw [card_eq_sum_card_fiberwise (s := F j i) (f := φ) (t := pcov j i)
      (fun e he => by simpa using (mem_filter.mp he).2),
      ← sum_filter, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro x hx
    simp only [hn, hF]
    congr 1
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b ▸ hx⟩, b⟩
  have hcovj : ∀ j, ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      Arxiv.«2607.06396».totalLength C ≤ ∑ i, (F j i).card := by
    intro j
    obtain ⟨C0, c0, l0⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.even_set_cover
        G (F j 0) (hFsub j 0) (hFev j 0)
    obtain ⟨C1, c1, l1⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.even_set_cover
        G (F j 1) (hFsub j 1) (hFev j 1)
    obtain ⟨C2, c2, l2⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.even_set_cover
        G (F j 2) (hFsub j 2) (hFev j 2)
    obtain ⟨C3, c3, l3⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.even_set_cover
        G (F j 3) (hFsub j 3) (hFev j 3)
    refine ⟨C0 + C1 + C2 + C3, ?_, ?_⟩
    · intro e he
      obtain ⟨i, hi⟩ := pcov_cover j (φ e)
      have hei : e ∈ F j i := mem_filter.mpr ⟨he, hi⟩
      fin_cases i
      · obtain ⟨c, hc, hce⟩ := c0 e hei; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := c1 e hei; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := c2 e hei; exact ⟨c, by simp [hc], hce⟩
      · obtain ⟨c, hc, hce⟩ := c3 e hei; exact ⟨c, by simp [hc], hce⟩
    · simp only [Arxiv.«2607.06396».totalLength_add, Fin.sum_univ_four]
      omega
  have hx : ∀ x, ∑ j : Fin 10, ∑ i : Fin 4,
      (if x ∈ pcov j i then n x else 0) = n x * 14 := by
    intro x
    rw [← pcov_uniform x, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [card_filter, mul_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hE : ∑ x, n x = G.edgeFinset.card :=
    (card_eq_sum_card_fiberwise (s := G.edgeFinset) (f := φ) (t := univ)
      (fun _ _ => by simp)).symm
  have hsum : ∑ j, ∑ i, (F j i).card = 14 * G.edgeFinset.card := by
    simp only [hFcard]
    rw [sum_congr rfl (fun j _ => sum_comm), sum_comm]
    simp only [hx]
    rw [← sum_mul, hE, mul_comm]
  choose C hC hL using hcovj
  by_contra hno
  push Not at hno
  have hlt : ∀ j ∈ (univ : Finset (Fin 10)), 7 * G.edgeFinset.card < 5 * ∑ i, (F j i).card :=
    fun j _ => lt_of_lt_of_le (hno (C j) (hC j)) (Nat.mul_le_mul_left 5 (hL j))
  have hlt_sum := sum_lt_sum_of_nonempty univ_nonempty hlt
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, hsum] at hlt_sum
  omega

/-- A vertex of degree 1 in a finite graph is incident to a bridge. -/
lemma degree_ne_one_of_isBridgeless {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hb : G.IsBridgeless) (v : V) : G.degree v ≠ 1 := by
  intro hdeg
  rw [← card_neighborFinset_eq_degree, card_eq_one] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have hvw : G.Adj v w := by
    have : w ∈ G.neighborFinset v := by rw [hw]; simp
    exact (mem_neighborFinset G v w).mp this
  have hnb := hb s(v, w) hvw
  rw [isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  cases p with
  | nil => exact hvw.ne rfl
  | @cons _ u _ huv _ =>
    rw [deleteEdges_adj] at huv
    have hu : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.1
    rw [hw, mem_singleton] at hu
    subst hu
    exact huv.2 (by simp)

/-- Lifting a walk inside a closed union of connected components to the induced subgraph. -/
lemma reachable_induce_of_closed {V : Type} (G : SimpleGraph V) (P : V → Prop)
    (hclosed : ∀ u v, G.Adj u v → (P u ↔ P v)) {x y : {v : V // P v}}
    (h : G.Reachable x.1 y.1) : (G.induce {v | P v}).Reachable x y := by
  obtain ⟨p⟩ := h
  have hwalk : ∀ {a b : V} (_ : G.Walk a b) (ha : P a) (hb : P b),
      (G.induce {v | P v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact Reachable.refl _
    | @cons u v w huv _ ih =>
      intro hu hw
      have hv : P v := (hclosed u v huv).mp hu
      have hadj : (G.induce {v | P v}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
      exact hadj.reachable.trans (ih hv hw)
  exact hwalk p x.2 y.2

/-- Induced subgraph on a union of connected components preserves bridgelessness. -/
lemma isBridgeless_induce_of_closed {V : Type} (G : SimpleGraph V) (P : V → Prop)
    (hclosed : ∀ u v, G.Adj u v → (P u ↔ P v)) (hb : G.IsBridgeless) :
    (G.induce {v | P v}).IsBridgeless := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
  rw [mem_edgeSet] at he
  rw [isBridge_iff, not_not]
  have hnb := hb s(x.1, y.1) he
  rw [isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  have hwalk : ∀ {a b : V} (q : (G.deleteEdges {s(x.1, y.1)}).Walk a b) (ha : P a) (hb' : P b),
      ((G.induce {v | P v}).deleteEdges {s(x, y)}).Reachable ⟨a, ha⟩ ⟨b, hb'⟩ := by
    intro a b q
    induction q with
    | nil => intro ha hb'; exact Reachable.refl _
    | @cons u v w huv _ ih =>
      intro hu hw
      rw [deleteEdges_adj] at huv
      have hv : P v := (hclosed u v huv.1).mp hu
      have hne : s((⟨u, hu⟩ : {z | P z}), ⟨v, hv⟩) ≠ s(x, y) := by
        intro hEq
        apply huv.2
        have hmap := congrArg (Sym2.map Subtype.val) hEq
        simpa using hmap
      have hadj : ((G.induce {z | P z}).deleteEdges {s(x, y)}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        rw [deleteEdges_adj]
        exact ⟨huv.1, by simpa using hne⟩
      exact hadj.reachable.trans (ih hv hw)
  exact hwalk p x.2 y.2

/-- Degree in an induced subgraph on a closed union of connected components equals degree in `G`. -/
lemma degree_induce_of_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P]
    (hclosed : ∀ u v, G.Adj u v → (P u ↔ P v)) (x : {v : V // P v}) :
    (G.induce {v | P v}).degree x = G.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply card_bij (fun y _ => y.1)
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hPw : P w := (hclosed x.1 w hw).mp x.2
    exact ⟨⟨w, hPw⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩

/-- Edge count splits additively across a partition into closed unions of components. -/
lemma edgeFinset_card_split {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P]
    (hclosed : ∀ u v, G.Adj u v → (P u ↔ P v)) :
    (G.induce {v | P v}).edgeFinset.card + (G.induce {v | ¬ P v}).edgeFinset.card =
      G.edgeFinset.card := by
  classical
  set A := (G.induce {v | P v}).edgeFinset.image (Sym2.map Subtype.val) with hA
  set B := (G.induce {v | ¬ P v}).edgeFinset.image (Sym2.map Subtype.val) with hB
  have hAcard : A.card = (G.induce {v | P v}).edgeFinset.card := by
    rw [hA, card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hBcard : B.card = (G.induce {v | ¬ P v}).edgeFinset.card := by
    rw [hB, card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rw [hA, mem_image] at heA
    rw [hB, mem_image] at heB
    obtain ⟨e1, _, rfl⟩ := heA
    obtain ⟨e2, _, hEq⟩ := heB
    induction e1 using Sym2.ind with
    | _ x1 y1 =>
    induction e2 using Sym2.ind with
    | _ x2 y2 =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact x2.2 (h1 ▸ x1.2)
    · exact x2.2 (h1 ▸ y1.2)
  have hunion : A ∪ B = G.edgeFinset := by
    ext e
    simp only [mem_union, hA, hB, mem_image, mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
    constructor
    · rintro (⟨e', he', hEq⟩ | ⟨e', he', hEq⟩)
      · induction e' using Sym2.ind with
        | _ x y =>
        simp only [Sym2.map_mk] at hEq
        rw [← hEq]; exact he'
      · induction e' using Sym2.ind with
        | _ x y =>
        simp only [Sym2.map_mk] at hEq
        rw [← hEq]; exact he'
    · intro huv
      by_cases hu : P u
      · have hv : P v := (hclosed u v huv).mp hu
        exact Or.inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, by simp⟩
      · have hv : ¬ P v := fun h => hu ((hclosed u v huv).mpr h)
        exact Or.inr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, by simp⟩
  rw [← hAcard, ← hBcard, ← card_union_of_disjoint hdisj, hunion]

/-- In a graph where every vertex has degree 2 or 3, the number of degree-3 vertices is even. -/
lemma even_card_deg_three {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h23 : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    Even (Finset.univ.filter (fun v => G.degree v = 3)).card := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v =
      2 * Fintype.card V + (Finset.univ.filter (fun v => G.degree v = 3)).card := by
    have h1 : ∀ v : V, G.degree v = 2 + if G.degree v = 3 then 1 else 0 := by
      intro v
      rcases h23 v with h | h <;> simp [h]
    calc ∑ v : V, G.degree v
        = ∑ v : V, (2 + if G.degree v = 3 then 1 else 0) := sum_congr rfl (fun v _ => h1 v)
      _ = ∑ _v : V, 2 + ∑ v : V, (if G.degree v = 3 then 1 else 0) := sum_add_distrib
      _ = 2 * Fintype.card V + (Finset.univ.filter (fun v => G.degree v = 3)).card := by
          rw [sum_const, card_univ, smul_eq_mul, mul_comm, Finset.card_filter]
  rw [Nat.even_iff]
  omega

/-- Strong induction on edge count: `H1`, `H2`, `H3` imply the `7/5` cycle cover bound for every
bridgeless simple subcubic graph. -/
lemma cover_all_subcubic (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = n → G.IsBridgeless → (∀ v, G.degree v ≤ 3) →
        ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
          5 * Arxiv.«2607.06396».totalLength C ≤ 7 * G.edgeFinset.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hb hsub
  classical
  by_cases hE : G.edgeFinset = ∅
  · refine ⟨0, (Arxiv.«2607.06396».isCycleCover_zero_iff G).mpr hE, ?_⟩
    simp [hE]
  obtain ⟨e0, he0⟩ := nonempty_iff_ne_empty.mpr hE
  induction e0 using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he0
  let P : V → Prop := fun v => G.Reachable a v
  have hclosed : ∀ u v, G.Adj u v → (P u ↔ P v) := by
    intro u v huv
    exact ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
  have hclosed' : ∀ u v, G.Adj u v → (¬ P u ↔ ¬ P v) := by
    intro u v huv
    exact not_congr (hclosed u v huv)
  set G1 := G.induce {v | P v} with hG1
  set G2 := G.induce {v | ¬ P v} with hG2
  have hb1 : G1.IsBridgeless := isBridgeless_induce_of_closed G P hclosed hb
  have hb2 : G2.IsBridgeless := isBridgeless_induce_of_closed G (fun v => ¬ P v) hclosed' hb
  have hsub1 : ∀ x, G1.degree x ≤ 3 := fun x => by
    rw [degree_induce_of_closed G P hclosed x]; exact hsub x.1
  have hsub2 : ∀ x, G2.degree x ≤ 3 := fun x => by
    rw [degree_induce_of_closed G (fun v => ¬ P v) hclosed' x]; exact hsub x.1
  have hconn1 : G1.Connected :=
    (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      ⟨⟨a, Reachable.refl a⟩, fun y => reachable_induce_of_closed G P hclosed y.2⟩
  have hPa : P a := Reachable.refl a
  have hPb : P b := hab.reachable
  have hE1pos : 0 < G1.edgeFinset.card := by
    apply card_pos.mpr
    exact ⟨s(⟨a, hPa⟩, ⟨b, hPb⟩), mem_edgeFinset.mpr hab⟩
  have hsplit := edgeFinset_card_split G P hclosed
  change G1.edgeFinset.card + G2.edgeFinset.card = G.edgeFinset.card at hsplit
  have h2lt : G2.edgeFinset.card < n := by omega
  obtain ⟨C2, hC2, hl2⟩ := ih G2.edgeFinset.card h2lt {v : V // ¬ P v} G2 rfl hb2 hsub2
  have h23 : ∀ x, G1.degree x = 2 ∨ G1.degree x = 3 := by
    intro x
    have hle := hsub1 x
    have hne1 := degree_ne_one_of_isBridgeless G1 hb1 x
    have hne0 : G1.degree x ≠ 0 := by
      intro h0
      have hne_ab : (⟨a, hPa⟩ : {v : V // P v}) ≠ ⟨b, hPb⟩ := by
        intro hEq; exact hab.ne (congrArg Subtype.val hEq)
      have hex : ∃ y, y ≠ x := by
        by_cases hxa : x = ⟨a, hPa⟩
        · exact ⟨⟨b, hPb⟩, fun h => hne_ab (h.trans hxa).symm⟩
        · exact ⟨⟨a, hPa⟩, fun h => hxa h.symm⟩
      obtain ⟨y, hy⟩ := hex
      obtain ⟨w⟩ := hconn1 x y
      cases w with
      | nil => exact hy rfl
      | @cons _ z _ hxz _ =>
        have hpos : 0 < G1.degree x := by
          rw [← card_neighborFinset_eq_degree]
          exact card_pos.mpr ⟨z, (mem_neighborFinset G1 x z).mpr hxz⟩
        omega
    omega
  have hcov1 : ∃ C1 : Multiset (Cycle G1), Arxiv.«2607.06396».IsCycleCover G1 C1 ∧
      5 * Arxiv.«2607.06396».totalLength C1 ≤ 7 * G1.edgeFinset.card := by
    by_cases h4 : ∃ S T : Finset (Sym2 {v : V // P v}), S ⊆ G1.edgeFinset ∧ T ⊆ G1.edgeFinset ∧
        S ∪ T = G1.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
        (∀ v, Even (T.filter (v ∈ ·)).card)
    · obtain ⟨S, T, hS, hT, hU, hSe, hTe⟩ := h4
      obtain ⟨C1, hC1, hl1⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.cover_of_two_even
          G1 S T hS hT hU hSe hTe
      exact ⟨C1, hC1, by omega⟩
    by_cases hw : ∃ (S T : Finset (Sym2 {v : V // P v})) (D : Multiset (Cycle G1)),
        S ⊆ G1.edgeFinset ∧ T ⊆ G1.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
        (∀ v, Even (T.filter (v ∈ ·)).card) ∧
        (∀ e ∈ G1.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
        15 * Arxiv.«2607.06396».totalLength D ≤ G1.edgeFinset.card
    · obtain ⟨S, T, D, hS, hT, hSe, hTe, hD, hlD⟩ := hw
      obtain ⟨C1, hC1, hl1⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.cover_of_near_two_even
          G1 S T hS hT hSe hTe D hD
      have hU : (S ∪ T).card ≤ G1.edgeFinset.card := card_le_card (union_subset hS hT)
      exact ⟨C1, hC1, by omega⟩
    by_cases hp : ∃ φ : Sym2 {v : V // P v} → Fin 15, ∀ K : Finset (Fin 15),
        (∀ w, Even (K ∩
          (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
             {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] :
            Fin 10 → Finset (Fin 15)) w).card) →
        ∀ v, Even ((G1.edgeFinset.filter (fun e => φ e ∈ K)).filter (v ∈ ·)).card
    · obtain ⟨φ, hφ⟩ := hp
      have hpe : ∀ j i w, Even ((![![{0, 1, 5, 7, 10}, {1, 2, 6, 8, 11}, {2, 3, 7, 9, 12}, {4, 5, 9, 11, 13, 14}],
          ![{0, 1, 5, 7, 10}, {1, 2, 6, 8, 11}, {3, 8, 9, 10, 12, 13}, {0, 4, 6, 9, 14}],
          ![{0, 1, 5, 7, 10}, {0, 3, 4, 6, 8, 11}, {2, 3, 7, 9, 12}, {10, 11, 12, 13, 14}],
          ![{0, 1, 5, 7, 10}, {3, 4, 5, 8, 13}, {1, 2, 3, 6, 9, 14}, {10, 11, 12, 13, 14}],
          ![{0, 1, 5, 7, 10}, {3, 4, 5, 8, 13}, {0, 4, 6, 9, 14}, {2, 7, 8, 11, 12, 14}],
          ![{2, 3, 4, 5, 7, 10}, {1, 2, 6, 8, 11}, {0, 4, 6, 9, 14}, {10, 11, 12, 13, 14}],
          ![{1, 2, 6, 8, 11}, {2, 3, 7, 9, 12}, {3, 4, 5, 8, 13}, {0, 5, 6, 10, 12, 14}],
          ![{1, 2, 6, 8, 11}, {0, 1, 4, 7, 9, 12}, {3, 4, 5, 8, 13}, {10, 11, 12, 13, 14}],
          ![{2, 3, 7, 9, 12}, {0, 1, 2, 5, 8, 13}, {0, 4, 6, 9, 14}, {10, 11, 12, 13, 14}],
          ![{2, 3, 7, 9, 12}, {3, 4, 5, 8, 13}, {1, 6, 7, 10, 11, 13}, {0, 4, 6, 9, 14}]] :
          Fin 10 → Fin 4 → Finset (Fin 15)) j i ∩
          (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
             {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] :
          Fin 10 → Finset (Fin 15)) w).card := by decide +kernel
      exact pullback_cover G1
        (![![{0, 1, 5, 7, 10}, {1, 2, 6, 8, 11}, {2, 3, 7, 9, 12}, {4, 5, 9, 11, 13, 14}],
           ![{0, 1, 5, 7, 10}, {1, 2, 6, 8, 11}, {3, 8, 9, 10, 12, 13}, {0, 4, 6, 9, 14}],
           ![{0, 1, 5, 7, 10}, {0, 3, 4, 6, 8, 11}, {2, 3, 7, 9, 12}, {10, 11, 12, 13, 14}],
           ![{0, 1, 5, 7, 10}, {3, 4, 5, 8, 13}, {1, 2, 3, 6, 9, 14}, {10, 11, 12, 13, 14}],
           ![{0, 1, 5, 7, 10}, {3, 4, 5, 8, 13}, {0, 4, 6, 9, 14}, {2, 7, 8, 11, 12, 14}],
           ![{2, 3, 4, 5, 7, 10}, {1, 2, 6, 8, 11}, {0, 4, 6, 9, 14}, {10, 11, 12, 13, 14}],
           ![{1, 2, 6, 8, 11}, {2, 3, 7, 9, 12}, {3, 4, 5, 8, 13}, {0, 5, 6, 10, 12, 14}],
           ![{1, 2, 6, 8, 11}, {0, 1, 4, 7, 9, 12}, {3, 4, 5, 8, 13}, {10, 11, 12, 13, 14}],
           ![{2, 3, 7, 9, 12}, {0, 1, 2, 5, 8, 13}, {0, 4, 6, 9, 14}, {10, 11, 12, 13, 14}],
           ![{2, 3, 7, 9, 12}, {3, 4, 5, 8, 13}, {1, 6, 7, 10, 11, 13}, {0, 4, 6, 9, 14}]] :
          Fin 10 → Fin 4 → Finset (Fin 15))
        (by decide +kernel) (by decide +kernel) φ (fun j i v => hφ _ (hpe j i) v)
    have hgt8 : ¬ (Finset.univ.filter (fun v => G1.degree v = 3)).card ≤ 8 := fun hle =>
      h4 (h1 {v : V // P v} G1 hb1 hsub1 hle)
    have hev3 := even_card_deg_three G1 h23
    by_cases h10 : (Finset.univ.filter (fun v => G1.degree v = 3)).card = 10
    · exfalso
      exact hp (h2 {v : V // P v} G1 hconn1 hb1 h23 h10 h4)
    · have h12 : 12 ≤ (Finset.univ.filter (fun v => G1.degree v = 3)).card := by
        obtain ⟨k, hk⟩ := hev3
        omega
      obtain ⟨C1, hC1, hl1⟩ := h3 {v : V // P v} G1 hconn1 hb1 h23 h12 h4 hw hp
      exact ⟨C1, hC1, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G1 C1).mp hl1⟩
  obtain ⟨C1, hC1, hl1⟩ := hcov1
  let emb1 : G1 ↪g G := Embedding.induce {v | P v}
  let emb2 : G2 ↪g G := Embedding.induce {v | ¬ P v}
  let f1 : Cycle G1 → Cycle G := fun c => ⟨emb1 c.base, c.walk.map emb1.toHom, c.isCycle.map emb1.injective⟩
  let f2 : Cycle G2 → Cycle G := fun c => ⟨emb2 c.base, c.walk.map emb2.toHom, c.isCycle.map emb2.injective⟩
  have hlen1 : Arxiv.«2607.06396».totalLength (C1.map f1) = Arxiv.«2607.06396».totalLength C1 := by
    simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro c _; exact Walk.length_map emb1.toHom c.walk
  have hlen2 : Arxiv.«2607.06396».totalLength (C2.map f2) = Arxiv.«2607.06396».totalLength C2 := by
    simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro c _; exact Walk.length_map emb2.toHom c.walk
  refine ⟨C1.map f1 + C2.map f2, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    by_cases hu : P u
    · have hv : P v := (hclosed u v huv).mp hu
      obtain ⟨c, hc, hce⟩ := hC1 s(⟨u, hu⟩, ⟨v, hv⟩) (mem_edgeFinset.mpr huv)
      refine ⟨f1 c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem f1 hc)), ?_⟩
      show s(u, v) ∈ (c.walk.map emb1.toHom).edges
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hce, rfl⟩
    · have hv : ¬ P v := fun h => hu ((hclosed u v huv).mpr h)
      obtain ⟨c, hc, hce⟩ := hC2 s(⟨u, hu⟩, ⟨v, hv⟩) (mem_edgeFinset.mpr huv)
      refine ⟨f2 c, Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem f2 hc)), ?_⟩
      show s(u, v) ∈ (c.walk.map emb2.toHom).edges
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hce, rfl⟩
  · rw [Arxiv.«2607.06396».totalLength_add, hlen1, hlen2]
    omega

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ hb _ hsub _ _ _
  obtain ⟨C, hC, hl⟩ := cover_all_subcubic h1 h2 h3 G.edgeFinset.card V G rfl hb hsub
  exact ⟨C, hC, (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G C).mpr hl⟩

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3
