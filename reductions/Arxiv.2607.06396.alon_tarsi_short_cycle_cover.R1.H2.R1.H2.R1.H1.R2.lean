import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Assemble covers of connected components. The even-degree and short-patch cases
follow from the parent lemmas. Four even edge sets give a second bounded certificate. -/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1 (veblen cover_of_two_even cover_of_near_two_even)

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma totalLength_finset_sum {ι : Type} (s : Finset ι) (C : ι → Multiset (Cycle G)) :
    totalLength (∑ k ∈ s, C k) = ∑ k ∈ s, totalLength (C k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [hk, ih]

omit [DecidableEq V] in
private lemma component_degree (K : G.ConnectedComponent) (v : K) :
    K.toSimpleGraph.degree v = G.degree v := by
  let f : K ↪ V := Function.Embedding.subtype (· ∈ K.supp)
  have hn : (K.toSimpleGraph.neighborFinset v).map f = G.neighborFinset v := by
    ext w
    rw [mem_map, mem_neighborFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_neighborFinset K.toSimpleGraph v u).mp hu
    · intro hw
      exact ⟨⟨w, K.mem_supp_of_adj_mem_supp v.property hw⟩, (mem_neighborFinset K.toSimpleGraph v _).mpr hw, rfl⟩
  simpa only [card_map, card_neighborFinset_eq_degree] using congrArg Finset.card hn

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma mem_component_of_reachable (K : G.ConnectedComponent) {u v : V}
    (hu : u ∈ K.supp) (h : G.Reachable u v) : v ∈ K.supp := by
  rw [ConnectedComponent.mem_supp_iff] at *
  exact (ConnectedComponent.sound h).symm.trans hu

omit [Fintype V] [DecidableRel G.Adj] in
private lemma component_bridgeless (K : G.ConnectedComponent) (hb : G.IsBridgeless) :
    K.toSimpleGraph.IsBridgeless := by
  intro e he hbridge
  obtain ⟨a, b⟩ := e
  have heG : s(a.val, b.val) ∈ G.edgeSet := he
  have hnot := hb _ heG
  rw [isBridge_iff_forall_cycle_notMem heG] at hnot
  push Not at hnot
  obtain ⟨x, p, hp, habp⟩ := hnot
  have hap := p.fst_mem_support_of_mem_edges habp
  have hx : x ∈ K.supp :=
    mem_component_of_reachable G K a.property (p.takeUntil _ hap).reachable.symm
  have hsupport : ∀ v ∈ p.support, v ∈ K.supp := fun v hv =>
    mem_component_of_reachable G K hx (p.takeUntil v hv).reachable
  let q := p.induce K.supp hsupport
  have hqmap : q.map (SimpleGraph.Embedding.induce K.supp).toHom = p :=
    Walk.map_induce p hsupport
  have hq : q.IsCycle := by
    apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce K.supp).toHom)
    rwa [hqmap]
  have hmem : s(a.val, b.val) ∈ (q.map (SimpleGraph.Embedding.induce K.supp).toHom).edges := by
    rwa [hqmap]
  rw [Walk.edges_map] at hmem
  obtain ⟨f, hf, hfa⟩ := List.mem_map.mp hmem
  have hfe : f = s(a, b) := by
    apply Sym2.map.injective Subtype.val_injective
    exact hfa
  apply hbridge.notMem_edges_of_isCycle hq
  change s(a, b) ∈ q.edges
  rwa [← hfe]

omit [DecidableEq V] in
private lemma degree_ne_one (hb : G.IsBridgeless) (v : V) : G.degree v ≠ 1 := by
  intro hd
  have hc : (G.neighborFinset v).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree, hd]
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  apply hb s(v, w) hw
  apply isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  have hn := p.not_nil_of_ne hw.ne
  have hsw : p.snd = w := Finset.card_le_one_iff.mp hc
    ((mem_neighborFinset G v p.snd).mpr (p.adj_snd hn)) ((mem_neighborFinset G v w).mpr hw)
  simpa only [hsw] using p.mk_start_snd_mem_edges hn

omit [DecidableEq V] in
private lemma degree_cases (hb : G.IsBridgeless) (hc : G.Connected) (hsub : ∀ v, G.degree v ≤ 3)
    (hodd : ∃ v, Odd (G.degree v)) :
    (∀ v, G.degree v = 3) ∨ (∃ v, G.degree v = 2) := by
  by_cases h : ∃ v, G.degree v = 2
  · exact Or.inr h
  refine Or.inl (fun v => ?_)
  obtain ⟨a, ha⟩ := hodd
  have hapos : 0 < G.degree a := by obtain ⟨k, hk⟩ := ha; omega
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp hapos
  let : Nontrivial V := ⟨⟨a, b, hab.ne⟩⟩
  have hp := hc.preconnected.degree_pos_of_nontrivial v
  have hn := degree_ne_one G hb v
  have hne : G.degree v ≠ 2 := fun hv => h ⟨v, hv⟩
  have hs := hsub v
  omega

/-- Component covers with the same ratio give a cover of the whole graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ K : G.ConnectedComponent,
      ∃ D : Multiset (Cycle K.toSimpleGraph), IsCycleCover K.toSimpleGraph D ∧
        5 * totalLength D ≤ 7 * K.toSimpleGraph.edgeFinset.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

/-- Four even edge sets with a small combined size suffice. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ F : Fin 4 → Finset (Sym2 V),
      (∀ i, F i ⊆ G.edgeFinset) ∧ (∀ i v, Even ((F i).filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ F i) ∧ 5 * (∑ i, (F i).card) ≤ 7 * G.edgeFinset.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

/-- Transfer from connected mixed graphs to connected cubic graphs.

A proposed construction uses three copies of a cubic graph. Remove one edge from each
copy, join the resulting ports in a ring, and subdivide one new edge. Collapsing the
outside of each copy projects a ring cover to three covers. The total length drops
by at least one, so the integer bound holds in at least one copy. -/
def H3 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v ≤ 3) →
    (∃ v, Odd (G.degree v)) → (∃ v, G.degree v = 2) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card) →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 3) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

/-- The remaining connected subcubic case with degrees two and three. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsBridgeless → (∀ v, G.degree v ≤ 3) →
    (∃ v, Odd (G.degree v)) → (∃ v, G.degree v = 2) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      (15 * totalLength D ≤ G.edgeFinset.card ∨
        (G.edgeFinset.card ≤ 2 * (S ∪ T).card ∧
          20 * (S ∪ T).card + 15 * totalLength D ≤ 21 * G.edgeFinset.card))) →
    (¬ ∃ F : Fin 4 → Finset (Sym2 V),
      (∀ i, F i ⊆ G.edgeFinset) ∧ (∀ i v, Even ((F i).filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ F i) ∧ 5 * (∑ i, (F i).card) ≤ 7 * G.edgeFinset.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 V _ _ G _ hb _ hsub _ _ _
  have mixed :
      ∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
        J.Connected → J.IsBridgeless → (∀ v, J.degree v ≤ 3) →
        (∃ v, Odd (J.degree v)) → (∃ v, J.degree v = 2) →
        ∃ C : Multiset (Cycle J), IsCycleCover J C ∧ 5 * totalLength C ≤ 7 * J.edgeFinset.card := by
    intro W _ _ J _ hcJ hbJ hsubJ hoJ hdegJ
    by_cases htwo : ∃ S T : Finset (Sym2 W), S ⊆ J.edgeFinset ∧ T ⊆ J.edgeFinset ∧
        S ∪ T = J.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
        (∀ v, Even (T.filter (v ∈ ·)).card)
    · obtain ⟨S, T, hS, hT, hU, hSe, hTe⟩ := htwo
      obtain ⟨C, hC, hlen⟩ := cover_of_two_even J S T hS hT hU hSe hTe
      exact ⟨C, hC, by omega⟩
    by_cases hpatch : ∃ (S T : Finset (Sym2 W)) (D : Multiset (Cycle J)),
        S ⊆ J.edgeFinset ∧ T ⊆ J.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
        (∀ v, Even (T.filter (v ∈ ·)).card) ∧
        (∀ e ∈ J.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
        (15 * totalLength D ≤ J.edgeFinset.card ∨
          (J.edgeFinset.card ≤ 2 * (S ∪ T).card ∧
            20 * (S ∪ T).card + 15 * totalLength D ≤ 21 * J.edgeFinset.card))
    · obtain ⟨S, T, D, hS, hT, hSe, hTe, hD, hsize⟩ := hpatch
      obtain ⟨C, hC, hlen⟩ := cover_of_near_two_even J S T hS hT hSe hTe D hD
      refine ⟨C, hC, ?_⟩
      have hU : (S ∪ T).card ≤ J.edgeFinset.card := card_le_card (union_subset hS hT)
      rcases hsize with hsize | ⟨_, hsize⟩ <;> omega
    by_cases hf : ∃ F : Fin 4 → Finset (Sym2 W),
        (∀ i, F i ⊆ J.edgeFinset) ∧ (∀ i v, Even ((F i).filter (v ∈ ·)).card) ∧
        (∀ e ∈ J.edgeFinset, ∃ i, e ∈ F i) ∧ 5 * (∑ i, (F i).card) ≤ 7 * J.edgeFinset.card
    · exact h2 W J hf
    exact h4 W J hcJ hbJ hsubJ hoJ hdegJ htwo hpatch hf
  obtain ⟨C, hC, hl⟩ := h1 V G (fun K => by
    let J := K.toSimpleGraph
    have hbJ : J.IsBridgeless := component_bridgeless G K hb
    have hcJ : J.Connected := K.connected_toSimpleGraph
    have hsubJ (v : K) : J.degree v ≤ 3 := by
      exact (component_degree G K v).trans_le (hsub v.val)
    by_cases hev : ∀ v, Even (J.degree v)
    · obtain ⟨D, hD, hlen⟩ := veblen J.edgeFinset.card J rfl hev
      refine ⟨D, hD, ?_⟩
      change 5 * totalLength D ≤ 7 * J.edgeFinset.card
      omega
    obtain ⟨v, hv⟩ : ∃ v, ¬ Even (J.degree v) := not_forall.mp hev
    have hoJ : ∃ v, Odd (J.degree v) := ⟨v, Nat.not_even_iff_odd.mp hv⟩
    rcases degree_cases J hbJ hcJ hsubJ hoJ with hcubic | hdeg
    · exact h3 mixed K J hcJ hbJ hcubic
    · exact mixed K J hcJ hbJ hsubJ hoJ hdeg)
  exact ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr hl⟩

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2
