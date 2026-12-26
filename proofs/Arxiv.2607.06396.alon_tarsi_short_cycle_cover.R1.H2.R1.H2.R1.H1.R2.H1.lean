import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2 (totalLength_finset_sum)

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2_H1

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def compEdges (K : G.ConnectedComponent) : Finset (Sym2 V) :=
  G.edgeFinset ∩ K.supp.toFinset.sym2

private lemma compEdges_eq_map (K : G.ConnectedComponent) :
    compEdges G K =
      K.toSimpleGraph.edgeFinset.map (Function.Embedding.subtype (· ∈ K.supp)).sym2Map := by
  ext e
  rw [compEdges, mem_inter, mem_map]
  constructor
  · rintro ⟨he, hk⟩
    obtain ⟨a, b⟩ := e
    obtain ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp hk
    let a' : K := ⟨a, by
      change a ∈ K.supp
      simpa only [Set.mem_toFinset] using ha⟩
    let b' : K := ⟨b, by
      change b ∈ K.supp
      simpa only [Set.mem_toFinset] using hb⟩
    have hab : G.Adj a b := mem_edgeFinset.mp he
    exact ⟨s(a', b'), mem_edgeFinset.mpr hab, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨a, b⟩ := f
    have hab : G.Adj a.val b.val := mem_edgeFinset.mp hf
    exact ⟨mem_edgeFinset.mpr hab, Finset.mk_mem_sym2_iff.mpr
      ⟨Set.mem_toFinset.mpr a.property, Set.mem_toFinset.mpr b.property⟩⟩

private lemma compEdges_disjoint :
    Pairwise (fun K L : G.ConnectedComponent => Disjoint (compEdges G K) (compEdges G L)) := by
  intro K L hKL
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨a, b⟩ := e
  have haK : a ∈ K.supp := by
    have hh := (Finset.mem_inter.mp he).2
    exact (Finset.mk_mem_sym2_iff.mp hh).1 |> Set.mem_toFinset.mp
  have haL : a ∈ L.supp := by
    have hh := (Finset.mem_inter.mp hf).2
    exact (Finset.mk_mem_sym2_iff.mp hh).1 |> Set.mem_toFinset.mp
  exact hKL (ConnectedComponent.eq_of_common_vertex haK haL)

private lemma compEdges_union [Fintype G.ConnectedComponent] :
    (Finset.univ.biUnion (compEdges G)) = G.edgeFinset := by
  ext e
  constructor
  · intro he
    obtain ⟨K, _, he⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp he).1
  · intro he
    obtain ⟨a, b⟩ := e
    have hab : G.Adj a b := mem_edgeFinset.mp he
    let K := G.connectedComponentMk a
    have ha : a ∈ K.supp := ConnectedComponent.connectedComponentMk_mem
    have hb : b ∈ K.supp := K.mem_supp_of_adj_mem_supp ha hab
    exact Finset.mem_biUnion.mpr
      ⟨K, Finset.mem_univ _, Finset.mem_inter.mpr
        ⟨he, Finset.mk_mem_sym2_iff.mpr ⟨Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩⟩⟩

def liftCycle (K : G.ConnectedComponent) (c : Cycle K.toSimpleGraph) : Cycle G :=
  ⟨K.toSimpleGraph_hom c.base, c.walk.map K.toSimpleGraph_hom,
    c.isCycle.map Subtype.val_injective⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma length_lift (K : G.ConnectedComponent) (D : Multiset (Cycle K.toSimpleGraph)) :
    totalLength (D.map (liftCycle G K)) = totalLength D := by
  simp only [totalLength, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro c _
  exact Walk.length_map _ c.walk

theorem assemble (h : ∀ K : G.ConnectedComponent,
    ∃ D : Multiset (Cycle K.toSimpleGraph), IsCycleCover K.toSimpleGraph D ∧
      5 * totalLength D ≤ 7 * K.toSimpleGraph.edgeFinset.card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  choose D hD hlen using h
  let C : G.ConnectedComponent → Multiset (Cycle G) := fun K => (D K).map (liftCycle G K)
  refine ⟨∑ K, C K, ?_, ?_⟩
  · intro e he
    have he' : e ∈ Finset.univ.biUnion (compEdges G) := by
      rw [compEdges_union]
      exact he
    obtain ⟨K, _, hk⟩ := Finset.mem_biUnion.mp he'
    rw [compEdges_eq_map] at hk
    obtain ⟨f, hf, hfe⟩ := Finset.mem_map.mp hk
    obtain ⟨c, hc, hfc⟩ := hD K f hf
    refine ⟨liftCycle G K c, Multiset.mem_sum.mpr ⟨K, mem_univ _, Multiset.mem_map_of_mem _ hc⟩, ?_⟩
    change e ∈ (c.walk.map K.toSimpleGraph_hom).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨f, hfc, hfe⟩
  · have hcard : (∑ K : G.ConnectedComponent, K.toSimpleGraph.edgeFinset.card) = G.edgeFinset.card := by
      rw [← compEdges_union G, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro K _
        rw [compEdges_eq_map, Finset.card_map]
      · intro K _ L _ hne
        exact compEdges_disjoint G hne
    calc
      5 * totalLength (∑ K, C K) = ∑ K, 5 * totalLength (C K) := by
        rw [totalLength_finset_sum, Finset.mul_sum]
      _ ≤ ∑ K, 7 * K.toSimpleGraph.edgeFinset.card :=
        Finset.sum_le_sum (fun K _ => by simpa [C, length_lift] using hlen K)
      _ = 7 * G.edgeFinset.card := by rw [← Finset.mul_sum, hcard]

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2_H1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro V _ _ G _ h
  exact OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2_H1.assemble G h
