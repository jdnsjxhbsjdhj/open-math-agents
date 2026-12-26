import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! The three copies share a cyclic set of connections. Collapsing the exterior of
one copy recovers its marked edge. Every connection contributes to at most one
projected cover. One edge at the subdivision contributes to none of
the projected covers, which gives the strict length saving. -/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1 (trail_cover)

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2_H3

namespace CycleProjection

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} [DecidableEq V]
variable (f : W → V)
variable (hf : ∀ ⦃a b⦄, H.Adj a b → f a = f b ∨ G.Adj (f a) (f b))

def squeeze : ∀ {u v}, H.Walk u v → G.Walk (f u) (f v)
  | _, _, .nil => .nil
  | u, _, .cons (v := x) h p =>
      if he : f u = f x then (squeeze p).copy he.symm rfl
      else .cons ((hf h).resolve_left he) (squeeze p)

lemma edges_squeeze {u v : W} (p : H.Walk u v) :
    (squeeze f hf p).edges =
      (p.edges.filter (fun e => decide (¬ (e.map f).IsDiag))).map (Sym2.map f) := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    by_cases he : f a = f b <;>
      simp [squeeze, he, ih, Sym2.mk_isDiag_iff]

lemma squeeze_isTrail {u v : W} {p : H.Walk u v} (hp : p.IsTrail)
    (hinj : ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet,
      ¬ (e₁.map f).IsDiag → e₁.map f = e₂.map f → e₁ = e₂) :
    (squeeze f hf p).IsTrail := by
  rw [Walk.isTrail_def, edges_squeeze]
  apply List.Nodup.map_on _ (hp.edges_nodup.filter _)
  intro a ha b hb hab
  obtain ⟨ha, hdiag⟩ := List.mem_filter.mp ha
  have hb := List.mem_of_mem_filter hb
  exact hinj a (p.edges_subset_edgeSet ha) b (p.edges_subset_edgeSet hb) (by simpa using hdiag) hab

lemma squeeze_mem {u v : W} (p : H.Walk u v) {e : Sym2 W} (he : e ∈ p.edges)
    (hnd : ¬ (e.map f).IsDiag) :
    e.map f ∈ (squeeze f hf p).edges := by
  rw [edges_squeeze]
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨he, by simpa using hnd⟩


open scoped Classical

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (J : SimpleGraph W) [DecidableRel J.Adj]
variable (f : Fin 3 → W → V)
variable (hadj : ∀ i, ∀ ⦃a b⦄, J.Adj a b → f i a = f i b ∨ G.Adj (f i a) (f i b))

noncomputable def kept (i : Fin 3) (e : Sym2 W) : ℕ := if (e.map (f i)).IsDiag then 0 else 1

lemma length_squeeze_cons {u v w : W} (i : Fin 3) (h : J.Adj u v) (p : J.Walk v w) :
    (squeeze (f i) (hadj i) (.cons h p)).length =
      (squeeze (f i) (hadj i) p).length + kept f i s(u, v) := by
  by_cases he : f i u = f i v <;> simp [squeeze, kept, he, Sym2.mk_isDiag_iff]

lemma sum_length_squeeze (last : Sym2 W)
    (hkeep : ∀ e ∈ J.edgeSet, (∑ i, kept f i e) + (if e = last then 1 else 0) ≤ 1)
    {u v : W} (p : J.Walk u v) :
    (∑ i, (squeeze (f i) (hadj i) p).length) + p.edges.count last ≤ p.length := by
  induction p with
  | nil => simp [squeeze]
  | @cons a b c h p ih =>
    simp_rw [length_squeeze_cons]
    rw [Finset.sum_add_distrib, Walk.length_cons, Walk.edges_cons]
    have hh := hkeep s(a, b) (show s(a, b) ∈ J.edgeSet from h)
    by_cases he : s(a, b) = last
    · rw [he, if_pos rfl] at hh
      rw [he, List.count_cons_self]
      omega
    · rw [if_neg he] at hh
      rw [List.count_cons_of_ne he]
      omega

include hadj in
lemma projection_cost (last : Sym2 W)
    (hkeep : ∀ e ∈ J.edgeSet, (∑ i, kept f i e) + (if e = last then 1 else 0) ≤ 1)
    (hinj : ∀ i, ∀ e₁ ∈ J.edgeSet, ∀ e₂ ∈ J.edgeSet,
      ¬ (e₁.map (f i)).IsDiag → e₁.map (f i) = e₂.map (f i) → e₁ = e₂)
    (D : Multiset (Cycle J)) :
    ∃ C : Fin 3 → Multiset (Cycle G),
      (∀ i d, d ∈ D → ∀ e ∈ d.edges, ¬ (e.map (f i)).IsDiag →
        ∃ c ∈ C i, e.map (f i) ∈ c.edges) ∧
      (∑ i, totalLength (C i)) + (D.map (fun d => d.edges.count last)).sum ≤ totalLength D := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons d D ih =>
    obtain ⟨C, hC, hlen⟩ := ih
    have hsplit : ∀ i, ∃ E : Multiset (Cycle G),
        (∀ e ∈ (squeeze (f i) (hadj i) d.walk).edges, ∃ c ∈ E, e ∈ c.edges) ∧
        totalLength E ≤ (squeeze (f i) (hadj i) d.walk).length := fun i =>
      trail_cover G _ (squeeze_isTrail (f i) (hadj i) d.isCycle.isTrail (hinj i))
    choose E hE hEl using hsplit
    refine ⟨fun i => E i + C i, ?_, ?_⟩
    · intro i d' hd' e he hn
      rcases Multiset.mem_cons.mp hd' with rfl | hd'
      · obtain ⟨c, hc, hce⟩ := hE i _ (squeeze_mem (f i) (hadj i) _ he hn)
        exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
      · obtain ⟨c, hc, hce⟩ := hC i d' hd' e he hn
        exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
    · simp only [totalLength_add, Finset.sum_add_distrib, Multiset.map_cons, Multiset.sum_cons]
      have hs := sum_length_squeeze G J f hadj last hkeep d.walk
      have ht : (∑ i, totalLength (E i)) ≤ ∑ i, (squeeze (f i) (hadj i) d.walk).length :=
        Finset.sum_le_sum (fun i _ => hEl i)
      change (∑ i, (squeeze (f i) (hadj i) d.walk).length) +
        d.edges.count last ≤ d.walk.length at hs
      have hcons : totalLength (d ::ₘ D) = d.walk.length + totalLength D := by
        simp only [totalLength, Multiset.map_cons, Multiset.sum_cons]
        rfl
      rw [hcons]
      change (∑ i, totalLength (E i)) + (∑ i, totalLength (C i)) +
          (d.edges.count last + (D.map (fun d => d.edges.count last)).sum) ≤
        d.walk.length + totalLength D
      omega

include hadj in
theorem three_projection_bound (last : Sym2 W) (hlast : last ∈ J.edgeFinset)
    (hkeep : ∀ e ∈ J.edgeSet, (∑ i, kept f i e) + (if e = last then 1 else 0) ≤ 1)
    (hinj : ∀ i, ∀ e₁ ∈ J.edgeSet, ∀ e₂ ∈ J.edgeSet,
      ¬ (e₁.map (f i)).IsDiag → e₁.map (f i) = e₂.map (f i) → e₁ = e₂)
    (honto : ∀ i, ∀ e ∈ G.edgeFinset, ∃ x ∈ J.edgeFinset, x.map (f i) = e)
    (hcard : J.edgeFinset.card ≤ 3 * G.edgeFinset.card + 1)
    (D : Multiset (Cycle J)) (hD : IsCycleCover J D)
    (hDlen : 5 * totalLength D ≤ 7 * J.edgeFinset.card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * G.edgeFinset.card := by
  obtain ⟨C, hC, hsum⟩ := projection_cost G J f hadj last hkeep hinj D
  obtain ⟨d, hd, hdlast⟩ := hD last hlast
  have hp : 0 < d.edges.count last := List.count_pos_iff.mpr hdlast
  have hpos : 0 < (D.map (fun d => d.edges.count last)).sum := by
    exact lt_of_lt_of_le hp (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun d : Cycle J => d.edges.count last) hd))
  have hshort : ∃ i, 5 * totalLength (C i) ≤ 7 * G.edgeFinset.card := by
    by_contra! h
    rw [Fin.sum_univ_three] at hsum
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨i, hi⟩ := hshort
  refine ⟨C i, ?_, hi⟩
  intro e he
  obtain ⟨x, hx, rfl⟩ := honto i e he
  obtain ⟨d', hd', hx'⟩ := hD x hx
  exact hC i d' hd' x hx' (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))

end CycleProjection

open scoped Classical

namespace RingGraph

abbrev Vertex (V : Type) := Option (Fin 3 × V)

def lift {V : Type} (i : Fin 3) : V ↪ Vertex V :=
  ⟨fun v => some (i, v), fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2⟩

@[simp] lemma lift_apply {V : Type} (i : Fin 3) (v : V) :
    lift i v = some (i, v) := rfl

def collapse {V : Type} (i : Fin 3) (a : V) : Vertex V → V
  | none => a
  | some (j, v) => if i = j then v else a

def out {V : Type} (a : V) : Fin 3 → Vertex V := ![none, lift 2 a, lift 0 a]

def link {V : Type} (a b : V) (i : Fin 3) : Sym2 (Vertex V) := s(lift i b, out a i)

def mark {V : Type} (a : V) : Sym2 (Vertex V) := s(none, lift 1 a)

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)

noncomputable def internal : Fin 3 → Finset (Sym2 (Vertex V)) :=
  fun i => (G.edgeFinset.erase s(a, b)).map (lift i).sym2Map

noncomputable def allEdges : Finset (Sym2 (Vertex V)) :=
  (Finset.univ.biUnion (internal G a b)) ∪ (Finset.univ.image (link a b)) ∪ {mark a}

noncomputable def graph : SimpleGraph (Vertex V) :=
  SimpleGraph.fromEdgeSet (allEdges G a b : Set (Sym2 (Vertex V)))

lemma map_internal (i j : Fin 3) (e : Sym2 V) :
    (e.map (lift j)).map (collapse i a) = if i = j then e else s(a, a) := by
  obtain ⟨x, y⟩ := e
  by_cases h : i = j <;> simp [collapse, h]

lemma map_link (i j : Fin 3) :
    (link a b j).map (collapse i a) = if i = j then s(b, a) else s(a, a) := by
  fin_cases i <;> fin_cases j <;> simp [link, out, collapse]

lemma map_mark (i : Fin 3) : (mark a).map (collapse i a) = s(a, a) := by
  simp [mark, collapse]

lemma non_diagonal {e : Sym2 (Vertex V)} (he : e ∈ allEdges G a b) : ¬ e.IsDiag := by
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
      change ¬ (x.map (lift i)).IsDiag
      rw [Sym2.isDiag_map (lift i).injective]
      exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_erase.mp hx).2)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      fin_cases i <;> simp [link, out, Sym2.mk_isDiag_iff]
  · rw [Finset.mem_singleton] at he
    simp [he, mark, Sym2.mk_isDiag_iff]

lemma edgeFinset_graph : (graph G a b).edgeFinset = allEdges G a b := by
  ext e
  rw [mem_edgeFinset, graph, edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, non_diagonal G a b h⟩⟩

lemma edge_cases {e : Sym2 (Vertex V)} (he : e ∈ (graph G a b).edgeSet) :
    (∃ i x, x ∈ G.edgeFinset.erase s(a, b) ∧ e = x.map (lift i)) ∨
      (∃ i, e = link a b i) ∨ e = mark a := by
  have h : e ∈ (graph G a b).edgeFinset := mem_edgeFinset.mpr he
  rw [edgeFinset_graph] at h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
      exact Or.inl ⟨i, x, hx, rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (Finset.mem_singleton.mp h))

lemma internal_mem (i : Fin 3) {e : Sym2 V} (he : e ∈ G.edgeFinset.erase s(a, b)) :
    e.map (lift i) ∈ (graph G a b).edgeFinset := by
  rw [edgeFinset_graph, allEdges]
  exact mem_union_left _ (mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨i, mem_univ _, Finset.mem_map_of_mem _ he⟩))

lemma link_mem (i : Fin 3) : link a b i ∈ (graph G a b).edgeFinset := by
  rw [edgeFinset_graph, allEdges]
  exact mem_union_left _ (mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ _)))

lemma mark_mem : mark a ∈ (graph G a b).edgeFinset := by
  rw [edgeFinset_graph, allEdges]
  exact mem_union_right _ (Finset.mem_singleton_self _)

lemma card_le (hab : G.Adj a b) :
    (graph G a b).edgeFinset.card ≤ 3 * G.edgeFinset.card + 1 := by
  have hmem : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr hab
  rw [edgeFinset_graph, allEdges]
  have h₁ := Finset.card_biUnion_le
    (s := (Finset.univ : Finset (Fin 3))) (t := internal G a b)
  have h₂ := Finset.card_image_le (f := link a b) (s := (Finset.univ : Finset (Fin 3)))
  simp only [internal, Finset.card_map, Finset.card_erase_of_mem hmem, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  rw [Finset.card_univ, Fintype.card_fin] at h₂
  calc
    _ ≤ ((Finset.univ.biUnion (internal G a b)) ∪ (Finset.univ.image (link a b))).card + 1 := by
      simpa only [Finset.card_singleton] using Finset.card_union_le
        ((Finset.univ.biUnion (internal G a b)) ∪ (Finset.univ.image (link a b))) {mark a}
    _ ≤ 3 * G.edgeFinset.card + 1 := by
      have h := Finset.card_union_le (Finset.univ.biUnion (internal G a b))
        (Finset.univ.image (link a b))
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      omega

lemma weak_adj (hab : G.Adj a b) (i : Fin 3) {x y : Vertex V} (h : (graph G a b).Adj x y) :
    collapse i a x = collapse i a y ∨ G.Adj (collapse i a x) (collapse i a y) := by
  have he : s(x, y) ∈ (graph G a b).edgeSet := h
  have mapped : (s(x, y).map (collapse i a)).IsDiag ∨
      s(x, y).map (collapse i a) ∈ G.edgeSet := by
    rcases edge_cases G a b he with ⟨j, e, he', hm⟩ | ⟨j, hm⟩ | hm
    · rw [hm, map_internal]
      split
      · exact Or.inr (mem_edgeFinset.mp (Finset.mem_erase.mp he').2)
      · exact Or.inl (Sym2.mk_isDiag_iff.mpr rfl)
    · rw [hm, map_link]
      split
      · exact Or.inr hab.symm
      · exact Or.inl (Sym2.mk_isDiag_iff.mpr rfl)
    · rw [hm, map_mark]
      exact Or.inl (Sym2.mk_isDiag_iff.mpr rfl)
  simpa only [Sym2.map_mk, Sym2.mk_isDiag_iff, mem_edgeSet] using mapped

lemma onto (i : Fin 3) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    ∃ x ∈ (graph G a b).edgeFinset, x.map (collapse i a) = e := by
  by_cases hm : e = s(a, b)
  · exact ⟨link a b i, link_mem G a b i, by simp [map_link, hm, Sym2.eq_swap]⟩
  · exact ⟨e.map (lift i), internal_mem G a b i (Finset.mem_erase.mpr ⟨hm, he⟩),
      by simp [map_internal]⟩

end RingGraph
namespace RingGraph

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)

def incoming : Fin 3 → Vertex V := ![lift 2 b, none, lift 1 b]

lemma internal_adj (i : Fin 3) {v w : V} (h : G.Adj v w)
    (hne : s(v, w) ≠ s(a, b)) : (graph G a b).Adj (lift i v) (lift i w) := by
  exact mem_edgeFinset.mp (internal_mem G a b i (Finset.mem_erase.mpr ⟨hne, mem_edgeFinset.mpr h⟩))

lemma adj_in (i : Fin 3) : (graph G a b).Adj (lift i a) (incoming b i) := by
  fin_cases i
  · exact (mem_edgeFinset.mp (link_mem G a b 2)
      : (graph G a b).Adj (lift 2 b) (out a 2)).symm
  · exact (mem_edgeFinset.mp (mark_mem G a b)
      : (graph G a b).Adj none (lift 1 a)).symm
  · exact (mem_edgeFinset.mp (link_mem G a b 1)
      : (graph G a b).Adj (lift 1 b) (out a 1)).symm

lemma adj_out (i : Fin 3) : (graph G a b).Adj (lift i b) (out a i) :=
  mem_edgeFinset.mp (link_mem G a b i)

lemma neighbor_cases (i : Fin 3) (v : V) (w : Vertex V)
    (h : (graph G a b).Adj (lift i v) w) :
    (∃ u, w = lift i u ∧ G.Adj v u ∧ s(v, u) ≠ s(a, b)) ∨
      (v = a ∧ w = incoming b i) ∨ (v = b ∧ w = out a i) := by
  have he : s(lift i v, w) ∈ (graph G a b).edgeSet := h
  rcases edge_cases G a b he with ⟨j, e, hE, he⟩ | ⟨j, he⟩ | he
  · obtain ⟨x, y⟩ := e
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    have hadj : G.Adj x y := mem_edgeFinset.mp (Finset.mem_erase.mp hE).2
    have hne := (Finset.mem_erase.mp hE).1
    rcases he with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      exact Or.inl ⟨y, hw, hadj, hne⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      exact Or.inl ⟨x, hw, hadj.symm, fun h => hne (Sym2.eq_swap.trans h)⟩
  · fin_cases i <;> fin_cases j <;>
      simp [link, out, incoming, Sym2.eq_iff] at he ⊢ <;> tauto
  · fin_cases i <;> simp [mark, out, incoming, Sym2.eq_iff] at he ⊢ <;> tauto

lemma none_neighbors :
    (graph G a b).neighborFinset none = {lift 0 b, lift 1 a} := by
  ext w
  rw [mem_neighborFinset]
  constructor
  · intro h
    have he : s(none, w) ∈ (graph G a b).edgeSet := h
    rcases edge_cases G a b he with ⟨i, e, _, he⟩ | ⟨i, he⟩ | he
    · obtain ⟨x, y⟩ := e
      simp [Sym2.eq_iff] at he
    · fin_cases i <;> simp [link, out, Sym2.eq_iff] at he ⊢ <;> tauto
    · simp [mark, Sym2.eq_iff] at he
      simp [he]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact (adj_out G a b 0).symm
    · exact (adj_in G a b 1).symm

lemma degree_none : (graph G a b).degree none = 2 := by
  rw [← card_neighborFinset_eq_degree, none_neighbors]
  exact Finset.card_pair (by simp)

lemma degree_lift (hab : G.Adj a b) (i : Fin 3) (v : V) :
    (graph G a b).degree (lift i v) = G.degree v := by
  let S := (G.neighborFinset v).filter (fun u => s(v, u) ≠ s(a, b))
  let T : Finset (Vertex V) := if v = a then {incoming b i} else if v = b then {out a i} else ∅
  let U : Finset V := if v = a then {b} else if v = b then {a} else ∅
  have hT : (graph G a b).neighborFinset (lift i v) = S.map (lift i) ∪ T := by
    ext w
    rw [mem_neighborFinset, mem_union, mem_map]
    constructor
    · intro hw
      rcases neighbor_cases G a b i v w hw with ⟨u, rfl, hu, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨u, mem_filter.mpr ⟨(mem_neighborFinset G v u).mpr hu, hne⟩, rfl⟩
      · simp [T]
      · simp [T, hab.ne.symm]
    · rintro (⟨u, hu, rfl⟩ | hw)
      · exact internal_adj G a b i ((mem_neighborFinset G v u).mp (mem_filter.mp hu).1)
          (mem_filter.mp hu).2
      · by_cases ha : v = a
        · have he : w = incoming b i := by simpa [T, ha] using hw
          subst v w
          exact adj_in G a b i
        · by_cases hb : v = b
          · have he : w = out a i := by simpa [T, ha, hb, hab.ne.symm] using hw
            subst v w
            exact adj_out G a b i
          · simp [T, ha, hb, hab.ne.symm] at hw
  have hS : G.neighborFinset v = S ∪ U := by
    ext u
    simp only [S, mem_union, mem_filter, mem_neighborFinset]
    by_cases h : s(v, u) = s(a, b)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [h, U] using hab
      · simpa [h, U, hab.ne.symm] using hab.symm
    · have hn : u ∉ U := by
        by_cases ha : v = a
        · intro hu
          have hu' : u = b := by simpa [U, ha] using hu
          exact h (Sym2.eq_iff.mpr (Or.inl ⟨ha, hu'⟩))
        · by_cases hb : v = b
          · simp [U, ha, hb, hab.ne.symm]
            intro hu
            exact h (Sym2.eq_iff.mpr (Or.inr ⟨hb, hu⟩))
          · simp [U, ha, hb, hab.ne.symm]
      simp [h, hn]
  have dS : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro u hu hU
    have hne := (mem_filter.mp hu).2
    by_cases ha : v = a
    · have hb : u = b := by simpa [U, ha] using hU
      exact hne (Sym2.eq_iff.mpr (Or.inl ⟨ha, hb⟩))
    · by_cases hb : v = b
      · have hu' : u = a := by simpa [U, ha, hb, hab.ne.symm] using hU
        exact hne (Sym2.eq_iff.mpr (Or.inr ⟨hb, hu'⟩))
      · simp [U, ha, hb, hab.ne.symm] at hU
  have dT : Disjoint (S.map (lift i)) T := by
    rw [Finset.disjoint_left]
    intro z hz hT'
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
    by_cases ha : v = a
    · have he : lift i u = incoming b i := by simpa [T, ha] using hT'
      fin_cases i <;> simp [incoming] at he
    · by_cases hb : v = b
      · have he : lift i u = out a i := by simpa [T, ha, hb, hab.ne.symm] using hT'
        fin_cases i <;> simp [out] at he
      · simp [T, ha, hb, hab.ne.symm] at hT'
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hT, hS,
    Finset.card_union_of_disjoint dT, Finset.card_union_of_disjoint dS, Finset.card_map]
  by_cases ha : v = a <;> by_cases hb : v = b <;> simp [T, U, ha, hb, hab.ne.symm]

end RingGraph
namespace RingGraph

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)

private lemma path_map {U X : Type} {A : SimpleGraph U} {B : SimpleGraph X} (f : U → X)
    (h : ∀ ⦃u v⦄, A.Adj u v → B.Reachable (f u) (f v))
    {u v : U} (huv : A.Reachable u v) : B.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact Reachable.rfl
  | cons hadj p ih => exact (h hadj).trans ih

private lemma source_connected (hc : G.Connected) (hb : G.IsBridgeless) (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).Connected :=
  hc.connected_delete_edge_of_not_isBridge (hb _ hab)

private lemma source_adj {u v : V} (h : (G.deleteEdges {s(a, b)}).Adj u v) :
    G.Adj u v ∧ s(u, v) ≠ s(a, b) := by
  have he : s(u, v) ∈ (G.deleteEdges {s(a, b)}).edgeSet := h
  rw [edgeSet_deleteEdges] at he
  exact he

private lemma lift_reach (i : Fin 3) {u v : V}
    (h : (G.deleteEdges {s(a, b)}).Reachable u v) :
    (graph G a b).Reachable (lift i u) (lift i v) :=
  path_map (lift i) (fun _ _ hadj =>
    (internal_adj G a b i (source_adj G a b hadj).1 (source_adj G a b hadj).2).reachable) h

lemma connected (hc : G.Connected) (hb : G.IsBridgeless) (hab : G.Adj a b) :
    (graph G a b).Connected := by
  have hbase := source_connected G a b hc hb hab
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, fun w => ?_⟩
  cases w with
  | none => exact Reachable.rfl
  | some z =>
    obtain ⟨i, v⟩ := z
    have htail := lift_reach G a b i (hbase.preconnected a v)
    have hhead : (graph G a b).Reachable none (lift i a) := by
      have r0 := lift_reach G a b 0 (hbase.preconnected a b)
      have l0 : (graph G a b).Reachable (lift 0 b) none := (adj_out G a b 0).reachable
      have l2 : (graph G a b).Reachable (lift 2 b) (lift 0 a) := (adj_out G a b 2).reachable
      have r2 := lift_reach G a b 2 (hbase.preconnected a b)
      fin_cases i
      · exact l0.symm.trans r0.symm
      · exact (adj_in G a b 1).reachable.symm
      · exact l0.symm.trans (r0.symm.trans (l2.symm.trans r2.symm))
    exact hhead.trans htail

private lemma adj_delete {e : Sym2 (Vertex V)} {u v : Vertex V}
    (h : (graph G a b).Adj u v) (hne : s(u, v) ≠ e) :
    ((graph G a b).deleteEdges {e}).Adj u v := by
  change s(u, v) ∈ ((graph G a b).deleteEdges {e}).edgeSet
  rw [edgeSet_deleteEdges]
  exact ⟨h, hne⟩

private lemma link_ne_mark (hab : G.Adj a b) (i : Fin 3) : link a b i ≠ mark a := by
  intro h
  have h' := congrArg (Sym2.map (collapse i a)) h
  rw [map_link, if_pos rfl, map_mark] at h'
  exact (hab.symm.ne) (Sym2.mk_isDiag_iff.mp (h' ▸ Sym2.mk_isDiag_iff.mpr rfl))

private lemma link_ne_link (hab : G.Adj a b) {i j : Fin 3} (hne : i ≠ j) :
    link a b i ≠ link a b j := by
  intro h
  have h' := congrArg (Sym2.map (collapse i a)) h
  rw [map_link, map_link, if_pos rfl, if_neg hne] at h'
  exact hab.symm.ne (Sym2.mk_isDiag_iff.mp (h'.symm ▸ Sym2.mk_isDiag_iff.mpr rfl))

private lemma internal_ne_link {e : Sym2 V} (he : e ∈ G.edgeFinset.erase s(a, b))
    (i j : Fin 3) : e.map (lift i) ≠ link a b j := by
  intro h
  have h' := congrArg (Sym2.map (collapse i a)) h
  rw [map_internal, if_pos rfl, map_link] at h'
  by_cases hEq : i = j
  · rw [if_pos hEq] at h'
    exact (Finset.mem_erase.mp he).1 (h'.trans Sym2.eq_swap)
  · rw [if_neg hEq] at h'
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_erase.mp he).2)
      (h'.symm ▸ Sym2.mk_isDiag_iff.mpr rfl)

private lemma internal_ne_mark {e : Sym2 V} (he : e ∈ G.edgeFinset.erase s(a, b))
    (i : Fin 3) : e.map (lift i) ≠ mark a := by
  intro h
  have h' := congrArg (Sym2.map (collapse i a)) h
  rw [map_internal, if_pos rfl, map_mark] at h'
  exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_erase.mp he).2)
    (h'.symm ▸ Sym2.mk_isDiag_iff.mpr rfl)

private lemma internal_ne_internal {e e' : Sym2 V}
    (he : e ∈ G.edgeFinset.erase s(a, b)) {i j : Fin 3} (hne : i ≠ j) :
    e.map (lift i) ≠ e'.map (lift j) := by
  intro h
  have h' := congrArg (Sym2.map (collapse i a)) h
  rw [map_internal, map_internal, if_pos rfl, if_neg hne] at h'
  exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_erase.mp he).2)
    (h'.symm ▸ Sym2.mk_isDiag_iff.mpr rfl)

private lemma ring_bypass (R : SimpleGraph (Vertex V)) (i : Fin 3)
    (p0 : R.Reachable (lift 0 b) none) (p1 : R.Reachable (lift 1 b) (lift 2 a))
    (p2 : R.Reachable (lift 2 b) (lift 0 a)) (pm : R.Reachable none (lift 1 a))
    (internal : ∀ j, j ≠ i → R.Reachable (lift j a) (lift j b)) :
    R.Reachable (lift i a) (lift i b) := by
  fin_cases i
  · exact p2.symm.trans ((internal 2 (by decide)).symm.trans
      (p1.symm.trans ((internal 1 (by decide)).symm.trans (pm.symm.trans p0.symm))))
  · exact pm.symm.trans (p0.symm.trans ((internal 0 (by decide)).symm.trans
      (p2.symm.trans ((internal 2 (by decide)).symm.trans p1.symm))))
  · exact p1.symm.trans ((internal 1 (by decide)).symm.trans
      (pm.symm.trans (p0.symm.trans ((internal 0 (by decide)).symm.trans p2.symm))))

lemma bridgeless (hc : G.Connected) (hb : G.IsBridgeless) (hab : G.Adj a b) :
    (graph G a b).IsBridgeless := by
  intro e he hedge
  have h0 := source_connected G a b hc hb hab
  rcases edge_cases G a b he with ⟨i, x, hx, rfl⟩ | ⟨i, rfl⟩ | rfl
  · let R := (graph G a b).deleteEdges {x.map (lift i)}
    have hreach : ∀ j, j ≠ i → R.Reachable (lift j a) (lift j b) := by
      intro j hj
      refine path_map (lift j) (fun u v huv => ?_) (h0.preconnected a b)
      obtain ⟨hG, hne⟩ := source_adj G a b huv
      have hf := Finset.mem_erase.mpr ⟨hne, mem_edgeFinset.mpr hG⟩
      exact (adj_delete G a b (internal_adj G a b j hG hne)
        (internal_ne_internal G a b hf hj)).reachable
    have lp (j : Fin 3) : R.Reachable (lift j b) (out a j) :=
      (adj_delete G a b (adj_out G a b j) (internal_ne_link G a b hx i j).symm).reachable
    have lm : R.Reachable none (lift 1 a) :=
      (adj_delete G a b (adj_in G a b 1).symm (internal_ne_mark G a b hx i).symm).reachable
    have hp := ring_bypass a b R i (lp 0) (lp 1) (lp 2) lm hreach
    obtain ⟨u, v⟩ := x
    apply hedge
    change R.Reachable (lift i u) (lift i v)
    have hB := hc.connected_delete_edge_of_not_isBridge
      (hb s(u, v) (mem_edgeFinset.mp (Finset.mem_erase.mp hx).2))
    refine path_map (lift i) (fun y z hyz => ?_) (hB.preconnected u v)
    have hz : s(y, z) ∈ (G.deleteEdges {s(u, v)}).edgeSet := hyz
    rw [edgeSet_deleteEdges] at hz
    by_cases hm : s(y, z) = s(a, b)
    · rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · exact hp.symm
    · exact (adj_delete G a b (internal_adj G a b i hz.1 hm)
        (fun h => hz.2 ((Sym2.map.injective (lift i).injective) h))).reachable
  · let R := (graph G a b).deleteEdges {link a b i}
    have hp (j : Fin 3) : R.Reachable (lift j a) (lift j b) := by
      refine path_map (lift j) (fun u v huv => ?_) (h0.preconnected a b)
      obtain ⟨hG, hne⟩ := source_adj G a b huv
      exact (adj_delete G a b (internal_adj G a b j hG hne)
        (internal_ne_link G a b (Finset.mem_erase.mpr ⟨hne, mem_edgeFinset.mpr hG⟩) j i)).reachable
    have lp (j : Fin 3) (hj : j ≠ i) : R.Reachable (lift j b) (out a j) :=
      (adj_delete G a b (adj_out G a b j) (link_ne_link G a b hab hj)).reachable
    have lm : R.Reachable none (lift 1 a) :=
      (adj_delete G a b (adj_in G a b 1).symm (link_ne_mark G a b hab i).symm).reachable
    apply hedge
    change R.Reachable (lift i b) (out a i)
    fin_cases i
    · exact (hp 0).symm.trans ((lp 2 (by decide)).symm.trans
        ((hp 2).symm.trans ((lp 1 (by decide)).symm.trans ((hp 1).symm.trans lm.symm))))
    · exact (hp 1).symm.trans (lm.symm.trans ((lp 0 (by decide)).symm.trans
        ((hp 0).symm.trans ((lp 2 (by decide)).symm.trans (hp 2).symm))))
    · exact (hp 2).symm.trans ((lp 1 (by decide)).symm.trans ((hp 1).symm.trans
        (lm.symm.trans ((lp 0 (by decide)).symm.trans (hp 0).symm))))
  · let R := (graph G a b).deleteEdges {mark a}
    have hp (j : Fin 3) : R.Reachable (lift j a) (lift j b) := by
      refine path_map (lift j) (fun u v huv => ?_) (h0.preconnected a b)
      obtain ⟨hG, hne⟩ := source_adj G a b huv
      exact (adj_delete G a b (internal_adj G a b j hG hne)
        (internal_ne_mark G a b (Finset.mem_erase.mpr ⟨hne, mem_edgeFinset.mpr hG⟩) j)).reachable
    have lp (j : Fin 3) : R.Reachable (lift j b) (out a j) :=
      (adj_delete G a b (adj_out G a b j) (link_ne_mark G a b hab j)).reachable
    apply hedge
    change R.Reachable none (lift 1 a)
    exact (lp 0).symm.trans ((hp 0).symm.trans ((lp 2).symm.trans
      ((hp 2).symm.trans ((lp 1).symm.trans (hp 1).symm))))

end RingGraph
namespace RingGraph

open Finset SimpleGraph
open CycleProjection
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)

private lemma projection_cases (i : Fin 3) (e : Sym2 (Vertex V))
    (he : e ∈ (graph G a b).edgeSet) (hn : ¬ (e.map (collapse i a)).IsDiag) :
    (∃ x ∈ G.edgeFinset.erase s(a, b), e = x.map (lift i) ∧ e.map (collapse i a) = x) ∨
      (e = link a b i ∧ e.map (collapse i a) = s(b, a)) := by
  rcases edge_cases G a b he with ⟨j, x, hx, rfl⟩ | ⟨j, rfl⟩ | rfl
  · by_cases h : i = j
    · subst j
      exact Or.inl ⟨x, hx, rfl, by simp [map_internal]⟩
    · exact (hn (by simp [map_internal, h, Sym2.mk_isDiag_iff])).elim
  · by_cases h : i = j
    · subst j
      exact Or.inr ⟨rfl, by simp [map_link]⟩
    · exact (hn (by simp [map_link, h, Sym2.mk_isDiag_iff])).elim
  · exact (hn (by simp [map_mark, Sym2.mk_isDiag_iff])).elim

lemma projection_inj (i : Fin 3) (e₁ : Sym2 (Vertex V)) (h₁ : e₁ ∈ (graph G a b).edgeSet)
    (e₂ : Sym2 (Vertex V)) (h₂ : e₂ ∈ (graph G a b).edgeSet)
    (hn : ¬ (e₁.map (collapse i a)).IsDiag)
    (h : e₁.map (collapse i a) = e₂.map (collapse i a)) : e₁ = e₂ := by
  have hn₂ : ¬ (e₂.map (collapse i a)).IsDiag := h ▸ hn
  rcases projection_cases G a b i e₁ h₁ hn with ⟨x, hx, hx₁, hxp⟩ | ⟨h₁', h₁p⟩
  · rcases projection_cases G a b i e₂ h₂ hn₂ with ⟨y, _, hy₂, hyp⟩ | ⟨_, h₂p⟩
    · rw [hxp, hyp] at h
      rw [hx₁, hy₂, h]
    · rw [hxp, h₂p] at h
      exact ((Finset.mem_erase.mp hx).1 (h.trans Sym2.eq_swap)).elim
  · rcases projection_cases G a b i e₂ h₂ hn₂ with ⟨y, hy, _, hyp⟩ | ⟨h₂', _⟩
    · rw [h₁p, hyp] at h
      exact ((Finset.mem_erase.mp hy).1 (h.symm.trans Sym2.eq_swap)).elim
    · exact h₁'.trans h₂'.symm

lemma projection_count (e : Sym2 (Vertex V)) (he : e ∈ (graph G a b).edgeSet) :
    (∑ i, kept (fun i => collapse i a) i e) + (if e = mark a then 1 else 0) ≤ 1 := by
  by_cases hm : e = mark a
  · subst e
    simp [kept, map_mark, Sym2.mk_isDiag_iff]
  rw [if_neg hm, Nat.add_zero]
  rcases edge_cases G a b he with ⟨j, x, hx, rfl⟩ | ⟨j, rfl⟩ | h
  · rw [Finset.sum_eq_single j]
    · have hn := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (Finset.mem_erase.mp hx).2)
      simp [kept, map_internal, hn]
    · intro i _ hij
      simp [kept, map_internal, hij, Sym2.mk_isDiag_iff]
    · simp
  · rw [Finset.sum_eq_single j]
    · by_cases hba : b = a <;> simp [kept, map_link, Sym2.mk_isDiag_iff, hba]
    · intro i _ hij
      simp [kept, map_link, hij, Sym2.mk_isDiag_iff]
    · simp
  · exact (hm h).elim

end RingGraph

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2_H3

open OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2_H3

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro mixed V _ _ G _ hc hb hdeg
  obtain ⟨a⟩ := hc.nonempty
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp (by rw [hdeg]; decide)
  let J := RingGraph.graph G a b
  have h2 : J.degree none = 2 := RingGraph.degree_none G a b
  have h3 (i : Fin 3) (v : V) : J.degree (RingGraph.lift i v) = 3 :=
    (RingGraph.degree_lift G a b hab i v).trans (hdeg v)
  have hsub : ∀ w, J.degree w ≤ 3 := by
    intro w
    cases w with
    | none => omega
    | some x =>
      obtain ⟨i, v⟩ := x
      change J.degree (RingGraph.lift i v) ≤ 3
      rw [h3]
  have ho : ∃ w, Odd (J.degree w) := ⟨RingGraph.lift 0 a, by rw [h3]; decide⟩
  obtain ⟨D, hD, hlen⟩ := mixed _ J (RingGraph.connected G a b hc hb hab)
    (RingGraph.bridgeless G a b hc hb hab) hsub ho ⟨none, h2⟩
  exact CycleProjection.three_projection_bound G J (fun i => RingGraph.collapse i a)
    (RingGraph.weak_adj G a b hab) (RingGraph.mark a) (RingGraph.mark_mem G a b)
    (RingGraph.projection_count G a b) (RingGraph.projection_inj G a b) (RingGraph.onto G a b)
    (RingGraph.card_le G a b hab) D hD hlen
