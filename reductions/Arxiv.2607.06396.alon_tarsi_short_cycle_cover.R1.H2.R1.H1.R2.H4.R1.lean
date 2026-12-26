import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
The short-cover bound extends from a smaller connected induced graph when a cycle
covers the removed edges and costs at most seven fifths of their number.
Strong induction on the vertex count leaves only graphs with no such extension.
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1

private theorem extendCover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Set V) (c : Cycle G)
    (hpatch : ∀ a b : V, G.Adj a b → (a ∉ W ∨ b ∉ W) → s(a, b) ∈ c.edges)
    (hbudget : 5 * c.length + 7 * (G.induce W).edgeFinset.card ≤ 7 * G.edgeFinset.card)
    (C : Multiset (Cycle (G.induce W))) (hC : IsCycleCover (G.induce W) C)
    (hlen : (totalLength C : ℚ) ≤ 7 / 5 * (G.induce W).edgeFinset.card) :
    ∃ D : Multiset (Cycle G), IsCycleCover G D ∧
      (totalLength D : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  classical
  let emb : G.induce W ↪g G := Embedding.induce W
  let liftCycle : Cycle (G.induce W) → Cycle G := fun d =>
    ⟨d.base.val, d.walk.map emb.toHom, d.isCycle.map emb.injective⟩
  refine ⟨c ::ₘ C.map liftCycle, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := mem_edgeFinset.mp he
      by_cases ha : a ∈ W
      · by_cases hb : b ∈ W
        · obtain ⟨d, hd, hde⟩ :=
            hC s(⟨a, ha⟩, ⟨b, hb⟩) (mem_edgeFinset.mpr hab)
          refine ⟨liftCycle d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hd), ?_⟩
          show s(a, b) ∈ (d.walk.map emb.toHom).edges
          rw [Walk.edges_map]
          exact List.mem_map.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hde, rfl⟩
        · exact ⟨c, Multiset.mem_cons_self _ _, hpatch a b hab (Or.inr hb)⟩
      · exact ⟨c, Multiset.mem_cons_self _ _, hpatch a b hab (Or.inl ha)⟩
  · have hmap : totalLength (C.map liftCycle) = totalLength C := by
      simp only [totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_map emb.toHom d.walk
    have hcons : totalLength (c ::ₘ C.map liftCycle) = c.length + totalLength C := by
      simp only [totalLength, Multiset.map_cons, Multiset.sum_cons] at hmap ⊢
      rw [hmap]
    have hlen' := (totalLength_le_seven_fifths_iff (G.induce W) C).mp hlen
    rw [totalLength_le_seven_fifths_iff, hcons]
    omega

/-- Pull back balanced covers through a Petersen colouring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (let PE : Finset (Sym2 (Fin 10)) :=
      {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
       s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
    ∃ φ : Sym2 V → Sym2 (Fin 10),
      (∀ e ∈ G.edgeFinset, φ e ∈ PE) ∧
      (∀ v, G.degree v = 2 →
        ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
      (∀ v, G.degree v = 3 →
        ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- Four short parity joins can be converted to four even edge sets. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ M : Fin 4 → Finset (Sym2 V),
      (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∉ M i) ∧
      5 * (∑ i : Fin 4, #(M i)) ≤ 7 * #G.edgeFinset) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- One cycle patches two even edge sets using the stated length credit. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ (S T : Finset (Sym2 V)) (c : Cycle G),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- The remaining core has no cheap cycle extension to a smaller induced graph. -/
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
    (¬ ∃ (W : Set V) (c : Cycle G),
      Fintype.card W < Fintype.card V ∧
      (G.induce W).Connected ∧ (G.induce W).IsBridgeless ∧
      (∀ w : W, (G.induce W).degree w = 2 ∨ (G.induce W).degree w = 3) ∧
      (∀ a b : V, G.Adj a b → (a ∉ W ∨ b ∉ W) → s(a, b) ∈ c.edges) ∧
      5 * c.length + 7 * (G.induce W).edgeFinset.card ≤ 7 * G.edgeFinset.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

section Induction

private theorem coverByInduction (hPetersen : H1) (hJoins : H2) (hNear : H3) (hrest : H4) :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V = n →
      G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ G _ hcard hconn hbr hdeg
    classical
    by_cases hsmall :
        ∃ (W : Set V) (c : Cycle G),
          Fintype.card W < Fintype.card V ∧
          (G.induce W).Connected ∧ (G.induce W).IsBridgeless ∧
          (∀ w : W, (G.induce W).degree w = 2 ∨ (G.induce W).degree w = 3) ∧
          (∀ a b : V, G.Adj a b → (a ∉ W ∨ b ∉ W) → s(a, b) ∈ c.edges) ∧
          5 * c.length + 7 * (G.induce W).edgeFinset.card ≤ 7 * G.edgeFinset.card
    · obtain ⟨W, c, hW, hc, hb, hd, hpatch, hbudget⟩ := hsmall
      obtain ⟨C, hC, hlen⟩ := ih (Fintype.card W) (hW.trans_eq hcard)
        W (G.induce W) rfl hc hb hd
      exact extendCover G W c hpatch hbudget C hC hlen
    by_cases hflow :
        ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
          (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card)
    · obtain ⟨S, T, hS, hT, hU, hSe, hTe⟩ := hflow
      obtain ⟨C, hC, hlen⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.cover_of_two_even
          G S T hS hT hU hSe hTe
      exact ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
    by_cases h3v : ∃ v, G.degree v = 3
    · by_cases hp :
        let PE : Finset (Sym2 (Fin 10)) :=
          {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
           s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
        ∃ φ : Sym2 V → Sym2 (Fin 10),
          (∀ e ∈ G.edgeFinset, φ e ∈ PE) ∧
          (∀ v, G.degree v = 2 →
            ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
          (∀ v, G.degree v = 3 →
            ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))
      · exact hPetersen V G hdeg hp
      by_cases ht :
        ∃ M : Fin 4 → Finset (Sym2 V),
          (∀ i, M i ⊆ G.edgeFinset) ∧
          (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
          (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i) ∧
          (∀ e ∈ G.edgeFinset, ∃ i, e ∉ M i) ∧
          5 * (∑ i : Fin 4, #(M i)) ≤ 7 * #G.edgeFinset
      · exact hJoins V G ht
      by_cases hn :
        ∃ (S T : Finset (Sym2 V)) (c : Cycle G),
          S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
          (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
          (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → e ∈ c.edges) ∧
          15 * c.length ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))
      · exact hNear V G hn
      exact hrest V G hconn hbr hdeg h3v hflow hp ht hn hsmall
    · have hev : ∀ v, Even (G.edgeFinset.filter (v ∈ ·)).card := by
        intro v
        rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
        have h2 : G.degree v = 2 := (hdeg v).resolve_right (fun h => h3v ⟨v, h⟩)
        exact h2 ▸ ⟨1, rfl⟩
      obtain ⟨C, hC, hlen⟩ :=
        OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
          G G.edgeFinset Subset.rfl hev
      exact ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2.H4 := by
  intro hPetersen hJoins hNear hrest V _ _ G _ hconn hbr hdeg _ _ _ _ _
  exact coverByInduction hPetersen hJoins hNear hrest (Fintype.card V) V G rfl hconn hbr hdeg

end Induction

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1
