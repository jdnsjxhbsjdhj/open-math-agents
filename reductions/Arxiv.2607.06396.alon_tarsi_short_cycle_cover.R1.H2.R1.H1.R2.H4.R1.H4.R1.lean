import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1

/-! Reduce the short-cover core to graphs without a short cover by five even edge sets. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1

/-- Each even set decomposes into cycles within its edge count. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ S : Fin 5 → Finset (Sym2 V),
      (∀ i, S i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((S i).filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i) ∧
      5 * (∑ i, (S i).card) ≤ 7 * G.edgeFinset.card) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card

/-- The remaining core lacks a short cover by five even edge sets. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let E := G.edgeFinset
    let evenAtVertices (S : Finset (Sym2 V)) := ∀ v, Even (S.filter (v ∈ ·)).card
    G.Connected → G.IsBridgeless → (∀ v, G.degree v = 2 ∨ G.degree v = 3) →
    (∃ v, G.degree v = 3) →
    (¬ ∃ S T : Finset (Sym2 V), S ⊆ E ∧ T ⊆ E ∧ S ∪ T = E ∧
      evenAtVertices S ∧ evenAtVertices T) →
    (¬ let PE : Finset (Sym2 (Fin 10)) :=
      {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
       s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}
    ∃ φ : Sym2 V → Sym2 (Fin 10),
      (∀ e ∈ E, φ e ∈ PE) ∧
      (∀ v, G.degree v = 2 →
        ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂) ∧
      (∀ v, G.degree v = 3 →
        ∃ w : Fin 10, (G.incidenceFinset v).image φ = PE.filter (w ∈ ·))) →
    (¬ ∃ M : Fin 4 → Finset (Sym2 V),
      (∀ i, M i ⊆ E) ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ E, ∃ i, e ∈ M i) ∧
      (∀ e ∈ E, ∃ i, e ∉ M i) ∧
      5 * (∑ i : Fin 4, (M i).card) ≤ 7 * E.card) →
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G),
      S ⊆ E ∧ T ⊆ E ∧
      evenAtVertices S ∧ evenAtVertices T ∧
      (∀ e ∈ E, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ E.card + 20 * (E \ (S ∪ T)).card) →
    (¬ ∃ (W : Set V) (c : Cycle G),
      Fintype.card W < Fintype.card V ∧
      (G.induce W).Connected ∧ (G.induce W).IsBridgeless ∧
      (∀ w : W, (G.induce W).degree w = 2 ∨ (G.induce W).degree w = 3) ∧
      (∀ a b : V, G.Adj a b → (a ∉ W ∨ b ∉ W) → s(a, b) ∈ c.edges) ∧
      5 * c.length + 7 * (G.induce W).edgeFinset.card ≤ 7 * E.card) →
    (¬ ∃ S : Fin 5 → Finset (Sym2 V),
      (∀ i, S i ⊆ E) ∧
      (∀ i, evenAtVertices (S i)) ∧
      (∀ e ∈ E, ∃ i, e ∈ S i) ∧
      5 * (∑ i, (S i).card) ≤ 7 * E.card) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * E.card

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1.H4 := by
  intro hfive hrest V _ _ G _ hconn hbr hdeg hthree hflow hpet hjoins hnear hsmall
  by_cases h : ∃ S : Fin 5 → Finset (Sym2 V),
      (∀ i, S i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((S i).filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i) ∧
      5 * (∑ i, (S i).card) ≤ 7 * G.edgeFinset.card
  · exact hfive V G h
  · exact hrest V G hconn hbr hdeg hthree hflow hpet hjoins hnear hsmall h

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1
