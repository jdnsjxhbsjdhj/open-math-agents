import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The reduction handles the sharp two-even-set repair bound directly. The first two
hypotheses handle Petersen colorings, double covers with a long member, and repairs
for triples of perfect matchings. The third excludes those certificates and the
sharp repair. The sharp repair already includes the two original even-set cases.
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1

noncomputable section

/-- The Petersen-colorable case and the case with a long member in an even-subgraph double cover. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → ((∃ φ : Sym2 V → Fin 15, ∀ v, ∃ u : Fin 10,
      (G.incidenceFinset v).image φ = (![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {6, 9, 12},
        {3, 10, 13}, {4, 7, 14}, {0, 11, 14}, {1, 8, 13}, {2, 5, 12}] : Fin 10 → Finset (Fin 15)) u) ∨
    (∃ (n : ℕ) (D : Fin (n + 1) → Finset (Sym2 V)),
      (∀ i, D i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((D i).filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, (univ.filter (fun i => e ∈ D i)).card = 2) ∧
      3 * #G.edgeFinset ≤ 5 * #(D 0))) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- Three perfect matchings with a short repair for their overlap. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → (∃ (A B C : Finset (Sym2 V)) (R : Multiset (Cycle G)),
      A ⊆ G.edgeFinset ∧ B ⊆ G.edgeFinset ∧ C ⊆ G.edgeFinset ∧
      (∀ v, (A.filter (v ∈ ·)).card = 1) ∧
      (∀ v, (B.filter (v ∈ ·)).card = 1) ∧
      (∀ v, (C.filter (v ∈ ·)).card = 1) ∧
      (∀ e ∈ (A ∩ B) ∩ C, ∃ c ∈ R, e ∈ c.edges) ∧
      30 * #(B ∩ C) + 15 * totalLength R ≤ #G.edgeFinset + 60 * #((A ∩ B) ∩ C)) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

/-- The cubic core after excluding the additional certificates. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, G.degree v = 3) →
    (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (∀ A B : SimpleGraph V, A ≤ G → B ≤ G → A.IsBridgeless → B.IsBridgeless →
      Disjoint A.edgeFinset B.edgeFinset → A.edgeFinset ∪ B.edgeFinset = G.edgeFinset →
      A.edgeFinset = ∅ ∨ B.edgeFinset = ∅) →
    (¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
    4 ≤ Fintype.card V →
    (¬ ∃ M : Fin 4 → Finset (Sym2 V), (∀ i, M i ⊆ G.edgeFinset) ∧
      (∀ i v, ((M i).filter (v ∈ ·)).card = 1) ∧ (∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i)) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ v, ∃ u : Fin 10,
      (G.incidenceFinset v).image φ = (![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {6, 9, 12},
        {3, 10, 13}, {4, 7, 14}, {0, 11, 14}, {1, 8, 13}, {2, 5, 12}]) u) →
    (¬ ∃ (n : ℕ) (D : Fin (n + 1) → Finset (Sym2 V)),
      (∀ i, D i ⊆ G.edgeFinset) ∧
      (∀ i v, Even ((D i).filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, (univ.filter (fun i => e ∈ D i)).card = 2) ∧
      3 * #G.edgeFinset ≤ 5 * #(D 0)) →
    (¬ ∃ (A B C : Finset (Sym2 V)) (R : Multiset (Cycle G)),
      A ⊆ G.edgeFinset ∧ B ⊆ G.edgeFinset ∧ C ⊆ G.edgeFinset ∧
      (∀ v, (A.filter (v ∈ ·)).card = 1) ∧
      (∀ v, (B.filter (v ∈ ·)).card = 1) ∧
      (∀ v, (C.filter (v ∈ ·)).card = 1) ∧
      (∀ e ∈ (A ∩ B) ∩ C, ∃ c ∈ R, e ∈ c.edges) ∧
      30 * #(B ∩ C) + 15 * totalLength R ≤ #G.edgeFinset + 60 * #((A ∩ B) ∩ C)) →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * totalLength D ≤ 2 * #G.edgeFinset ∧
      20 * #(S ∪ T) + 15 * totalLength D ≤ 21 * #G.edgeFinset) →
      ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2 h3 V _ _ G _ hbr hconn hcub h2conn hind hnsup hcard _ _ hfour
  by_cases hp : (∃ φ : Sym2 V → Fin 15, ∀ v, ∃ u : Fin 10,
      (G.incidenceFinset v).image φ = (![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {9, 10, 11}, {6, 9, 12},
        {3, 10, 13}, {4, 7, 14}, {0, 11, 14}, {1, 8, 13}, {2, 5, 12}] : Fin 10 → Finset (Fin 15)) u)
  · exact h1 V G hcub (Or.inl hp)
  by_cases hd : (∃ (n : ℕ) (D : Fin (n + 1) → Finset (Sym2 V)),
    (∀ i, D i ⊆ G.edgeFinset) ∧
    (∀ i v, Even ((D i).filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, (univ.filter (fun i => e ∈ D i)).card = 2) ∧
    3 * #G.edgeFinset ≤ 5 * #(D 0))
  · exact h1 V G hcub (Or.inr hd)
  by_cases ht : (∃ (A B C : Finset (Sym2 V)) (R : Multiset (Cycle G)),
    A ⊆ G.edgeFinset ∧ B ⊆ G.edgeFinset ∧ C ⊆ G.edgeFinset ∧
    (∀ v, (A.filter (v ∈ ·)).card = 1) ∧
    (∀ v, (B.filter (v ∈ ·)).card = 1) ∧
    (∀ v, (C.filter (v ∈ ·)).card = 1) ∧
    (∀ e ∈ (A ∩ B) ∩ C, ∃ c ∈ R, e ∈ c.edges) ∧
    30 * #(B ∩ C) + 15 * totalLength R ≤ #G.edgeFinset + 60 * #((A ∩ B) ∩ C))
  · exact h2 V G hcub ht
  by_cases hs : (∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)),
    S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
    (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
    (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
    15 * totalLength D ≤ 2 * #G.edgeFinset ∧
    20 * #(S ∪ T) + 15 * totalLength D ≤ 21 * #G.edgeFinset)
  · obtain ⟨S, T, D, hS, hT, hSe, hTe, hD, _, hbudget⟩ := hs
    obtain ⟨C, hC, hlen⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.cover_of_near_two_even G S T hS hT hSe hTe D hD
    exact ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr (by omega)⟩
  have hpartition (A B : SimpleGraph V) (hA : A ≤ G) (hB : B ≤ G)
      (ha : A.IsBridgeless) (hb : B.IsBridgeless) (hd : Disjoint A.edgeFinset B.edgeFinset)
      (hu : A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) :
      A.edgeFinset = ∅ ∨ B.edgeFinset = ∅ := by
    by_contra! h
    exact hind ⟨A, B, hA, hB, ha, hb, h.1, h.2, hd, hu⟩
  exact h3 V G hbr hconn hcub h2conn hpartition hnsup hcard hfour hp hd ht hs

end

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H3_R1
