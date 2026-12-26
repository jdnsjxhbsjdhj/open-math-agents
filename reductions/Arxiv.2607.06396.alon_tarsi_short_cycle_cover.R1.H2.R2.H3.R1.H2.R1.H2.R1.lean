import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R2.H3.R1.H2.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
Alon-Tarsi subcubic core with a degree-2 vertex: raising the odd-vertex lower bound from 10 to 14
via Petersen flows and excluding short four-even-subgraph covers.

Starting from `R1.H2.R2.H3.R1.H2.R1.H2`, we prove directly:
* `cover_of_four_even`: any four even edge sets `S1, S2, S3, S4` covering `G.edgeFinset` with
  `5 * (#S1 + #S2 + #S3 + #S4) ≤ 7 * #G.edgeFinset` yield a cycle cover of total length at most
  `7/5 |E(G)|`.
* `card_edges_ge_22`: any subcubic graph with minimum degree at least 2, at least one vertex of
  degree 2, and at least 14 odd-degree vertices has at least 22 edges.

We split the remaining work into:
* `H1`: classical and provable: every bridgeless, connected, 2-vertex-connected subcubic graph
  with at most 12 odd-degree vertices admits a Petersen cycle-space flow.
* `H2`: the tightened open core with at least 14 odd-degree vertices, at least 22 edges, and
  excluding short four-even-subgraph covers in addition to the inherited obstructions.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1

/-- Classical (provable): every bridgeless, connected, 2-vertex-connected subcubic graph with
at most 12 odd-degree vertices admits a Petersen cycle-space flow. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ 3) →
    (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (Finset.univ.filter (fun v => Odd (G.degree v))).card ≤ 12 →
      ∃ φ : Sym2 V → Fin 15, ∀ b : List (Fin 15),
        b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
        ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ b)).filter (v ∈ ·)).card

/-- Tightened open core: subcubic non-supereulerian 2-connected bridgeless graphs with a degree-2
vertex, at least 14 odd-degree vertices, at least 22 edges, no sharpened near-4-flow, no short
four-even-subgraph cover, and no Petersen cycle-space flow. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless → G.Connected → (∀ v, 2 ≤ G.degree v) → (∀ v, G.degree v ≤ 3) →
    (∃ v, G.degree v = 2) → (∀ v, (G.induce {u | u ≠ v}).Connected) →
    (¬ ∃ S : SimpleGraph V, S ≤ G ∧ S.Connected ∧ ∀ v, Even (S.degree v)) →
    14 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card →
    22 ≤ #G.edgeFinset →
    (¬ ∃ (S T : Finset (Sym2 V)) (D : Multiset (Cycle G)),
      S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) ∧
      (∀ e ∈ G.edgeFinset, e ∉ S ∪ T → ∃ c ∈ D, e ∈ c.edges) ∧
      15 * Arxiv.«2607.06396».totalLength D ≤ #G.edgeFinset + 20 * #(G.edgeFinset \ (S ∪ T))) →
    (¬ ∃ S₁ S₂ S₃ S₄ : Finset (Sym2 V),
      S₁ ⊆ G.edgeFinset ∧ S₂ ⊆ G.edgeFinset ∧ S₃ ⊆ G.edgeFinset ∧ S₄ ⊆ G.edgeFinset ∧
      S₁ ∪ S₂ ∪ S₃ ∪ S₄ = G.edgeFinset ∧
      (∀ v, Even (S₁.filter (v ∈ ·)).card) ∧ (∀ v, Even (S₂.filter (v ∈ ·)).card) ∧
      (∀ v, Even (S₃.filter (v ∈ ·)).card) ∧ (∀ v, Even (S₄.filter (v ∈ ·)).card) ∧
      5 * (#S₁ + #S₂ + #S₃ + #S₄) ≤ 7 * #G.edgeFinset) →
    (¬ ∃ φ : Sym2 V → Fin 15, ∀ b : List (Fin 15),
      b ∈ ([[10,11,12,13,14],[5,6,8,10,11],[7,8,9,10,11,14],[1,2,9,10,14],[0,2,3,6,10],[0,2,4,10,13,14]] : List (List (Fin 15))) →
      ∀ v, Even ((G.edgeFinset.filter (fun e => φ e ∈ b)).filter (v ∈ ·)).card) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset

lemma cover_of_four_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S₁ S₂ S₃ S₄ : Finset (Sym2 V))
    (h1 : S₁ ⊆ G.edgeFinset) (h2 : S₂ ⊆ G.edgeFinset)
    (h3 : S₃ ⊆ G.edgeFinset) (h4 : S₄ ⊆ G.edgeFinset)
    (hU : S₁ ∪ S₂ ∪ S₃ ∪ S₄ = G.edgeFinset)
    (he1 : ∀ v, Even (S₁.filter (v ∈ ·)).card)
    (he2 : ∀ v, Even (S₂.filter (v ∈ ·)).card)
    (he3 : ∀ v, Even (S₃.filter (v ∈ ·)).card)
    (he4 : ∀ v, Even (S₄.filter (v ∈ ·)).card)
    (hsz : 5 * (#S₁ + #S₂ + #S₃ + #S₄) ≤ 7 * #G.edgeFinset) :
    ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
      (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
  obtain ⟨C1, hc1, l1⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G S₁ h1 he1
  obtain ⟨C2, hc2, l2⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G S₂ h2 he2
  obtain ⟨C3, hc3, l3⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G S₃ h3 he3
  obtain ⟨C4, hc4, l4⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1.even_set_cover G S₄ h4 he4
  refine ⟨C1 + C2 + C3 + C4, ?_, ?_⟩
  · intro e he
    rw [← hU, mem_union, mem_union, mem_union] at he
    rcases he with ((he | he) | he) | he
    · obtain ⟨c, hc, hce⟩ := hc1 e he; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc2 e he; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc3 e he; exact ⟨c, by simp [hc], hce⟩
    · obtain ⟨c, hc, hce⟩ := hc4 e he; exact ⟨c, by simp [hc], hce⟩
  · have h57 : 5 * Arxiv.«2607.06396».totalLength (C1 + C2 + C3 + C4) ≤ 7 * #G.edgeFinset := by
      simp only [Arxiv.«2607.06396».totalLength_add]
      omega
    exact (Arxiv.«2607.06396».totalLength_le_seven_fifths_iff G (C1 + C2 + C3 + C4)).mpr h57

lemma card_edges_ge_22 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmin : ∀ v, 2 ≤ G.degree v) (hsub : ∀ v, G.degree v ≤ 3)
    (hdeg2 : ∃ v, G.degree v = 2)
    (h14 : 14 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card) :
    22 ≤ #G.edgeFinset := by
  obtain ⟨v0, hv0⟩ := hdeg2
  set O := Finset.univ.filter (fun v => Odd (G.degree v))
  have hv0_not : v0 ∉ O := by
    simp only [O, mem_filter, mem_univ, true_and]
    rw [hv0]
    rintro ⟨k, hk⟩
    omega
  have hsubO : insert v0 O ⊆ Finset.univ := subset_univ _
  have hsum_le : ∑ v ∈ insert v0 O, G.degree v ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_O : 3 * O.card ≤ ∑ v ∈ O, G.degree v := by
    have h1 : ∀ v ∈ O, 3 ≤ G.degree v := by
      intro v hv
      have ho : Odd (G.degree v) := (mem_filter.mp hv).2
      have hlo := hmin v
      rcases ho with ⟨k, hk⟩
      omega
    calc 3 * O.card = ∑ _v ∈ O, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ O, G.degree v := sum_le_sum h1
  have hsum_ins : ∑ v ∈ insert v0 O, G.degree v = G.degree v0 + ∑ v ∈ O, G.degree v :=
    sum_insert hv0_not
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ hbr hconn hmin hsub hdeg2 h2conn hnsup _h10odd hsharp _h3e hpf
  by_cases h4e : ∃ S₁ S₂ S₃ S₄ : Finset (Sym2 V),
      S₁ ⊆ G.edgeFinset ∧ S₂ ⊆ G.edgeFinset ∧ S₃ ⊆ G.edgeFinset ∧ S₄ ⊆ G.edgeFinset ∧
      S₁ ∪ S₂ ∪ S₃ ∪ S₄ = G.edgeFinset ∧
      (∀ v, Even (S₁.filter (v ∈ ·)).card) ∧ (∀ v, Even (S₂.filter (v ∈ ·)).card) ∧
      (∀ v, Even (S₃.filter (v ∈ ·)).card) ∧ (∀ v, Even (S₄.filter (v ∈ ·)).card) ∧
      5 * (#S₁ + #S₂ + #S₃ + #S₄) ≤ 7 * #G.edgeFinset
  · obtain ⟨S₁, S₂, S₃, S₄, hs1, hs2, hs3, hs4, hU, he1, he2, he3, he4, hsz⟩ := h4e
    exact cover_of_four_even G S₁ S₂ S₃ S₄ hs1 hs2 hs3 hs4 hU he1 he2 he3 he4 hsz
  have hgt12 : ¬ (Finset.univ.filter (fun v => Odd (G.degree v))).card ≤ 12 := fun hle =>
    hpf (h1 V G hbr hconn hmin hsub h2conn hle)
  have h14odd : 14 ≤ (Finset.univ.filter (fun v => Odd (G.degree v))).card := by
    rcases OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1.even_card_odd_degree G with ⟨m, hm⟩
    omega
  have h22 : 22 ≤ #G.edgeFinset := card_edges_ge_22 G hmin hsub hdeg2 h14odd
  exact h2 V G hbr hconn hmin hsub hdeg2 h2conn hnsup h14odd h22 hsharp h4e hpf

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R2_H3_R1_H2_R1_H2_R1
