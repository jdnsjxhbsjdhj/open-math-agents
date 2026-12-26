import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R2.H3
-- Credit: @bigdegenenergy

open Finset SimpleGraph
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H3

theorem proof : H3 := by
  intro V _ _ G _ _ _ _ _ _ hnear
  classical
  obtain ⟨S, T, c, hS, hT, hSe, hTe, hcov, hlen⟩ := hnear
  set Z := (S \ T) ∪ (T \ S) with hZdef
  have hZ : Z ⊆ G.edgeFinset := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact hS (mem_sdiff.mp h).1
    · exact hT (mem_sdiff.mp h).1
  have hZe : ∀ v, Even (Z.filter (v ∈ ·)).card := by
    intro v
    have h1 : (Z.filter (v ∈ ·)).card + 2 * ((S ∩ T).filter (v ∈ ·)).card =
        (S.filter (v ∈ ·)).card + (T.filter (v ∈ ·)).card := by
      have a1 : (S.filter (v ∈ ·)).card =
          ((S \ T).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a2 : (T.filter (v ∈ ·)).card =
          ((T \ S).filter (v ∈ ·)).card + ((S ∩ T).filter (v ∈ ·)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext e; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [mem_filter, mem_sdiff, mem_inter] at h1 h2; tauto
      have a3 : (Z.filter (v ∈ ·)).card =
          ((S \ T).filter (v ∈ ·)).card + ((T \ S).filter (v ∈ ·)).card := by
        rw [hZdef, filter_union, card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [mem_filter, mem_sdiff] at h1 h2; tauto
      omega
    rcases hSe v with ⟨a, ha⟩
    rcases hTe v with ⟨b, hb⟩
    exact ⟨a + b - ((S ∩ T).filter (v ∈ ·)).card, by omega⟩
  have hsum : #S + #T + #Z = 2 * #(S ∪ T) := by
    have b1 := Finset.card_sdiff_add_card_inter S T
    have b2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at b2
    have b3 : #Z = #(S \ T) + #(T \ S) := by
      rw [hZdef, card_union_of_disjoint]
      rw [Finset.disjoint_left]; intro e h1 h2; simp only [mem_sdiff] at h1 h2; tauto
    have b4 := Finset.card_union_add_card_inter S T
    omega
  have hSTsub : S ∪ T ⊆ G.edgeFinset := Finset.union_subset hS hT
  have hsplit : #(G.edgeFinset \ (S ∪ T)) + #(S ∪ T) = #G.edgeFinset := by
    rw [Finset.card_sdiff_of_subset hSTsub]
    have := Finset.card_le_card hSTsub
    omega
  have finish (X Y : Finset (Sym2 V)) (hX : X ⊆ G.edgeFinset) (hY : Y ⊆ G.edgeFinset)
      (hXe : ∀ v, Even (X.filter (v ∈ ·)).card) (hYe : ∀ v, Even (Y.filter (v ∈ ·)).card)
      (hXY : ∀ e ∈ S ∪ T, e ∈ X ∨ e ∈ Y) (hsz : 3 * (#X + #Y) ≤ 4 * #(S ∪ T)) :
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        (Arxiv.«2607.06396».totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
    obtain ⟨C1, h1, l1⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G X hX hXe
    obtain ⟨C2, h2, l2⟩ :=
      OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G Y hY hYe
    refine ⟨c ::ₘ (C1 + C2), ?_, ?_⟩
    · intro e he
      by_cases hst : e ∈ S ∪ T
      · rcases hXY e hst with hx | hy
        · obtain ⟨d, hd, hde⟩ := h1 e hx
          exact ⟨d, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hd)), hde⟩
        · obtain ⟨d, hd, hde⟩ := h2 e hy
          exact ⟨d, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hd)), hde⟩
      · exact ⟨c, Multiset.mem_cons_self c _, hcov e he hst⟩
    · rw [Arxiv.«2607.06396».totalLength_le_seven_fifths_iff]
      have hcons : Arxiv.«2607.06396».totalLength (c ::ₘ (C1 + C2)) =
          c.length + Arxiv.«2607.06396».totalLength C1 + Arxiv.«2607.06396».totalLength C2 := by
        simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_add, Multiset.sum_add]
        omega
      rw [hcons]
      omega
  have memZ : ∀ e, e ∈ Z ↔ (e ∈ S ∧ e ∉ T) ∨ (e ∈ T ∧ e ∉ S) := by
    intro e; simp [hZdef, mem_union, mem_sdiff]
  by_cases c1 : 3 * (#S + #T) ≤ 4 * #(S ∪ T)
  · exact finish S T hS hT hSe hTe (fun e he => mem_union.mp he) c1
  by_cases c2 : 3 * (#S + #Z) ≤ 4 * #(S ∪ T)
  · refine finish S Z hS hZ hSe hZe ?_ c2
    intro e he
    rcases mem_union.mp he with hs | ht
    · exact Or.inl hs
    · by_cases hs : e ∈ S
      · exact Or.inl hs
      · exact Or.inr ((memZ e).mpr (Or.inr ⟨ht, hs⟩))
  · refine finish T Z hT hZ hTe hZe ?_ (by omega)
    intro e he
    rcases mem_union.mp he with hs | ht
    · by_cases ht : e ∈ T
      · exact Or.inl ht
      · exact Or.inr ((memZ e).mpr (Or.inl ⟨hs, ht⟩))
    · exact Or.inl ht

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H3

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2.H3 :=
  OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H3.proof
