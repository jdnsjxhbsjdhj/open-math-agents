import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2 (totalLength_finset_sum)
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1 (even_set_cover)

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro V _ _ G _ hf
  obtain ⟨F, hF, hFe, hcover, hsize⟩ := hf
  have existence : ∀ i, ∃ D : Multiset (Cycle G),
      (∀ e ∈ F i, ∃ c ∈ D, e ∈ c.edges) ∧ totalLength D ≤ (F i).card :=
    fun i => even_set_cover G (F i) (hF i) (hFe i)
  choose D hD hlen using existence
  refine ⟨∑ i, D i, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    obtain ⟨c, hc, hce⟩ := hD i e hi
    exact ⟨c, Multiset.mem_sum.mpr ⟨i, mem_univ _, hc⟩, hce⟩
  · have hsum : (∑ i, totalLength (D i)) ≤ ∑ i, (F i).card :=
      Finset.sum_le_sum (fun i _ => hlen i)
    rw [totalLength_finset_sum]
    omega
