import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2.H1 := by
  intro V _ _ G A B _ _ _ hd hsup CA CB hCA hLA hCB hLB
  obtain ⟨C, hC, hL⟩ := join_covers hsup hCA hCB
  have hsize := sup_card hsup hd
  exact ⟨C, hC, by omega⟩

