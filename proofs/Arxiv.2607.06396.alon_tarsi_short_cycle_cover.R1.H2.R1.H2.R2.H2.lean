import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H2_R2.H2 := by
  intro V _ _ G A B _ _ _ hsup heven hsize CA hCA hLA
  obtain ⟨CB, hCB, hLB⟩ :=
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.veblen _ B rfl heven
  obtain ⟨C, hC, hL⟩ := join_covers hsup hCA hCB
  exact ⟨C, hC, by omega⟩
