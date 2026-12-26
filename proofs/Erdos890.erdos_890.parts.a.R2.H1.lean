import OMAReductions.R_Erdos890_erdos_890_parts_a_R2
import Mathlib

open Filter Finset

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_a_R2.H1 := by
  intro h k hk
  apply liminf_le_of_frequently_le'
  rw [frequently_atTop]
  intro N
  rcases h k hk N with ⟨n, hn, hs⟩
  exact ⟨n, hn, by exact_mod_cast hs⟩
