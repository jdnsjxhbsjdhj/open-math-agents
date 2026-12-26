import OMAReductions.R_opg_small_universal_point_sets_for_planar_graphs_R1
import Mathlib

-- Step opg-small-universal-point-sets-for-planar-graphs.R1.H1: hypothesis H1 of reduction opg-small-universal-point-sets-for-planar-graphs.R1
-- Credit: @muhuuh
-- The natural constants C, N of the core give the real constant C and "eventually" means n ≥ N.

open Filter

theorem OMA.solution : OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1.H1 := by
  rintro ⟨C, N, h⟩
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact_mod_cast h n hn
