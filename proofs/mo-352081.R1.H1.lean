import OMAReductions.R_mo_352081_R1

open scoped BigOperators
open Filter OMA.S_mo_352081

theorem OMA.solution : OMA.R_mo_352081_R1.H1 := by
  have hnn : ∀ N : ℕ, 0 ≤ ∏ n ∈ Finset.Icc 1 N, factor n := by
    intro N
    refine Finset.prod_nonneg (fun n _ => ?_)
    unfold factor
    exact abs_nonneg _
  refine ⟨hnn, fun B hB0 hle => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB0 ?_ ?_
  · exact Eventually.of_forall hnn
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact hle N hN
