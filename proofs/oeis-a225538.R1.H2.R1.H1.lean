import OMAReductions.R_oeis_a225538_R1_H2_R1
import Mathlib

open OMA.S_oeis_a225538

theorem OMA.solution : OMA.R_oeis_a225538_R1_H2_R1.H1 := by
  have v0 : step^[0] 8877 = 8877 := rfl
  have v1 : step^[1] 8877 = 17666 := by rw [Function.iterate_succ_apply', v0]; decide
  have v2 : step^[2] 8877 = 94338 := by rw [Function.iterate_succ_apply', v1]; decide
  have v3 : step^[3] 8877 = 187688 := by rw [Function.iterate_succ_apply', v2]; decide
  have v4 : step^[4] 8877 = 1174470 := by rw [Function.iterate_succ_apply', v3]; decide
  have v5 : step^[5] 8877 = 2919182 := by rw [Function.iterate_succ_apply', v4]; decide
  have v6 : step^[6] 8877 = 6738375 := by rw [Function.iterate_succ_apply', v5]; decide
  have v7 : step^[7] 8877 = 13476752 := by rw [Function.iterate_succ_apply', v6]; decide
  have v8 : step^[8] 8877 = 49244184 := by rw [Function.iterate_succ_apply', v7]; decide
  have v9 : step^[9] 8877 = 107388479 := by rw [Function.iterate_succ_apply', v8]; decide
  have v10 : step^[10] 8877 = 192272181 := by rw [Function.iterate_succ_apply', v9]; decide
  have v11 : step^[11] 8877 = 473544473 := by rw [Function.iterate_succ_apply', v10]; decide
  have v12 : step^[12] 8877 = 947989848 := by rw [Function.iterate_succ_apply', v11]; decide
  have v13 : step^[13] 8877 = 1896979598 := by rw [Function.iterate_succ_apply', v12]; decide
  have v14 : step^[14] 8877 = 11856776580 := by rw [Function.iterate_succ_apply', v13]; decide
  intro k hk
  interval_cases k
  · rw [v0]; unfold IsPal; decide
  · rw [v1]; unfold IsPal; decide
  · rw [v2]; unfold IsPal; decide
  · rw [v3]; unfold IsPal; decide
  · rw [v4]; unfold IsPal; decide
  · rw [v5]; unfold IsPal; decide
  · rw [v6]; unfold IsPal; decide
  · rw [v7]; unfold IsPal; decide
  · rw [v8]; unfold IsPal; decide
  · rw [v9]; unfold IsPal; decide
  · rw [v10]; unfold IsPal; decide
  · rw [v11]; unfold IsPal; decide
  · rw [v12]; unfold IsPal; decide
  · rw [v13]; unfold IsPal; decide
  · rw [v14]; unfold IsPal; decide
