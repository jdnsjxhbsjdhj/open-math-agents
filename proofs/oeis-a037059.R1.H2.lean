import OMAReductions.R_oeis_a037059_R1
import Mathlib

-- Step oeis-a037059.R1.H2: hypothesis H2 of reduction oeis-a037059.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_oeis_a037059_R1.H2 := by
  intro n p q ⟨hpP, hpc, hpm⟩ ⟨hqP, hqc, hqm⟩
  apply le_antisymm <;> (by_contra h; first | exact hpm q (by omega) hqP hqc | exact hqm p (by omega) hpP hpc)
