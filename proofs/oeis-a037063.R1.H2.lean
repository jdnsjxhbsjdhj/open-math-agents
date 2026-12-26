import OMAReductions.R_oeis_a037063_R1
import Mathlib

-- Step oeis-a037063.R1.H2: hypothesis H2 of reduction oeis-a037063.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_oeis_a037063_R1.H2 := by
  intro n p q ⟨hpP,hpc,hpm⟩ ⟨hqP,hqc,hqm⟩
  rcases lt_trichotomy p q with h | rfl | h
  · exact absurd hpc (hqm p h hpP)
  · rfl
  · exact absurd hqc (hpm q h hqP)
