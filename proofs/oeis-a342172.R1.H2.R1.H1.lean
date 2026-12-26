import OMAReductions.R_oeis_a342172_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a342172_R1_H2_R1.H1 := by
  intro n hn5 hn7
  interval_cases n
  · refine ⟨1, by decide, fun l hl hne => ?_⟩
    interval_cases l <;> first | contradiction | decide +kernel
  · refine ⟨2, by decide, fun l hl hne => ?_⟩
    interval_cases l <;> first | contradiction | decide +kernel
  · refine ⟨2, by decide, fun l hl hne => ?_⟩
    interval_cases l <;> first | contradiction | decide +kernel
