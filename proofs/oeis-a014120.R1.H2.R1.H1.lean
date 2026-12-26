import OMAReductions.R_oeis_a014120_R1_H2_R1
import Mathlib

open OMA.S_oeis_a014120

theorem OMA.solution : OMA.R_oeis_a014120_R1_H2_R1.H1 := by
  constructor
  · intro m hm10
    unfold HasPersistence
    constructor
    · rintro ⟨h21, hall⟩
      refine ⟨by simpa [Function.iterate_succ_apply] using h21, ?_⟩
      intro j hj
      simpa [Function.iterate_succ_apply] using hall (j + 1) (by omega)
    · rintro ⟨h20, hall⟩
      refine ⟨by simpa [Function.iterate_succ_apply] using h20, ?_⟩
      intro j hj
      rcases j with _ | j
      · simpa using hm10
      · simpa [Function.iterate_succ_apply] using hall j (by omega)
  · intro m hm25 hp
    rcases hp with ⟨_, hall⟩
    have h0 : 10 ≤ m := by simpa using hall 0 (by omega)
    have h1 : 10 ≤ f m := by simpa using hall 1 (by omega)
    revert h1
    interval_cases m <;> decide
