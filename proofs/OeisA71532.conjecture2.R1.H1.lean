import OMAReductions.R_OeisA71532_conjecture2_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA71532_conjecture2_R1.H1 := by
  rintro ⟨N, h⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h0, h1⟩ := h n hn
  exact (Real.sqrt_lt' (by exact_mod_cast h0)).2 (by exact_mod_cast h1)
