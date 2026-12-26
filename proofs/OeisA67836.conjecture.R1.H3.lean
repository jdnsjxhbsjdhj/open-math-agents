import OMAReductions.R_OeisA67836_conjecture_R1
import Mathlib

-- Step OeisA67836.conjecture.R1.H3: hypothesis H3 of reduction OeisA67836.conjecture.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_OeisA67836_conjecture_R1.H3 := by
  intro m p hp hprime hmin
  have h2 := hp.two_le
  have hl := OeisA67836.leastPrimeAbove_eq _ _ (by omega) hprime hmin
  change (OeisA67836.state (m + 1)).term = p
  simp only [OeisA67836.state, hl]
  omega
