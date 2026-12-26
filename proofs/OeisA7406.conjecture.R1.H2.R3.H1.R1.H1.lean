import OMAReductions.R_OeisA7406_conjecture_R1_H2_R3_H1_R1

-- Step OeisA7406.conjecture.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction OeisA7406.conjecture.R1.H2.R3.H1.R1
-- Credit: @Survex
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → 17000 < p → ∀ t : ℕ, 0 < t → t < p → ¬ p^3 ∣ OeisA7406.a t
-- Vacuous: p ≤ 300 and 17000 < p cannot both hold.

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R3_H1_R1.H1 := by
  unfold OMA.R_OeisA7406_conjecture_R1_H2_R3_H1_R1.H1
  intro p hp _ hp2
  omega
