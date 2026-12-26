import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi h180 h8 sieve _
  -- Each possible start fails one of the given small-order tests.
  have hm : m = 100003 ∨ m = 100363 ∨ m = 100723 := by
    have hl : 555 ≤ m / 180 := by omega
    have hu : m / 180 ≤ 560 := by omega
    interval_cases m / 180 <;> omega
  rcases hm with rfl | rfl | rfl
  · have := sieve 4 (by decide) (17, 8) (by decide) (by decide)
    contradiction
  · have := sieve 3 (by decide) (29, 28) (by decide) (by decide)
    contradiction
  · have := sieve 2 (by decide) (11, 10) (by decide) (by decide)
    contradiction
