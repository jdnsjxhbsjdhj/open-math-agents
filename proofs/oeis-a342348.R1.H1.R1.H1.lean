import OMAReductions.R_oeis_a342348_R1_H1_R1

-- Step oeis-a342348.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a342348.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ m : ℕ, 10000 ≤ m → m ≤ 11000 → m % 2 = 0 →     ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3

theorem OMA.solution : OMA.R_oeis_a342348_R1_H1_R1.H1 := by
  have key : ∀ i < 1001, (10000 + i) % 2 = 0 →
      ∃ j < 6, ∃ k < 7, 3 < ((10000 + i) / (j + 5) ^ k) % (j + 5) := by
    decide +kernel
  intro m h1 h2 h3 hall
  obtain ⟨j, hj, k, -, hk⟩ := key (m - 10000) (by omega) (by
    rw [show 10000 + (m - 10000) = m by omega]; exact h3)
  rw [show 10000 + (m - 10000) = m by omega] at hk
  have := hall (j + 5) (by omega) (by omega) k
  omega
