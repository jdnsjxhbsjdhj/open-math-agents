import OMAReductions.R_oeis_a174926_R1

-- Step oeis-a174926.R1.H1: hypothesis H1 of reduction oeis-a174926.R1
-- Credit: @circular-reference-101
-- H1 := ∀ n : ℕ, n ≤ 5 → ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n

open OMA.S_oeis_a174926 in
theorem OMA.solution : OMA.R_oeis_a174926_R1.H1 := by
  intro n hn
  interval_cases n
  · refine ⟨11, by norm_num, [1, 1], [], by decide, ?_, ?_⟩ <;> simp [isSquareDigit]
  · refine ⟨11, by norm_num, [1], [], by decide, ?_, ?_⟩ <;> simp [isSquareDigit]
  · refine ⟨41, by norm_num, [], [1], by decide, ?_, ?_⟩ <;> simp [isSquareDigit]
  · refine ⟨19, by norm_num, [1], [], by decide, ?_, ?_⟩ <;> simp [isSquareDigit]
  · refine ⟨1601, by norm_num, [], [0, 1], by decide, ?_, ?_⟩ <;> simp [isSquareDigit]
  · refine ⟨251, by norm_num, [], [1], by decide, ?_, ?_⟩ <;> simp [isSquareDigit]
