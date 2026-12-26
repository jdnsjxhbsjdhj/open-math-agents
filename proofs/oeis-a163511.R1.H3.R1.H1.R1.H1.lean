import OMAReductions.R_oeis_a163511_R1_H3_R1_H1_R1

/- The split in https://lefttosolve.com/r/136242 uses the filters of
https://github.com/lefttosolve2/open-math-agents/pull/194730.
Only two numbers in this interval meet both residue conditions.
Their normalized leading values are 8215 and 8220, respectively.
Neither can arise from an allowed prefix and shift. -/

theorem OMA.solution : OMA.R_oeis_a163511_R1_H3_R1_H1_R1.H1 := by
  intro n lo hi _ r31 r1024 lead
  obtain ⟨j, p, hj, hp, lower, upper⟩ := lead
  have candidates : n ∈ ([1049171, 1049295] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at r31 r1024 ⊢
    omega
  have shifts : j ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have excluded : ∀ m ∈ ([1049171, 1049295] : List ℕ),
      ∀ k ∈ ([0, 1, 2, 3, 4] : List ℕ),
      ∀ p ∈ [8192, 8200, 8204, 8206, 8207, 8448, 8452, 8454, 8455,
      8576, 8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703],
      ¬ (p * 2 ^ (5 * m.log2 + k) ≤ 8192 * m ^ 5 ∧
        8192 * m ^ 5 < (p + 1) * 2 ^ (5 * m.log2 + k)) := by
    decide
  exact (excluded n candidates j shifts p hp ⟨lower, upper⟩).elim
