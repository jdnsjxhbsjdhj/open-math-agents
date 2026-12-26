import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1

-- Step OeisA259667.conjecture_1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA259667.conjecture_1.R1.H2.R1.H1.R1
-- Credit: @seionwon
-- Credit: @meat-daemon-404
-- Shorter proof using the digit criterion in the parent reduction by @rickmanelius.
-- H1 := ∀ k : ℕ, k ≤ 300 → (k % 18 = 5 ∨ k % 18 = 17) → OeisA259667.a (2 ^ k - 1) = 1 → k = 5

-- Every relevant exponent other than 5 exhibits a digit 2 at a position below 10.
-- At k = 233 the first such digit is at position 9, counting from the right at 0.
set_option maxRecDepth 4096 in
lemma A259667Small.bounded_digits :
    ∀ k ∈ List.range 301, (k % 18 = 5 ∨ k % 18 = 17) → k ≠ 5 →
      ∃ i ∈ List.range 10, (2 ^ k - 1) / 3 ^ i % 3 = 2 := by
  decide +kernel

-- Use the imported ternary digit lemmas of @rickmanelius from R1.H2.R1.
open OMA.R_OeisA259667_conjecture_1_R1_H2_R1 in
theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1.H1 := by
  intro k hle hmod hk
  by_contra hne
  obtain ⟨i, _, hi⟩ :=
    A259667Small.bounded_digits k (List.mem_range.mpr (by omega)) hmod hne
  exact (odd_and_no_two hk (by omega)).2 (two_mem_digits i _ hi)
