import OMAReductions.R_oeis_a240775_R1

-- Witnesses from @jhkchan.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a240775.R1.H2.lean#L3-L29 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a240775_R1.H2 := by
  intro n _ h
  have reps {r : ℕ} (hr : n % 7 = r) : ∃ k, n = 7 * k + r := ⟨n / 7, by omega⟩
  rcases h with h | h | h
  case' inl =>
    obtain ⟨k, rfl⟩ := reps h
    refine ⟨2 * (7 * k + 3), 2 * k + 1, 2 * (7 * k + 3) * (2 * k + 1), ?_, ?_, ?_, ?_⟩
  case' inr.inl =>
    obtain ⟨k, rfl⟩ := reps h
    refine ⟨2 * (7 * k + 5), 2 * (k + 1), (7 * k + 5) * (k + 1), ?_, ?_, ?_, ?_⟩
  case' inr.inr =>
    obtain ⟨k, rfl⟩ := reps h
    refine ⟨2 * (7 * k + 6), 2 * (k + 1), 2 * (7 * k + 6) * (k + 1), ?_, ?_, ?_, ?_⟩
  all_goals first | positivity | push_cast; field_simp; ring
