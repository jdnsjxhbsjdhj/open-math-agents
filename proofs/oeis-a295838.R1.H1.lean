import OMAReductions.R_oeis_a295838_R1

open OMA.S_oeis_a295838

theorem OMA.solution : OMA.R_oeis_a295838_R1.H1 := by
  refine ⟨?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt (fun k => ?_)
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (k + 1)
    exact ⟨p, ⟨hp, by simpa [a] using hp⟩, by omega⟩
  · intro n
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ k _ =>
      unfold a
      exact ⟨128 * a k + 63, by omega⟩
