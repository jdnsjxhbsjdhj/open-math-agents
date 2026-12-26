import OMAReductions.R_oeis_a235920_R1


theorem OMA.solution : OMA.R_oeis_a235920_R1.H1 := by
  refine ⟨fun p hp hq => ?_, fun hunb => ?_⟩
  · rcases hp.eq_two_or_odd with rfl | hodd
    · have h0 : (2 ^ 2 - 1) / 4 - Nat.nth Nat.Prime (2 - 1) = 0 := by omega
      rw [h0] at hq
      exact absurd hq Nat.not_prime_zero
    · have hp2 : 2 ≤ p := hp.two_le
      exact ⟨Nat.odd_iff.mpr hodd, by omega⟩
  · refine Set.infinite_of_forall_exists_gt (fun k => ?_)
    obtain ⟨p, hgt, _, hp, h1, h2⟩ := hunb (max k 3) (le_max_right k 3)
    exact ⟨p, ⟨hp, h1, h2⟩, by omega⟩
