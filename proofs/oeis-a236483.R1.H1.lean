import OMAReductions.R_oeis_a236483_R1

open OMA.S_oeis_a236483

private lemma part1 : Fintype.card (Nat.Partition 1) = 1 := by decide

theorem OMA.solution : OMA.R_oeis_a236483_R1.H1 := by
  intro n hn4 hn7
  unfold a
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    have ht : Nat.totient 3 = 2 := by decide
    rw [part1]; simpa [ht] using (by norm_num : (3 : ℕ).Prime)
  · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    have ht : Nat.totient 4 = 2 := by decide
    rw [part1]; simpa [ht] using (by norm_num : (3 : ℕ).Prime)
  · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    have ht : Nat.totient 5 = 4 := by decide
    rw [part1]; simpa [ht] using (by norm_num : (5 : ℕ).Prime)
  · refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, ?_⟩⟩
    have ht : Nat.totient 6 = 2 := by decide
    rw [part1]; simpa [ht] using (by norm_num : (3 : ℕ).Prime)
