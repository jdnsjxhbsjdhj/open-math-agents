import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos358_erdos_358_variants_prime_set_R1_H2_R1.H1 := by
  intro D F k d h
  calc
    _ ≤ ∑ _n ∈ D, k ^ d := by
      apply Finset.sum_le_sum
      intro n hn
      have hlt : (F n).card < k := by
        by_contra! hle
        obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hle
        exact h n hn s hs hcard
      exact Nat.pow_le_pow_left hlt.le d
    _ = D.card * k ^ d := by simp
