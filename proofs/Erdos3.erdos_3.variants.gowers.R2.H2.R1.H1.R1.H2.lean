import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1_H1_R1.H2 := by
  intro k N hk hN
  have bound (A : Finset ℕ) (h : A ⊆ Finset.Icc 1 N) : A.card ≤ N := by
    simpa [Nat.card_Icc] using Finset.card_le_card h
  constructor
  · let sizes : Set ℕ := {Finset.card A | (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
        (_ : (A : Set ℕ).IsAPOfLengthFree k)}
    have ne : sizes.Nonempty := by
      refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
      rw [Finset.coe_empty]
      intro t ht hap
      rw [Set.eq_empty_of_subset_empty ht] at hap
      exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega)) hap).elim
    have bd : BddAbove sizes := by
      refine ⟨N, ?_⟩
      rintro _ ⟨A, hA, _, rfl⟩
      exact bound A hA
    obtain ⟨A, hA, free, he⟩ := Nat.sSup_mem ne bd
    exact ⟨A, ⟨hA, free⟩, he⟩
  · intro A hA
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < N)).2
    rw [one_mul]
    exact_mod_cast bound A hA.1
