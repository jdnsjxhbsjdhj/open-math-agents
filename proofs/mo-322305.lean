import OMAStatements.S_mo_322305

theorem OMA.solution : type_of% @OMA.S_mo_322305.main := by
  refine ⟨?_, ?_⟩
  · intro D t t₀ k h hle hsum p hp
    have hle' : ∀ i ∈ Finset.range (k + 1), h t i (k - i) ≤ h t₀ i (k - i) :=
      fun i hi => hle i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    exact (Finset.sum_eq_sum_iff_of_le hle').mp hsum p
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
  · intro D _ _ h hloc t t₀ p q
    exact (hloc p q).apply_eq_of_preconnectedSpace t t₀
