import OMAStatements.S_mo_404382

open OMA.S_mo_404382

theorem OMA.solution : type_of% @OMA.S_mo_404382.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d b
    constructor
    · exact Finset.sum_filter_add_sum_filter_not _ _ _
    · unfold bEven bOdd
      push_cast
      rw [Finset.sum_filter, Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : Even k.val
      all_goals simp [neg_one_pow_eq_ite, hk]
  · intro g hg
    dsimp only
    have he : bEven (![1, 2 * g, 1] : Fin 3 → ℕ) = 2 := by
      unfold bEven
      rw [Finset.sum_filter, Fin.sum_univ_three]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have ho : bOdd (![1, 2 * g, 1] : Fin 3 → ℕ) = 2 * g := by
      unfold bOdd
      rw [Finset.sum_filter, Fin.sum_univ_three]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [he, ho]
    exact ⟨rfl, rfl, by omega, by push_cast; rfl⟩
  · intro d h
    have row (p : Fin (d + 1)) : h p p ≤ ∑ q, h p q := by
      exact Finset.single_le_sum (fun q _ => Nat.zero_le (h p q)) (Finset.mem_univ p)
    refine ⟨Finset.sum_le_sum (fun p _ => row p), ?_⟩
    rintro ⟨p, q, hpq, hq⟩
    have er : (∑ x ∈ Finset.univ.erase p, h p x) + h p p = ∑ x, h p x :=
      Finset.sum_erase_add _ _ (Finset.mem_univ p)
    have le : h p q ≤ ∑ x ∈ Finset.univ.erase p, h p x :=
      Finset.single_le_sum (fun x _ => Nat.zero_le (h p x))
        (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)
    exact Finset.sum_lt_sum (fun x _ => row x) ⟨p, Finset.mem_univ p, by omega⟩
