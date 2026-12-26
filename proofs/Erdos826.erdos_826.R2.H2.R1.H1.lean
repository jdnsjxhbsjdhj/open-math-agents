import OMAReductions.R_Erdos826_erdos_826_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos826_erdos_826_R2_H2_R1.H1 := by
  intro m
  rw [ArithmeticFunction.sigma_zero_apply, two_mul]
  let S := m.divisors.filter (fun d : ℕ => d * d ≤ m)
  have cover : m.divisors ⊆ S ∪ S.image (fun d => m / d) := by
    intro d hd
    apply Finset.mem_union.mpr
    by_cases h : d * d ≤ m
    · exact Or.inl (Finset.mem_filter.mpr ⟨hd, h⟩)
    right
    obtain ⟨⟨q, eq⟩, hm⟩ := Nat.mem_divisors.mp hd
    refine Finset.mem_image.mpr ⟨q, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      have hqd : q ≤ d := by
        by_contra! hl
        exact h (eq.symm ▸ Nat.mul_le_mul_left d hl.le)
      exact ⟨Nat.mem_divisors.mpr ⟨⟨d, eq.trans (Nat.mul_comm d q)⟩, hm⟩,
        (Nat.mul_le_mul_right q hqd).trans_eq eq.symm⟩
    · rw [eq] at hm ⊢
      exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (right_ne_zero_of_mul hm))
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
