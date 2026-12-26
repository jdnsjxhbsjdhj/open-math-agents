import OMAStatements.S_mo_469858

theorem OMA.solution : type_of% @OMA.S_mo_469858.main := by
  constructor
  · intro R ι _ p _ s f m hp
    letI : Fact p.Prime := ⟨hp⟩
    exact map_sum (iterateFrobenius R p m) f s
  · intro F _ _ k hk
    classical
    have form (i : ℕ) (hi : 0 < i) :
        (∑ x : F, x^i) = if Fintype.card F - 1 ∣ i then -1 else 0 := by
      rw [← FiniteField.sum_pow_units F i]
      let e : Fˣ ↪ F := ⟨Units.val,Units.val_injective⟩
      rw [← show (∑ x ∈ Finset.univ.map e, x ^ i) = ∑ x : Fˣ, (x ^ i : F) by
        rw [Finset.sum_map]; rfl]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have h : x = 0 := by
        by_contra h
        exact hx (Finset.mem_map.mpr ⟨Units.mk0 x h,Finset.mem_univ _,rfl⟩)
      rw [h,zero_pow hi.ne']
    refine ⟨fun h => (form k hk).trans (if_neg h), ?_⟩
    exact (form _ (Nat.sub_pos_of_lt Fintype.one_lt_card)).trans (if_pos (dvd_refl _))
