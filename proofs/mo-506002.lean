import OMAStatements.S_mo_506002

theorem OMA.solution : type_of% @OMA.S_mo_506002.main := by
  intro p hp Γ
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn
    dsimp only [Γ]
    rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_Ico_succ_top hn, pow_succ]
    split_ifs <;> ring
  · intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [Γ]
    push_cast
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact mt (ZMod.natCast_eq_zero_iff k p).mp (Finset.mem_filter.mp hk).2
  · have hf : ((Finset.Ico 1 p).filter fun k => ¬ p ∣ k) = Finset.Ico 1 p := by
      apply Finset.filter_true_of_mem
      intro k hk
      obtain ⟨a,b⟩ := Finset.mem_Ico.mp hk
      exact Nat.not_dvd_of_pos_of_lt a b
    have ht : (∏ k ∈ Finset.Ico 1 p, k) = (p-1).factorial := by
      simpa only [Nat.sub_add_cancel hp.pos] using Finset.prod_Ico_id_eq_factorial (p-1)
    dsimp only [Γ]
    rw [hf]
    push_cast
    have he := congrArg (fun n : ℕ => (n : ZMod p)) ht
    push_cast at he
    rw [he, ZMod.wilsons_lemma p]
    rcases hp.eq_two_or_odd with rfl | h
    · norm_num
      rfl
    · rw [(Nat.odd_iff.mpr h).neg_one_pow]
      ring
