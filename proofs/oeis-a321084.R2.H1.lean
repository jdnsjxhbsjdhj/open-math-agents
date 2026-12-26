import OMAReductions.R_oeis_a321084_R2

-- Step oeis-a321084.R2.H1
-- Credit: @qwe75983

open OMA.S_oeis_a321084

theorem OMA.solution : OMA.R_oeis_a321084_R2.H1 := by
  intro n hn
  have hd : 2 ∣ S n := by
    unfold S
    refine Finset.dvd_sum fun i _ => dvd_pow_self 2 ?_
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.prime_nth_prime i).one_lt)
  refine ⟨Nat.mod_eq_zero_of_dvd hd, Nat.le_of_dvd ?_ hd⟩
  unfold S
  exact Finset.sum_pos (fun _ _ => pow_pos (by decide) _) (Finset.nonempty_range_iff.mpr hn.ne')
