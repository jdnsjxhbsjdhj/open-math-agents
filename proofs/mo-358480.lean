import OMAStatements.S_mo_358480

open OMA.S_mo_358480 Finset

theorem OMA.solution : type_of% @OMA.S_mo_358480.main := by
  refine ⟨?_, fun p _ k m => padicNorm.dvd_iff_norm_le.1 ⟨p - 1, by push_cast; ring⟩, fun k₁ k₂ h => ?_, fun p r n hp hn => ⟨fun h => ?_, ?_⟩⟩
  · intro p m n k₁ k₂ hp h1 h2 ⟨t, ht⟩
    refine Nat.ModEq.sum fun d hd => ?_
    rw [show k₂ - 1 = k₁ - 1 + (p ^ (m + 1)).totient * t by rw [Nat.totient_prime_pow_succ hp, mul_comm (p ^ m)]; omega, pow_add d, pow_mul]
    simpa using ((Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.2 (mem_filter.1 hd).2).symm.pow_right _)).pow t).symm.mul_left (d ^ (k₁ - 1))
  · have h := Int.one_le_abs (sub_ne_zero.2 h)
    exact ⟨by exact_mod_cast h, by rw [← Int.cast_sub, Complex.norm_intCast]; exact_mod_cast h⟩
  · rw [sigmaP, filter_true_of_mem (p := (¬p ∣ ·)) fun d hd g => h (dvd_trans g (Nat.dvd_of_mem_divisors hd))]
  · rintro ⟨c, rfl⟩
    rw [Nat.mul_div_cancel_left _ hp.pos, sigmaP, ← sum_filter_not_add_sum_filter (p * c).divisors (p ∣ ·), mul_sum]
    congr 1
    refine (sum_bij (fun e _ => p * e) (fun e he => ?_) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h) (fun d hd => ?_) fun e _ => (mul_pow p e r).symm).symm
    · simp_all [mul_dvd_mul_left, hp.ne_zero]
    · obtain ⟨t, rfl⟩ := (mem_filter.1 hd).2
      exact ⟨t, by simp_all [Nat.mul_dvd_mul_iff_left hp.pos], rfl⟩
