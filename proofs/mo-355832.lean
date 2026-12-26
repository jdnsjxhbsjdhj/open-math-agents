import OMAStatements.S_mo_355832

theorem OMA.solution : type_of% @OMA.S_mo_355832.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro m hm h
    have h1 := congrFun h m
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, mul_one] at h1
    have h2 := (ZMod.natCast_eq_zero_iff m (m + 1)).mp h1
    have h3 := Nat.le_of_dvd hm h2
    omega
  · intro ι _ A _ htors x
    choose m hm hx using fun i => htors i (x i)
    refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm i), ?_⟩
    funext i
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [Pi.smul_apply, Pi.zero_apply, hc, mul_nsmul, hx i, nsmul_zero]
