import OMAStatements.S_mo_286482

theorem OMA.solution : type_of% @OMA.S_mo_286482.main := by
  refine ⟨fun k d f g => ⟨by simp [mul_pow, Finset.prod_mul_distrib],
    fun z => by simp [← pow_mul, pow_two, Finset.prod_pow_eq_pow_sum]⟩,
    fun n hn ζ w hζ => by
      simpa [Polynomial.eval_prod] using
        (congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hn (rfl : w ^ n = _))).symm,
    fun _ _ P h r t hs h0 => Fin.induction (motive := fun i => P (t i)) h0 (fun i => h _ _ (hs i)) _,
    fun _ _ _ => by intros; exact (Module.finrank_mul_finrank _ _ _).symm⟩
