import OMAStatements.S_mo_429383

/-!
Source: https://mathoverflow.net/questions/429383
Credit: @Kay0k1

Rank one model (G = SL2). H_*(Gr) is a polynomial algebra on one primitive class x (the homology of the loop space of S^3), so the cup product on the dual is binomial convolution of the values on the powers x^n. With d_n the basis dual to x^n: d_a d_b = binom(a+b, a) d_(a+b), the n-th power of e = d_1 equals n! d_n, hence the pairing of e^n with x^m is n! when n = m and zero otherwise. Over the integers no integer multiple of e^n equals d_n for n >= 2, so integrally the cohomology is the divided power algebra and not Z[e].

Caveats: rank one only. The identifications of x^n with Schubert classes and of e with the principal nilpotent of the dual Lie algebra are topological and representation theoretic inputs that are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429383.main := by
  intro cv hcv
  have mult : ∀ (R : Type) [CommRing R] (a b : ℕ),
      cv R (Pi.single a 1) (Pi.single b 1) = ((a + b).choose a) • Pi.single (a + b) 1 := by
    intro R _ a b
    funext n
    simp only [hcv, Pi.smul_apply]
    rw [Finset.sum_eq_single a]
    · by_cases h : n = a + b
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, smul_zero]
        by_cases ha : a ≤ n
        · rw [Pi.single_eq_of_ne (show n - a ≠ b by omega), mul_zero, mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, zero_mul, mul_zero]
    · intro h
      rw [Finset.mem_range] at h
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have smul_conv : ∀ (R : Type) [CommRing R] (c : ℕ) (f g : ℕ → R), cv R f (c • g) = c • cv R f g := by
    intro R _ c f g
    funext n
    simp only [hcv, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have pow : ∀ (R : Type) [CommRing R] (n : ℕ),
      (cv R (Pi.single 1 1))^[n] (Pi.single 0 1) = n.factorial • Pi.single n 1 := by
    intro R _ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, smul_conv, mult, smul_smul, add_comm 1 n,
        Nat.choose_one_right, Nat.factorial_succ, mul_comm]
  refine ⟨mult, ?_, ?_⟩
  · intro R _ n m
    rw [pow]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  · intro n hn c h
    rw [pow] at h
    have := congrFun h n
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, smul_eq_mul] at this
    have d : (n.factorial : ℤ) ∣ 1 := ⟨c, by rw [mul_comm]; exact this.symm⟩
    have le := Int.le_of_dvd one_pos d
    have two : 2 ≤ n.factorial := le_trans hn (Nat.self_le_factorial n)
    omega
