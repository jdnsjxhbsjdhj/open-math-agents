import OMAStatements.S_mo_245145

open OMA.S_mo_245145

theorem OMA.solution : type_of% @OMA.S_mo_245145.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro R _ ⟨x, y, hx, hy, hxy⟩ hdom
    letI := hdom
    exact (mul_eq_zero.mp hxy).elim hx hy
  · intro R _ χ A B C hχ hC hmul hdom
    letI := hdom
    have hAB : A - B ≠ 0 := fun h => hχ (by rw [sub_eq_zero.mp h])
    exact (mul_eq_zero.mp hmul).elim hAB hC
  · intro k _ _ hdom
    letI := hdom
    let I : Ideal (MvPolynomial (Fin 2) k) :=
      Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}
    have h0 : Ideal.Quotient.mk I (MvPolynomial.X 0) ≠ 0 := by
      intro hmem
      have hI : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp hmem
      rw [Ideal.mem_span_singleton] at hI
      obtain ⟨p, hp⟩ := hI
      have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : k) else 0)) hp
      simp at hev
    have h1 : Ideal.Quotient.mk I (MvPolynomial.X 1) ≠ 0 := by
      intro hmem
      have hI : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp hmem
      rw [Ideal.mem_span_singleton] at hI
      obtain ⟨p, hp⟩ := hI
      have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 1 then (1 : k) else 0)) hp
      simp at hev
    have hprod : Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (MvPolynomial.X 1) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    exact (mul_eq_zero.mp hprod).elim h0 h1
  · intro R _ χ L hχ
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h, map_zero] at hχ; omega
    · intro h; rw [h, map_one] at hχ; omega
    · intro n hn h
      have h1 : (χ L) ^ n = 1 := by rw [← map_pow, h, map_one]
      have h2 : (2 : ℤ) ≤ (χ L) ^ n := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
          _ ≤ (χ L) ^ n := pow_le_pow_left₀ (by norm_num) hχ n
      omega
