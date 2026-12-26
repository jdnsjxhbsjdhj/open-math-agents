import OMAStatements.S_mo_229228

open OMA.S_mo_229228

theorem OMA.solution : type_of% @OMA.S_mo_229228.main := by
  constructor
  · intro p n hp hn
    let q : ℤ_[p] := (p : ℤ_[p]) ^ n
    change (∃ a : ℤ_[p], 1 = 1 + q * a) ∧
      (∀ x : ℤ_[p], (∃ a, x = 1 + q * a) →
        IsUnit x ∧ ‖x‖ = 1 ∧ (∃ b, x.inv = 1 + q * b)) ∧
      (∀ x : ℤ_[p], (∃ a, x = 1 + q * a) → ∀ y : ℤ_[p],
        (∃ b, y = 1 + q * b) → ∃ c, x * y = 1 + q * c)
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · rintro x ⟨a, rfl⟩
      have hsmall : ‖q * a‖ < 1 := by
        have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
        have hp0 : 0 < (p : ℝ) := by positivity
        have hpn : 0 < n := by omega
        have ha := PadicInt.norm_le_one a
        rw [norm_mul]
        change ‖(p : ℤ_[p]) ^ n‖ * ‖a‖ < 1
        rw [norm_pow, PadicInt.norm_p]
        have hpow : (p : ℝ)⁻¹ ^ n < 1 :=
          pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp') hpn.ne'
        exact (mul_le_of_le_one_right (by positivity) ha).trans_lt hpow
      have hnorm : ‖1 + q * a‖ = 1 := by
        rw [PadicInt.norm_add_eq_max_of_ne, norm_one, max_eq_left hsmall.le]
        simpa using hsmall.ne'
      have hu : IsUnit (1 + q * a) := PadicInt.isUnit_iff.mpr hnorm
      refine ⟨hu, hnorm, -(a * (1 + q * a).inv), ?_⟩
      have hinv : (1 + q * a) * (1 + q * a).inv = 1 :=
        PadicInt.mul_inv hnorm
      linear_combination hinv
    · rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
      exact ⟨a + b + q * a * b, by ring⟩
  · intro R _ u
    have hs : Function.Surjective (Polynomial.evalRingHom u) := by
      intro r
      exact ⟨Polynomial.C r, by simp⟩
    have hk (v : R) : RingHom.ker (Polynomial.evalRingHom v) =
        Ideal.span {Polynomial.X - Polynomial.C v} := by
      ext f
      rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]
      rfl
    refine ⟨hs, hk u, ?_, ?_⟩
    · rw [← hk u]
      exact ⟨RingHom.quotientKerEquivOfSurjective hs⟩
    · intro v hne hm
      rw [← hk v, RingHom.mem_ker] at hm
      exact hne (sub_eq_zero.mp (by simpa using hm : v - u = 0)).symm
