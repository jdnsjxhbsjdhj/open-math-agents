import OMAStatements.S_mo_135060

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_135060.main := by
  constructor
  · intro c hc
    have hinj : ∀ p : ℂ[X], derivative p - C c * p = 0 → p = 0 := by
      intro p hp
      by_contra h
      have e : derivative p = C c * p := sub_eq_zero.mp hp
      have h1 := degree_derivative_lt h
      rw [e, degree_C_mul hc] at h1
      exact lt_irrefl _ h1
    have hsurj : ∀ q : ℂ[X], ∃ p : ℂ[X], derivative p - C c * p = q := by
      have key : ∀ n : ℕ, ∀ q : ℂ[X], q.natDegree ≤ n → ∃ p : ℂ[X], derivative p - C c * p = q := by
        have hC : C c * C c⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
        intro n
        induction n with
        | zero =>
          intro q hq
          refine ⟨-(C c⁻¹ * q), ?_⟩
          have hd : derivative q = 0 := derivative_of_natDegree_zero (Nat.le_zero.mp hq)
          rw [derivative_neg, derivative_C_mul, hd]
          linear_combination q * hC
        | succ n ih =>
          intro q hq
          have hd : (C c⁻¹ * derivative q).natDegree ≤ n :=
            le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_derivative_le q) (by omega))
          obtain ⟨r, hr⟩ := ih _ hd
          refine ⟨-(C c⁻¹ * q) + r, ?_⟩
          rw [derivative_add, derivative_neg, derivative_C_mul]
          linear_combination hr + q * hC
      intro q
      exact key _ q le_rfl
    refine ⟨⟨fun p q h => ?_, hsurj⟩, fun f hf => ?_, fun g hg => ?_⟩
    · have h' : derivative p - C c * p = derivative q - C c * q := h
      refine sub_eq_zero.mp (hinj _ ?_)
      rw [derivative_sub]
      linear_combination h'
    · have hexp : ∀ z, HasDerivAt (fun z => Complex.exp (c * z)) (c * Complex.exp (c * z)) z := by
        intro z
        have := ((hasDerivAt_id z).const_mul c).cexp
        simpa [mul_comm] using this
      constructor
      · intro h
        have hm : ∀ z, HasDerivAt (fun z => f z * Complex.exp (-(c * z))) 0 z := by
          intro z
          have h2 : HasDerivAt (fun z => Complex.exp (-(c * z))) (-c * Complex.exp (-(c * z))) z := by
            have := (((hasDerivAt_id z).const_mul c).neg).cexp
            simpa [mul_comm] using this
          have := (hf z).hasDerivAt.mul h2
          refine this.congr_deriv ?_
          have e : deriv f z = c * f z := sub_eq_zero.mp (h z)
          rw [e]
          ring
        refine ⟨f 0, fun z => ?_⟩
        have hconst := is_const_of_deriv_eq_zero (fun z => (hm z).differentiableAt)
          (fun z => (hm z).deriv) z 0
        simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at hconst
        rw [← hconst, mul_assoc, ← Complex.exp_add]
        simp
      · rintro ⟨b, hb⟩ z
        have e : f = fun z => b * Complex.exp (c * z) := funext hb
        rw [e, ((hexp z).const_mul b).deriv]
        ring
    · have hw : Differentiable ℂ (fun z => Complex.exp (-(c * z)) * g z) :=
        ((differentiable_id.const_mul c).neg.cexp).mul hg
      obtain ⟨F, hF⟩ := hw.isExactOn_univ
      have hF' : ∀ z, HasDerivAt F (Complex.exp (-(c * z)) * g z) z := fun z => hF z (Set.mem_univ z)
      have hfd : ∀ z, HasDerivAt (fun z => Complex.exp (c * z) * F z)
          (c * (Complex.exp (c * z) * F z) + g z) z := by
        intro z
        have h1 : HasDerivAt (fun z => Complex.exp (c * z)) (c * Complex.exp (c * z)) z := by
          have := ((hasDerivAt_id z).const_mul c).cexp
          simpa [mul_comm] using this
        refine (h1.mul (hF' z)).congr_deriv ?_
        have : Complex.exp (c * z) * Complex.exp (-(c * z)) = 1 := by
          rw [← Complex.exp_add]; simp
        linear_combination g z * this
      refine ⟨fun z => Complex.exp (c * z) * F z, fun z => (hfd z).differentiableAt, fun z => ?_⟩
      rw [(hfd z).deriv]
      ring
  · intro a
    constructor
    · constructor
      · rintro ⟨p, hp, h⟩
        have : ∃ n, p.coeff n ≠ 0 := by
          by_contra hh
          push Not at hh
          apply hp
          ext n
          simpa using hh n
        obtain ⟨n, hn⟩ := this
        refine ⟨n, ?_⟩
        have := (mul_eq_zero.mp (h n)).resolve_right hn
        exact (sub_eq_zero.mp this).symm
      · rintro ⟨n, rfl⟩
        refine ⟨LaurentPolynomial.T n, ?_, fun m => ?_⟩
        · exact (LaurentPolynomial.isUnit_T n).ne_zero
        · by_cases h : m = n
          · subst h; simp
          · have : (LaurentPolynomial.T n : LaurentPolynomial ℂ).coeff m = 0 := by
              show (AddMonoidAlgebra.single n (1 : ℂ)).coeff m = 0
              rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm h)]
            rw [this, mul_zero]
    · constructor
      · rintro ⟨f, hf, ⟨z₀, hz₀, hfz⟩, h⟩
        -- pull back along the exponential map
        have hg : ∀ w, HasDerivAt (fun w => f (Complex.exp w)) (a * f (Complex.exp w)) w := by
          intro w
          have hne := Complex.exp_ne_zero w
          have hd : DifferentiableAt ℂ f (Complex.exp w) :=
            hf.differentiableAt (isOpen_compl_singleton.mem_nhds hne)
          have := hd.hasDerivAt.comp w (Complex.hasDerivAt_exp w)
          refine this.congr_deriv ?_
          rw [mul_comm]
          exact h _ hne
        have hm : ∀ w, HasDerivAt (fun w => f (Complex.exp w) * Complex.exp (-(a * w))) 0 w := by
          intro w
          have h2 : HasDerivAt (fun w => Complex.exp (-(a * w))) (-a * Complex.exp (-(a * w))) w := by
            have := (((hasDerivAt_id w).const_mul a).neg).cexp
            simpa [mul_comm] using this
          exact ((hg w).mul h2).congr_deriv (by ring)
        have hconst := is_const_of_deriv_eq_zero (fun w => (hm w).differentiableAt)
          (fun w => (hm w).deriv)
        have h1 := hconst (Complex.log z₀) (Complex.log z₀ + 2 * Real.pi * Complex.I)
        have hper : Complex.exp (Complex.log z₀ + 2 * Real.pi * Complex.I) = z₀ := by
          rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_log hz₀]
        rw [hper, Complex.exp_log hz₀] at h1
        have h2 := mul_left_cancel₀ hfz h1
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
        refine ⟨n, ?_⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        have : (a - (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by linear_combination hn
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hpi)
      · rintro ⟨n, rfl⟩
        refine ⟨fun z => z ^ n, fun z hz => ?_, ⟨1, one_ne_zero, by simp⟩, fun z hz => ?_⟩
        · exact (differentiableAt_zpow.mpr (Or.inl hz)).differentiableWithinAt
        · rw [deriv_zpow]
          have : z ^ n = z ^ (n - 1) * z := by
            rw [← zpow_add_one₀ hz]; congr 1; omega
          show z * ((n : ℂ) * z ^ (n - 1)) = (n : ℂ) * z ^ n
          rw [this]; ring
