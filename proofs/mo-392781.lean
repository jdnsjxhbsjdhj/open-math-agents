import OMAStatements.S_mo_392781

open OMA.S_mo_392781

private theorem kink_sin (x : ℝ) :
    Real.sin (4 * Real.arctan x) = 4 * x * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  have h : 0 < 1 + x ^ 2 := by positivity
  have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hsq := Real.sq_sqrt h.le
  rw [show (4 : ℝ) * Real.arctan x = 2 * (2 * Real.arctan x) by ring,
    Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul,
    Real.sin_arctan, Real.cos_arctan]
  field_simp
  linear_combination (-4 * x * (1 - x ^ 2) * (Real.sqrt (1 + x ^ 2) ^ 2 + (1 + x ^ 2)) - 4 * x * (1 + x ^ 2) ^ 2) * hsq

theorem OMA.solution : type_of% @OMA.S_mo_392781.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s1 s2 t1 t2 ω _ _ hp hcont hs hc
    have hi (s : ℝ) (hm : s ∈ Set.uIcc s1 s2) :
        (∫ t in t1..t2, Real.sin (ω s t)) =
          deriv (fun σ => ω σ t2) s - deriv (fun σ => ω σ t1) s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (hp s hm)
        (hcont s hm).intervalIntegrable
    rw [intervalIntegral.integral_congr hi]
    have hfinal := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => ω s t2 - ω s t1)
      (fun s hm => (hs s hm).1.sub (hs s hm).2) hc.intervalIntegrable
    rw [hfinal]
    ring
  · intro w11 w12 w21 w22 h11 h11' h12 h12' h21 h21' h22 h22'
    linarith
  · intro a s t ha
    let z := fun σ τ : ℝ => Real.exp (a * σ + τ / a)
    have ht (σ : ℝ) :
        deriv (fun τ => sgKink a σ τ) t =
          (4 / a) * z σ t / (1 + (z σ t) ^ 2) := by
      have hl : HasDerivAt (fun τ : ℝ => a * σ + τ / a) (1 / a) t :=
        ((hasDerivAt_id t).div_const a).const_add (a * σ)
      have hd := (((Real.hasDerivAt_arctan _).comp t hl.exp).const_mul 4).deriv
      change deriv (fun τ => sgKink a σ τ) t = _ at hd
      rw [hd]
      change 4 * (1 / (1 + (z σ t) ^ 2) * (z σ t * (1 / a))) = _
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [ht]
      have hl : HasDerivAt (fun σ : ℝ => a * σ + t / a) a s := by
        simpa using ((hasDerivAt_id s).const_mul a).add_const (t / a)
      have hz : HasDerivAt (fun σ => z σ t) (z s t * a) s := hl.exp
      have hden : 0 < 1 + (z s t) ^ 2 := by positivity
      have hd := (hz.const_mul (4 / a)).div ((hz.pow 2).const_add 1) hden.ne'
      refine hd.congr_deriv ?_
      change ((4 / a) * (z s t * a) * (1 + (z s t) ^ 2) -
        (4 / a) * z s t * (2 * z s t ^ (2 - 1 : ℕ) * (z s t * a))) /
        (1 + (z s t) ^ 2) ^ 2 = Real.sin (4 * Real.arctan (z s t))
      rw [kink_sin]
      field_simp [ha, hden.ne']
      <;> ring
    · unfold sgKink
      exact mul_pos (by norm_num) (Real.arctan_pos.2 (Real.exp_pos _))
    · unfold sgKink
      linarith [Real.arctan_lt_pi_div_two (Real.exp (a * s + t / a))]
  · intro ω hω hπ
    refine ⟨?_, sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hω hπ)⟩
    simpa [Matrix.det_fin_two, sq] using congrArg (fun x : ℝ => 1 - x)
      (show Real.cos ω * Real.cos ω = 1 - Real.sin ω * Real.sin ω by
        nlinarith [Real.sin_sq_add_cos_sq ω])
