import OMAStatements.S_mo_391793
import Mathlib

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_391793.main := by
  intro n hn
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hre : (2 * (n : ℂ) + 1).re = 2 * n + 1 := by simp
  have hz : riemannZeta (2 * n + 1) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; linarith)
  have hzero : riemannZeta (-2 * (n : ℂ)) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := riemannZeta_neg_two_mul_nat_add_one m
    push_cast
    exact this
  have hD : HasDerivAt riemannZeta
      ((-1) ^ n * ((2 * n).factorial : ℂ) * riemannZeta (2 * n + 1) /
        (2 * (2 * (Real.pi : ℂ)) ^ (2 * n))) (-2 * (n : ℂ)) := by
    have hang : (Real.pi : ℂ) * (2 * n + 1) / 2 = ((n * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hcos : Complex.cos ((Real.pi : ℂ) * (2 * n + 1) / 2) = 0 := by
      rw [hang, ← Complex.ofReal_cos, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; simp
    have hsin : Complex.sin ((Real.pi : ℂ) * (2 * n + 1) / 2) = (-1) ^ n := by
      rw [hang, ← Complex.ofReal_sin, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]; simp
    have hA : DifferentiableAt ℂ (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s
        * riemannZeta s) (2 * n + 1) := by
      refine ((DifferentiableAt.const_mul ?_ _).mul ?_).mul ?_
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by simp [hpi]))
      · refine Complex.differentiableAt_Gamma _ fun m h => ?_
        have := congrArg Complex.re h
        rw [hre] at this
        simp at this
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith
      · refine differentiableAt_riemannZeta fun h => ?_
        have := congrArg Complex.re h
        rw [hre] at this
        simp at this
        omega
    have hc : HasDerivAt (fun s : ℂ => Complex.cos ((Real.pi : ℂ) * s / 2))
        (-Complex.sin ((Real.pi : ℂ) * (2 * n + 1) / 2) * (Real.pi * 1 / 2)) (2 * n + 1) :=
      (((hasDerivAt_id _).const_mul _).div_const _).ccos
    have hF := hA.hasDerivAt.mul hc
    have hpt : (1 : ℂ) - (-2 * n) = 2 * n + 1 := by ring
    rw [← hpt] at hF
    have hG := hF.comp_const_sub 1 (-2 * (n : ℂ))
    rw [hpt] at hG
    have hev : riemannZeta =ᶠ[nhds (-2 * (n : ℂ))] fun w =>
        (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - w)) * Complex.Gamma (1 - w) * riemannZeta (1 - w))
          * Complex.cos ((Real.pi : ℂ) * (1 - w) / 2) := by
      have hopen : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
      filter_upwards [hopen.mem_nhds (show (-2 * (n : ℂ)).re < 0 by simp; omega)] with w hw
      have hw : w.re < 0 := hw
      have h := riemannZeta_one_sub (s := 1 - w) (fun m h => by
        have := congrArg Complex.re h
        simp at this
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith) (fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith)
      rw [sub_sub_cancel] at h
      rw [h]; ring
    refine (hG.congr_of_eventuallyEq hev).congr_deriv ?_
    have hG1 : Complex.Gamma (2 * n + 1) = ((2 * n).factorial : ℂ) := by
      have := Complex.Gamma_nat_eq_factorial (2 * n)
      push_cast at this
      exact this
    have hp : (2 * (Real.pi : ℂ)) ^ (-(2 * (n : ℂ) + 1)) = ((2 * (Real.pi : ℂ)) ^ (2 * n + 1))⁻¹ := by
      rw [Complex.cpow_neg]
      congr 1
      exact_mod_cast Complex.cpow_natCast (2 * (Real.pi : ℂ)) (2 * n + 1)
    rw [hcos, hsin, hG1, hp, pow_succ (2 * (Real.pi : ℂ))]
    field_simp
    try ring
  refine ⟨hzero, hD, ?_⟩
  rw [hD.deriv]
  have h1 : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
  have h2 : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h1) hz)
    (mul_ne_zero two_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)))
