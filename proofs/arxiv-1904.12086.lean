import OMAStatements.S_arxiv_1904_12086

open OMA.S_arxiv_1904_12086
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12086.main := by
  intro p q θ ρ lam hp _ _ _ hdecay
  dsimp only
  let k := q / 2 * ρ ^ θ - 2 * lam
  have hk : 0 < k := by
    dsimp [k]
    linarith
  have hkp : 0 < k * p := mul_pos hk hp
  have hexp (t : ℝ) : 2 * lam * t ^ p - q / 2 * ρ ^ θ * t ^ p = -k * t ^ p := by
    dsimp [k]
    ring
  simp only [hexp]
  let g := fun t : ℝ => Real.exp (-k * t ^ p)
  have hg : Continuous g :=
    (continuous_const.mul (Real.continuous_rpow_const hp.le)).rexp
  refine ⟨1 / (k * p), div_pos zero_lt_one hkp, ?_⟩
  intro T hT
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 1) * g t) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).mul_continuousOn
      hg.continuousOn
  refine ⟨hint, ?_⟩
  let F := fun t : ℝ => (1 - g t) / (k * p)
  have hF : Continuous F := (continuous_const.sub hg).div_const _
  have hderiv (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt F (t ^ (p - 1) * g t) t := by
    have hpow := Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')
    have h := ((((hpow.const_mul (-k)).exp).const_sub 1).div_const (k * p))
    have heq : t ^ (p - 1) * g t = -(g t * (-k * (p * t ^ (p - 1)))) / (k * p) := by
      apply (eq_div_iff hkp.ne').2
      ring
    rw [heq]
    exact h
  have hzero : F 0 = 0 := by
    simp [F, g, Real.zero_rpow hp.ne']
  change (∫ t in (0 : ℝ)..T, t ^ (p - 1) * g t) ≤ 1 / (k * p)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF.continuousOn hderiv hint,
    hzero, sub_zero]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hkp.le
