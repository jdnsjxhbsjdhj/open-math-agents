import OMAStatements.S_mo_290990

/-!
Source: https://mathoverflow.net/questions/290990
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Archimedean side of the Chowla-Selberg formula for Q(i): the periods
involve Gamma(1/4), and the Gamma reflection pairs Gamma(1/4) Gamma(3/4) to
pi sqrt 2, mirroring the reflection Gamma_p(x) Gamma_p(1-x) = plus or minus 1 used
for Gauss sums in Gross-Koblitz. Also Gamma(1/2)^2 = pi. Scope: the
complex reflection identities, not a conceptual bridge between the formulas.
-/

open OMA.S_mo_290990

theorem OMA.solution : type_of% @OMA.S_mo_290990.main := by
  constructor
  · have h := Real.Gamma_mul_Gamma_one_sub (1/4)
    have e : (1:ℝ) - 1/4 = 3/4 := by norm_num
    rw [e] at h
    rw [h, show Real.pi * (1/4) = Real.pi/4 by ring, Real.sin_pi_div_four]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  · rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
