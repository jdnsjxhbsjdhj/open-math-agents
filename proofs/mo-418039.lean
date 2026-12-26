import OMAStatements.S_mo_418039

/-!
Source: https://mathoverflow.net/questions/418039
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the one-cell computation behind well-definedness of Poisson
suspensions. For Poisson weights of intensities a, b > 0 the Radon-Nikodym
derivative is exp(a-b) (b/a)^n (mutual equivalence), the Hellinger affinity is
exactly exp(-(sqrt a - sqrt b)^2 / 2), and it equals 1 iff a = b. This is the
factor whose infinite product gives the Kakutani L^2 criterion for
nonsingularity of T*. The list of Krieger type pairs is not determined here.
-/

open OMA.S_mo_418039

theorem OMA.solution : type_of% @OMA.S_mo_418039.main := by
  intro a b ha hb
  have hsum : HasSum (fun n : ℕ => Real.sqrt (pois a n * pois b n))
      (Real.exp (-(Real.sqrt a - Real.sqrt b) ^ 2 / 2)) := by
    have hterm : ∀ n : ℕ, Real.sqrt (pois a n * pois b n) =
        Real.exp (-(a + b) / 2) * ((Real.sqrt a * Real.sqrt b) ^ n / (n.factorial : ℝ)) := by
      intro n
      have hnn : 0 ≤ Real.exp (-(a + b) / 2) * ((Real.sqrt a * Real.sqrt b) ^ n / (n.factorial : ℝ)) := by
        positivity
      rw [← Real.sqrt_sq hnn]
      congr 1
      unfold pois
      have e1 : Real.exp (-(a + b) / 2) ^ 2 = Real.exp (-a) * Real.exp (-b) := by
        rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
      have e2 : (Real.sqrt a * Real.sqrt b) ^ n * (Real.sqrt a * Real.sqrt b) ^ n = a ^ n * b ^ n := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        have := Real.mul_self_sqrt ha.le
        have := Real.mul_self_sqrt hb.le
        nlinarith
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have e3 : ((Real.sqrt a * Real.sqrt b) ^ n) ^ 2 = a ^ n * b ^ n := by rw [sq]; exact e2
      rw [mul_pow, div_pow, e1, e3]
      ring
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (Real.sqrt a * Real.sqrt b)).mul_left
      (Real.exp (-(a + b) / 2))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h0
    have hexp : -(a + b) / 2 + Real.sqrt a * Real.sqrt b = -(Real.sqrt a - Real.sqrt b) ^ 2 / 2 := by
      have := Real.sq_sqrt ha.le
      have := Real.sq_sqrt hb.le
      nlinarith
    rw [hexp] at h0
    have hfun : (fun n : ℕ => Real.sqrt (pois a n * pois b n)) = fun n : ℕ =>
        Real.exp (-(a + b) / 2) * ((Real.sqrt a * Real.sqrt b) ^ n / (n.factorial : ℝ)) := funext hterm
    rw [hfun]
    exact h0
  refine ⟨?_, hsum, ?_⟩
  · intro n
    unfold pois
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have e : Real.exp (-b) = Real.exp (a - b) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, div_pow]
    field_simp
  · rw [hsum.tsum_eq]
    constructor
    · intro h
      have h1 : -(Real.sqrt a - Real.sqrt b) ^ 2 / 2 = 0 := by
        rwa [Real.exp_eq_one_iff] at h
      have h2 : Real.sqrt a = Real.sqrt b := by nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
      have h3 := Real.sq_sqrt ha.le
      have h4 := Real.sq_sqrt hb.le
      rw [h2] at h3
      linarith
    · intro h
      rw [h]
      simp
