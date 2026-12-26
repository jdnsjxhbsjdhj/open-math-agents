import OMAStatements.S_mo_290028

/-!
Source: https://mathoverflow.net/questions/290028
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Finite symbolic analogue of measure of maximal entropy: on n symbols every
Bernoulli measure p has entropy sum negMulLog p_i <= log n and the uniform
measure attains log n, i.e. the Gibbs (Liouville-type) measure coincides
with the maximal-entropy (Bowen-Margulis-type) measure exactly when uniform.
Full shift model, not geodesic flows.
-/

open Real
open OMA.S_mo_290028

theorem OMA.solution : type_of% @OMA.S_mo_290028.main := by
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro p hp hs
    have term : ∀ i, Real.negMulLog (p i) ≤ 1 / n - p i + p i * Real.log n := by
      intro i
      rcases (hp i).eq_or_lt with h | h
      · rw [← h]; simp
      · have hx : 0 < 1 / (n * p i) := by positivity
        have hl := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div (by norm_num) (by positivity), Real.log_mul hn'.ne' h.ne', Real.log_one] at hl
        have := mul_le_mul_of_nonneg_left hl h.le
        rw [Real.negMulLog]
        have e : p i * (1 / (n * p i) - 1) = 1/n - p i := by field_simp
        nlinarith
    calc ∑ i, Real.negMulLog (p i) ≤ ∑ i, (1 / n - p i + p i * Real.log n) := Finset.sum_le_sum fun i _ => term i
      _ = Real.log n := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
        simp [hn'.ne']
  · simp [Real.negMulLog, Real.log_inv]; field_simp
