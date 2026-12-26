import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1

-- Credit: @Egor-971
/-!
Every positive start through 300 reaches 1 by the 73rd step, and 1 is fixed.
Thus a return time k would give a return at 73k, when the value is already 1.
The argument rules out every positive period, including the requested even ones.
-/

open JugglerConjecture

private def integerStep (n : ℕ) : ℕ :=
  Nat.sqrt (if n % 2 = 0 then n else n ^ 3)

private lemma exact_step : jugglerStep = integerStep := by
  funext n
  unfold jugglerStep integerStep
  simp only [Nat.even_iff]
  split_ifs
  · rw [← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  · have e : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) := by norm_num
    rw [e, Real.rpow_natCast_mul (by positivity), ← Real.sqrt_eq_rpow,
      ← Nat.cast_pow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma finite_orbits :
    ∀ n < 301, 1 ≤ n → integerStep^[73] n = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n k hn hgt _ hk _ hreturn
  rw [exact_step] at hreturn
  have hrepeated : integerStep^[k * 73] n = n := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hreturn 73
  have hfixed : integerStep 1 = 1 := by decide
  have hlate : integerStep^[k * 73] n = 1 := by
    have e : k * 73 = (k * 73 - 73) + 73 := by omega
    rw [e, Function.iterate_add_apply, finite_orbits n (by omega) (by omega)]
    exact Function.iterate_fixed hfixed _
  exact (by omega : n ≠ 1) (hrepeated.symm.trans hlate)
