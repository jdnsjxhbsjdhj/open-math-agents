import FormalConjectures.ErdosProblems.«368»

/-!
Unconditionally discharges `1 < ε` from the `ε = 1` case using monotonicity of
`Real.log n ^ (2 + ε)` for `n ≥ 3`, and splits `0 < ε ≤ 1` into `0 < ε ≤ 1 / 2` (`H1`)
and `1 / 2 < ε ≤ 1` (`H2`).
-/

namespace OMA.R_Erdos368_erdos_368_upper_bound_R3

open Filter Erdos368

/-- Small positive exponents `0 < ε ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ᶠ n : ℕ in atTop, (F n : ℝ) < Real.log n ^ (2 + ε)

/-- Moderate positive exponents `1 / 2 < ε ≤ 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → ε ≤ 1 → ∃ᶠ n : ℕ in atTop, (F n : ℝ) < Real.log n ^ (2 + ε)

theorem main : H1 → H2 → type_of% @Erdos368.erdos_368.upper_bound := by
  intro h1 h2 ε hε
  by_cases hhalf : ε ≤ 1 / 2
  · exact h1 ε hε hhalf
  · by_cases hle1 : ε ≤ 1
    · exact h2 ε (lt_of_not_ge hhalf) hle1
    · have hgt1 : 1 < ε := lt_of_not_ge hle1
      have hbase := h2 1 (by norm_num) le_rfl
      have h3 : ∀ᶠ n : ℕ in atTop, 3 ≤ n := Filter.eventually_ge_atTop 3
      exact (hbase.and_eventually h3).mono fun n ⟨hFn, hn3⟩ => by
        have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
          have hexp : Real.exp 1 ≤ (n : ℝ) := by
            have := Real.exp_one_lt_d9
            have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
            linarith
          have h := Real.log_le_log (Real.exp_pos 1) hexp
          rwa [Real.log_exp] at h
        have hpow : Real.log (n : ℝ) ^ (2 + (1 : ℝ)) ≤ Real.log (n : ℝ) ^ (2 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
        exact lt_of_lt_of_le hFn hpow

end OMA.R_Erdos368_erdos_368_upper_bound_R3
