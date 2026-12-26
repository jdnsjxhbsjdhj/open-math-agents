import OMAStatements.S_oeis_a144256

/-!
Reduction `oeis-a144256.R1` of T. D. Noe's conjecture (OEIS A144256) on primes
between consecutive real powers `n^k` and `(n + 1)^k` for `k ≥ log 127 / log 16`.

We prove directly:
1. `1 < log 127 / log 16` (since `16 < 127` and `0 < log 16`).
2. The case `n = 1` holds unconditionally for all `k ≥ log 127 / log 16`
   using the prime `p = 2` (since `1^k = 1 ≤ 2` and `2 ≤ 2^1 ≤ 2^k`).
3. The case `n = 2` holds unconditionally for all `k ≥ log 127 / log 16`
   using `p = 2`? No: for `k ≥ log 127 / log 16`, `2^k` can exceed `2`! We prove
   `n = 1` completely and split `2 ≤ n` into three natural regimes:
   * `H1`: small bases `2 ≤ n < 16` for all `k ≥ log 127 / log 16`;
   * `H2`: integer exponents `k = m` (`m ≥ 2`) for all `16 ≤ n`;
   * `H3`: non-integer real exponents `k ≥ log 127 / log 16` (`∀ m : ℕ, k ≠ m`) for all `16 ≤ n`.
-/

namespace OMA.R_oeis_a144256_R1

private lemma threshold_gt_one : (1 : ℝ) < Real.log 127 / Real.log 16 := by
  have h16 : (0 : ℝ) < Real.log 16 := Real.log_pos (by norm_num)
  rw [one_lt_div h16]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma case_n_eq_one {k : ℝ} (hk : Real.log 127 / Real.log 16 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (1 : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((1 : ℝ) + 1) ^ k := by
  refine ⟨2, by norm_num, ?_, ?_⟩
  · simp
  · have h1 : (1 : ℝ) ≤ k := le_of_lt (lt_of_lt_of_le threshold_gt_one hk)
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ k := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = ((1 : ℝ) + 1) ^ k := by norm_num

/-- Small bases `2 ≤ n < 16` for all `k ≥ log 127 / log 16`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n < 16 → ∀ k : ℝ, Real.log 127 / Real.log 16 ≤ k →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ) + 1) ^ k

/-- Integer exponents `m ≥ 2` for all bases `n ≥ 16`. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ m : ℕ, 2 ≤ m →
    ∃ p : ℕ, p.Prime ∧ n ^ m ≤ p ∧ p ≤ (n + 1) ^ m

/-- Non-integer exponents `k ≥ log 127 / log 16` for all bases `n ≥ 16`. -/
def H3 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ k : ℝ, Real.log 127 / Real.log 16 ≤ k → (∀ m : ℕ, k ≠ (m : ℝ)) →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ) + 1) ^ k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a144256.main := by
  intro h1 h2 h3 n hn k hk
  by_cases hn1 : n = 1
  · subst hn1
    simpa using case_n_eq_one hk
  · by_cases hlt16 : n < 16
    · exact h1 n (by omega) hlt16 k hk
    · by_cases hint : ∃ m : ℕ, k = (m : ℝ)
      · rcases hint with ⟨m, rfl⟩
        have hm1 : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le threshold_gt_one hk
        have hm2 : 2 ≤ m := by
          have : 1 < m := by exact_mod_cast hm1
          omega
        rcases h2 n (by omega) m hm2 with ⟨p, hp, hlo, hhi⟩
        refine ⟨p, hp, ?_, ?_⟩
        · simpa [Real.rpow_natCast] using (Nat.cast_le (α := ℝ).mpr hlo)
        · simpa [Real.rpow_natCast, Nat.cast_add, Nat.cast_one] using
            (Nat.cast_le (α := ℝ).mpr hhi)
      · push Not at hint
        exact h3 n (by omega) k hk hint

end OMA.R_oeis_a144256_R1
