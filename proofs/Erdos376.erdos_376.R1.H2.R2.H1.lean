import OMAReductions.R_Erdos376_erdos_376_R1_H2_R2

/-!
# Simultaneous approximation of powers of 3 by powers of 5 and 7

Take a convergent subsequence of pairs of remainders of `n * log 3` modulo
`log 5` and `log 7`. Subtracting terms a fixed number of places apart gives
two errors tending to zero while keeping the exponent gap large enough.
-/

open Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R1_H2_R2.H1 := by
  intro ε hε L
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt L (show (1 : ℝ) < 3 by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  -- Record the remainder after subtracting whole multiples of log p.
  let q (p : ℝ) (n : ℕ) := ⌊(n : ℝ) * log 3 / log p⌋₊
  let r (p : ℝ) (n : ℕ) := (n : ℝ) * log 3 - (q p n : ℝ) * log p
  have bound (p : ℝ) (hp : 1 < p) (n : ℕ) : r p n ∈ Set.Icc 0 (log p) := by
    have h := log_pos hp
    have hlo : (q p n : ℝ) ≤ (n : ℝ) * log 3 / log p :=
      Nat.floor_le (by positivity)
    have hhi : (n : ℝ) * log 3 / log p < (q p n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    exact ⟨sub_nonneg.mpr ((le_div_iff₀ h).mp hlo), by
      unfold r
      linarith [(div_lt_iff₀ h).mp hhi]⟩
  let u (n : ℕ) := (r 5 n, r 7 n)
  have hu (n : ℕ) : u n ∈ Set.Icc 0 (log 5) ×ˢ Set.Icc 0 (log 7) :=
    ⟨bound 5 (by norm_num) n, bound 7 (by norm_num) n⟩
  obtain ⟨z, _, φ, hφ, ht⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hu
  -- A shift by K in the subsequence gives an exponent gap of at least K.
  have gap (n : ℕ) : K + φ n ≤ φ (n + K) := by
    simpa only [Nat.add_comm K n] using hφ.add_le_nat K n
  have approx (p : ℝ) (hp : 1 < p) (w : ℝ) (hw : Tendsto (r p ∘ φ) atTop (𝓝 w)) :
      ∀ᶠ n in atTop, |(3 : ℝ) ^ (φ (n + K) - φ n) /
        p ^ (q p (φ (n + K)) - q p (φ n)) - 1| < ε := by
    have ht' := ((hw.comp (tendsto_add_atTop_nat K)).sub hw).rexp
    rw [sub_self, exp_zero] at ht'
    filter_upwards [Metric.tendsto_nhds.mp ht' ε hε] with n hn
    have hmn : φ n ≤ φ (n + K) := (Nat.le_add_left _ _).trans (gap n)
    have hq : q p (φ n) ≤ q p (φ (n + K)) := by
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) h3.le) (log_pos hp).le
    have heq : r p (φ (n + K)) - r p (φ n) =
        ((φ (n + K) - φ n : ℕ) : ℝ) * log 3 -
        ((q p (φ (n + K)) - q p (φ n) : ℕ) : ℝ) * log p := by
      rw [Nat.cast_sub hmn, Nat.cast_sub hq]
      unfold r
      ring
    change dist (exp (r p (φ (n + K)) - r p (φ n))) 1 < ε at hn
    rw [Real.dist_eq, heq, exp_sub, exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 3),
      exp_log (by linarith : 0 < p)] at hn
    exact hn
  obtain ⟨n, hn5, hn7⟩ := ((approx 5 (by norm_num) z.1 ht.fst_nhds).and
    (approx 7 (by norm_num) z.2 ht.snd_nhds)).exists
  refine ⟨φ (n + K) - φ n, q 5 (φ (n + K)) - q 5 (φ n),
    q 7 (φ (n + K)) - q 7 (φ n), hK.le.trans ?_, hn5, hn7⟩
  exact pow_le_pow_right₀ (by norm_num) (by have := gap n; omega)
