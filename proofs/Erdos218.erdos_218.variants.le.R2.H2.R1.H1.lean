import OMAReductions.R_Erdos218_erdos_218_variants_le_R2_H2_R1
import Mathlib

-- Step Erdos218.erdos_218.variants.le.R2.H2.R1.H1: hypothesis H1 of reduction Erdos218.erdos_218.variants.le.R2.H2.R1
-- Credit: @Omar3xf

/-
# Step Erdos218.erdos_218.variants.le.R2.H2.R1.H1

For `K ≥ 1` let `K' = 2⌈K⌉`. The average gap `t_N` is at most `T + 1 ≤ 2T`, where
`T = p_{N+1}/N + 1`. So a comparison in the strip, with both gaps at most `K t_N` and
`|d_n - d_{n+1}| ≤ d t_N`, has both gaps at most `K' T` and difference at most `2dT`.
The comparisons with both gaps at most `K' T` and difference exactly `j` number at most
`C N / (K' T)` uniformly in `j`. So the strip holds at most
`(2dT + 1) C N / (2T) = (dC + C/(2T)) N` comparisons. With `d = ε/(4C)` this is
`< ε N` once `T > 4C/ε`.

The bound on `S_d` is step Erdos218.erdos_218.variants.ge.R2.H2.R1.H2 (PR 371291,
`GeStep.main_of_bound` below, repeated here because a step imports only its own reduction).
`T → ∞` (`cutoff_grows`) is copied from @bennybuoy's reduction Erdos218.erdos_218.variants.ge.R2.H2.R1.
-/

-- The sieve below (OMALib.Mertens, OMALib.Sieve, TripleUpper up to `uniform`) is copied
-- verbatim from proofs/Erdos218.erdos_218.variants.le.R1.H2.R1.H1.R1.H1.lean in
-- https://github.com/lefttosolve2/open-math-agents/pull/357451
-- Credit: @para1lel (TripleUpper), based on the Mertens and Selberg infrastructure of
-- @carterleffen (proofs/Erdos218.erdos_218.variants.ge.R1.H2.lean) and @senamakel (PR 2471).

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

end OMALib.Mertens


open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]

/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

omit [DecidableEq ι] in
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun _ hp => hFun_pos hg0 hg1 (hS hp)

omit [DecidableEq ι] in
/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (_h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w]
    ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

-- Counting residue conditions


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

-- Selberg's sieve for residue conditions

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun _ hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem card_levelFamily_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have key := selberg_residue N Q hQ C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

end OMALib.Sieve
namespace TripleUpper
open Finset Filter Real OMALib.Mertens OMALib.Sieve
open scoped Classical

lemma moment (Q : Finset ℕ) (g f : ℕ → ℝ) (lt : ∀ p ∈ Q, g p < 1) :
    ∑ S ∈ Q.powerset, (∏ p ∈ S, hFun g p) * ∑ p ∈ S, f p =
      (∏ p ∈ Q, (1 + hFun g p)) * ∑ p ∈ Q, g p * f p := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a Q ha ih =>
    have ha' : g a < 1 := lt a (mem_insert_self ..)
    specialize ih (fun p hp => lt p (mem_insert_of_mem hp))
    have h : (1 + hFun g a) * g a = hFun g a := by
      unfold hFun
      field_simp [sub_ne_zero.mpr ha'.ne']
      ring
    have e :
        ∑ S ∈ Q.powerset, (∏ p ∈ insert a S, hFun g p) * ∑ p ∈ insert a S, f p =
          (hFun g a * f a) * ∑ S ∈ Q.powerset, (∏ p ∈ S, hFun g p) +
          hFun g a * ∑ S ∈ Q.powerset, (∏ p ∈ S, hFun g p) * ∑ p ∈ S, f p := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun S hS => ?_
      have hn : a ∉ S := fun H => ha (mem_powerset.mp hS H)
      rw [prod_insert hn,sum_insert hn]
      ring
    rw [sum_powerset_insert ha,e,ih,←prod_one_add,prod_insert ha,sum_insert ha]
    linear_combination -(f a * ∏ p ∈ Q, (1 + hFun g p)) * h

lemma lower_by_moment (Q : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) (hz : 2 ≤ z)
    (hQ : ∀ p ∈ Q, p.Prime) (pos : ∀ p ∈ Q, 0 < g p) (lt : ∀ p ∈ Q, g p < 1)
    (mean : 2 * (∑ p ∈ Q, g p * log p) ≤ log z) :
    (∏ p ∈ Q, (1 + hFun g p)) ≤ 2 * selbergG g (levelFamily Q z) := by
  let w := fun S : Finset ℕ => ∏ p ∈ S, hFun g p
  let R := ∏ p ∈ Q, (1 + hFun g p)
  have hR : 0 < R := prod_pos fun p hp => add_pos one_pos (hFun_pos pos lt hp)
  have hlog : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have e : ∑ S ∈ Q.powerset, w S = R := (prod_one_add Q).symm
  have bound : log z * ∑ S ∈ Q.powerset with ¬ (∏ p ∈ S, p) < z, w S ≤
                 R * ∑ p ∈ Q, g p * log p := by
    rw [mul_sum,show R * ∑ p ∈ Q, g p * log p =
      ∑ S ∈ Q.powerset, w S * ∑ p ∈ S, log p from (moment Q g (fun p => log p) lt).symm]
    rw [sum_filter]
    refine sum_le_sum fun S hS => ?_
    have sub := mem_powerset.mp hS
    have hw : 0 < w S := prod_pos fun p hp => hFun_pos pos lt (sub hp)
    split
    · rename_i ge
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hw.le
      rw [←Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hQ p (sub hp)).ne_zero),←Nat.cast_prod]
      exact log_le_log (by positivity) (by exact_mod_cast le_of_not_gt ge)
    apply mul_nonneg hw.le
    exact sum_nonneg fun p hp => log_nonneg (by exact_mod_cast (hQ p (sub hp)).one_lt.le)
  have split : selbergG g (levelFamily Q z) +
      (∑ S ∈ Q.powerset with ¬ (∏ p ∈ S, p) < z, w S) = R := by
    rw [←e]
    exact sum_filter_add_sum_filter_not _ _ _
  apply le_of_mul_le_mul_left _ hlog
  change log z * R ≤ _
  nlinarith [mul_le_mul_of_nonneg_left mean hR.le,congrArg (fun t => log z * t) split]

lemma euler (Q : Finset ℕ) (g : ℕ → ℝ)
    (_pos : ∀ p ∈ Q, 0 < g p) (lt : ∀ p ∈ Q, g p < 1) :
    ∑ p ∈ Q, g p ≤ log (∏ p ∈ Q, (1 + hFun g p)) := by
  rw [Real.log_prod (fun p hp => (add_pos one_pos (hFun_pos _pos lt hp)).ne')]
  refine sum_le_sum fun p hp => ?_
  have h : 0 < 1 - g p := sub_pos.mpr (lt p hp)
  have eq : 1 + hFun g p = (1 - g p)⁻¹ := by
    unfold hFun
    field_simp
    ring
  rw [eq,log_inv]
  linarith [log_le_sub_one_of_pos h]

lemma average (Q : Finset ℕ) (Y : ℕ) (hY : 4 ≤ Y) (hQ : Q ⊆ Nat.primesLE Y) :
    2 * (∑ p ∈ Q, (3 / (p:ℝ)) * log p) ≤ log ((Y^16 : ℕ) : ℝ) := by
  have ha := sum_log_div_le_nat Y
  have hb : ∑ p ∈ Q, log p / (p:ℝ) ≤ ∑ p ∈ Nat.primesLE Y, log p / (p:ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg hQ fun p hp _ => ?_
    exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
      (Nat.cast_nonneg p)
  have he : ∑ p ∈ Q, (3 / (p:ℝ)) * log p = 3 * ∑ p ∈ Q, log p / (p:ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  rw [Nat.cast_pow,log_pow,he]
  norm_num
  linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 4),Real.log_le_log (by norm_num : (0:ℝ) < 4) (show (4:ℝ) ≤ Y by exact_mod_cast hY)]

lemma ratio_one (N : ℕ) (hn : 0 < N) :
    1 ≤ (N:ℝ) / N.totient := by
  have hp : 0 < (N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  exact (one_le_div hp).mpr (by exact_mod_cast Nat.totient_le N)

lemma loss (N : ℕ) (hn : 0 < N) :
    ∑ p ∈ N.primeFactors, 1/(p:ℝ) ≤ log ((N:ℝ) / N.totient) := by
  have hp : ∀ p ∈ N.primeFactors, 1 < (p:ℝ) := fun p h =>
    by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt
  have pos : ∀ p ∈ N.primeFactors, 0 < 1 - 1/(p:ℝ) := by
    intro p h
    have h1 := hp p h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h1)
  have hx := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors N)
  push_cast at hx
  have e : (N:ℝ)/N.totient = (∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)))⁻¹ := by
    rw [hx]
    simp only [one_div]
    exact div_mul_cancel_left₀ (by positivity) _
  rw [e,log_inv,Real.log_prod (fun p h => (pos p h).ne'),←Finset.sum_neg_distrib]
  refine sum_le_sum fun p h => ?_
  linarith [log_le_sub_one_of_pos (pos p h)]

def good (N Y : ℕ) := Nat.primesLE Y \ insert 3 N.primeFactors

lemma good_prime {p N Y : ℕ} (he : 2 ∣ N) (hN : 0 < N) (h : p ∈ good N Y) :
    p.Prime ∧ p ≤ Y ∧ 3 < p ∧ ¬p ∣ N := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
  have h3 : p ≠ 3 := fun e => h' (mem_insert.mpr (Or.inl e))
  have hd : ¬p ∣ N := fun d =>
    h' (mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp,d,hN.ne'⟩)))
  have h2 : p ≠ 2 := by rintro rfl; exact hd he
  exact ⟨hp,le,by have := hp.two_le;omega,hd⟩

lemma mass (N Y : ℕ) (hn : 0 < N) (hY : 4 ≤ Y) :
    log (log Y) - mertens2NatConst - 1 - log ((N:ℝ) / N.totient) ≤
      ∑ p ∈ good N Y, 1/(p:ℝ) := by
  let U := insert 3 N.primeFactors
  let f := fun p : ℕ => 1/(p:ℝ)
  have hf : ∀ p : ℕ, 0 ≤ f p := fun p => by unfold f;positivity
  have sub : Nat.primesLE Y ⊆ good N Y ∪ U := by
    intro p h
    by_cases h' : p ∈ U
    · exact mem_union_right _ h'
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,h'⟩)
  have ds : Disjoint (good N Y) U := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have upper : ∑ p ∈ Nat.primesLE Y, f p ≤
      ∑ p ∈ good N Y, f p + ∑ p ∈ U, f p := by
    rw [←sum_union ds]
    exact sum_le_sum_of_subset_of_nonneg sub fun p _ _ => hf p
  have hu : ∑ p ∈ U, f p ≤ 1 + ∑ p ∈ N.primeFactors, f p := by
    unfold U
    by_cases h3 : 3 ∈ N.primeFactors
    · rw [insert_eq_of_mem h3]
      linarith
    rw [sum_insert h3]
    have : f 3 ≤ 1 := by norm_num [f]
    linarith
  have lower := (abs_le.mp (abs_sum_inv_sub_log_log_le_nat Y (by omega))).1
  have h := loss N hn
  unfold f at hu upper
  linarith

noncomputable def A := exp (3 * (mertens2NatConst + 1))

noncomputable def G (N Y : ℕ) :=
  selbergG (fun p : ℕ => 3/(p:ℝ)) (levelFamily (good N Y) (Y^16))

lemma normalizer (N Y : ℕ) (hn : 0 < N) (he : 2 ∣ N) (hY : 4 ≤ Y) :
    1 ≤ G N Y ∧ (log Y)^3 ≤ 2 * A * ((N:ℝ)/N.totient)^3 * G N Y := by
  let Q := good N Y
  let g := fun p : ℕ => 3/(p:ℝ)
  let R := (N:ℝ)/N.totient
  let P := ∏ p ∈ Q, (1+hFun g p)
  have hp : ∀ p ∈ Q, p.Prime := fun p h => (good_prime he hn h).1
  have big : ∀ p ∈ Q, (3:ℝ) < p :=
    fun p h => by exact_mod_cast (good_prime he hn h).2.2.1
  have pos : ∀ p ∈ Q, 0 < g p :=
    fun p h => div_pos (by norm_num) (lt_trans (by norm_num) (big p h))
  have lt : ∀ p ∈ Q, g p < 1 := fun p h =>
    (div_lt_one (lt_trans (by norm_num) (big p h))).mpr (big p h)
  have hz : 2 ≤ Y^16 := (show 2 ≤ Y by omega).trans (Nat.le_self_pow (by decide) Y)
  refine ⟨one_le_selbergG pos lt levelFamily_subset (empty_mem_levelFamily hz),?_⟩
  have hL : P ≤ 2 * G N Y :=
    lower_by_moment Q g (Y^16) hz hp pos lt (average Q Y hY sdiff_subset)
  have hA : 0 < A := exp_pos _
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (ratio_one N hn)
  have hP : 0 < P := prod_pos fun p h => add_pos one_pos (hFun_pos pos lt h)
  have hlog : 0 < log Y := log_pos (by exact_mod_cast (show 1 < Y by omega))
  have e : (log Y)^3 ≤ A * R^3 * P := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul (by positivity) hP.ne',log_mul hA.ne' (by positivity),log_pow,
      show log A = 3*(mertens2NatConst+1) from log_exp _]
    have h1 : 3 * ∑ p ∈ Q, 1/(p:ℝ) ≤ log P := by
      apply le_trans _ (euler Q g pos lt)
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun p _ => by unfold g;ring)
    have h2 : log (log Y) - mertens2NatConst - 1 - log R ≤
        ∑ p ∈ Q, 1/(p:ℝ) := mass N Y hn hY
    rw [show ((3:ℕ):ℝ) = 3 by norm_num]
    linarith
  apply e.trans
  change A * R^3 * P ≤ 2 * A * R^3 * G N Y
  linarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ A*R^3 by positivity)]

def bad (a c q n : ℕ) : Prop :=
  n%q ∈ ({0, q-a%q, q-(a+c)%q} : Finset ℕ)

lemma periodic (a c q n : ℕ) : bad a c q n ↔ bad a c q (n%q) := by
  simp only [bad,Nat.mod_mod]

lemma residues (a c q : ℕ) (hq : q.Prime) (hd : ¬q ∣ 2*a*c*(a+c)) :
    OMALib.Sieve.omega (bad a c) q = 3 := by
  have ha : a%q ≠ 0 := by
    intro h
    exact hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) 2) c) (a+c))
  have hab : (a+c)%q ≠ 0 := by
    intro h
    exact hd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _)
  have hm : a%q ≠ (a+c)%q := by
    intro h
    have eq : a+c ≡ a+0 [MOD q] := by rw [add_zero];exact h.symm
    have dc := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) eq)
    exact hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dc (2*a)) (a+c))
  have l1 := Nat.mod_lt a hq.pos
  have l2 := Nat.mod_lt (a+c) hq.pos
  have e : (range q).filter (bad a c q) = ({0,q-a%q,q-(a+c)%q} : Finset ℕ) := by
    ext n
    rw [mem_filter,mem_range]
    unfold bad
    constructor
    · rintro ⟨lt,h⟩
      rwa [Nat.mod_eq_of_lt lt] at h
    intro h
    have lt : n < q := by
      simp only [mem_insert,mem_singleton] at h
      omega
    exact ⟨lt,by rwa [Nat.mod_eq_of_lt lt]⟩
  unfold OMALib.Sieve.omega
  rw [e,card_insert_of_notMem,card_insert_of_notMem,card_singleton] <;>
    simp only [mem_insert,mem_singleton] <;> omega

lemma safe (q n a c : ℕ) (hq : q.Prime) (lt : q < n)
    (h : n.Prime ∧ (n+a).Prime ∧ (n+a+c).Prime) : ¬ bad a c q n := by
  have ex : ∀ t : ℕ, (n+t).Prime → ¬ q ∣ n+t := by
    intro t ht d
    rcases (Nat.dvd_prime ht).mp d with e | e <;> have := hq.one_lt <;> omega
  have ex' : ∀ t : ℕ, (n+t).Prime → n%q ≠ q-t%q := by
    intro t ht e
    apply ex t ht
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,e,Nat.sub_add_cancel (Nat.mod_lt t hq.pos).le,Nat.mod_self]
  intro H
  simp only [bad,mem_insert,mem_singleton] at H
  rcases H with e | e | e
  · exact ex 0 (by simpa using h.1) (by simpa using Nat.dvd_of_mod_eq_zero e)
  · exact ex' a h.2.1 e
  exact ex' (a+c) (by rw [←add_assoc];exact h.2.2) e

def triples (x a c : ℕ) : Finset ℕ :=
  (range x).filter (fun n => n.Prime ∧ (n+a).Prime ∧ (n+a+c).Prime)

lemma sift (x a c Y : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hY : 4 ≤ Y) :
    ((triples x a c).card:ℝ) ≤
      (Y+1:ℝ) + ((x:ℝ)/G (2*a*c*(a+c)) Y + (Y:ℝ)^64) := by
  let N := 2*a*c*(a+c)
  let Q := good N Y
  have he : 2 ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 a) c) (a+c)
  have hn : 0 < N := by unfold N; positivity
  have hp : ∀ p ∈ Q, p.Prime := fun p h => (good_prime he hn h).1
  have hit : ∀ p ∈ Q, OMALib.Sieve.omega (bad a c) p = 3 := fun p h =>
    residues a c p (hp p h) (good_prime he hn h).2.2.2
  let S := (range x).filter fun n => ∀ p ∈ Q, ¬bad a c p n
  have sub : triples x a c ⊆ range (Y+1) ∪ S := by
    intro n hn'
    obtain ⟨hr,ht⟩ := mem_filter.mp hn'
    by_cases le : n ≤ Y
    · exact mem_union_left _ (mem_range.mpr (by omega))
    refine mem_union_right _ (mem_filter.mpr ⟨hr,?_⟩)
    intro p h
    exact safe p n a c (hp p h) ((good_prime he hn h).2.1.trans_lt (by omega)) ht
  have hz : 2 ≤ Y^16 := (show 2 ≤ Y by omega).trans (Nat.le_self_pow (by decide) Y)
  have bound : (S.card:ℝ) ≤ (x:ℝ)/G N Y + (Y:ℝ)^64 := by
    have H := selberg_residue_level x (Y^16) hz Q hp (bad a c) (periodic a c)
      (fun p h => by rw [hit p h];norm_num)
      (fun p h => by rw [hit p h];exact (good_prime he hn h).2.2.1)
    have hg : selbergG (fun p => (OMALib.Sieve.omega (bad a c) p:ℝ)/p)
        (levelFamily Q (Y^16)) = G N Y := by
      apply selbergG_congr levelFamily_subset
      intro p h
      rw [hit p h,Nat.cast_ofNat]
    rw [hg,Nat.cast_pow,←pow_mul] at H
    exact H
  have h0 := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at h0
  have h1 : ((triples x a c).card:ℝ) ≤ (Y+1:ℝ) + S.card := by exact_mod_cast h0
  exact h1.trans (add_le_add_right bound _)

lemma powers (x : ℕ) (hx : 4^128 ≤ x) :
    ∃ Y : ℕ, 4 ≤ Y ∧ Y^128 ≤ x ∧ x ≤ Y^256 := by
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ x from le_trans (by decide) hx)
    (show 1 < (4:ℕ)^128 by decide)
  have n1 : 1 ≤ n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    exact hi.not_ge hx
  refine ⟨4^n,Nat.le_self_pow (by omega) 4,?_,?_⟩
  · rw [←pow_mul,mul_comm,pow_mul]
    exact lo
  apply hi.le.trans
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma absorb (x Y R g : ℝ) (hx : 16 ≤ x) (hy : 4 ≤ Y) (lo : Y^128 ≤ x)
    (hi : x ≤ Y^256) (hR : 1 ≤ R) (hg : 1 ≤ g)
    (he : (log Y)^3 ≤ 2 * A * R^3 * g) :
    (Y+1+(x/g+Y^64)) * (log x)^3 ≤ (2*A+3)*256^3*x*R^3 := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < Y := by linarith
  have hg' : 0 < g := by linarith
  have hA : 0 < A := exp_pos _
  have lY := Real.log_nonneg (show 1 ≤ Y by linarith)
  have lx := Real.log_nonneg (show 1 ≤ x by linarith)
  have h1 : log x ≤ 256 * log Y := by
    have h := Real.log_le_log hx' hi
    rw [Real.log_pow] at h
    exact_mod_cast h
  have p1 : 1 ≤ R^3 := one_le_pow₀ hR
  have m1 : x/g * (log Y)^3 ≤ 2*A*x*R^3 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hg']
    linarith [mul_le_mul_of_nonneg_left he hx'.le]
  have m2 : (Y+1+Y^64) * (log Y)^3 ≤ 3*x*R^3 := by
    have ys : 1 ≤ Y := by linarith
    have yp : Y ≤ Y^64 := le_self_pow₀ ys (by decide)
    have yl : log Y ≤ Y := by linarith [log_le_sub_one_of_pos hy']
    calc
      _ ≤ 3*Y^64 * Y^3 := by gcongr;linarith
      _ = 3*Y^67 := by ring
      _ ≤ 3*Y^128 := by gcongr;norm_num
      _ ≤ 3*x*R^3 := by
        apply le_trans _ (le_mul_of_one_le_right (by positivity) p1)
        linarith
  calc
    _ ≤ (Y+1+(x/g+Y^64)) * (256*log Y)^3 := by gcongr
    _ ≤ _ := by linarith

noncomputable def B := (2*A+3)*256^3 + (128*log 4)^3

lemma B_pos : 0 < B := by
  have hA : 0 < A := exp_pos _
  have h4 : 0 < log 4 := log_pos (by norm_num)
  unfold B
  positivity

/-- Stronger uniform bound without any power of log log x. -/
theorem uniform (x a c : ℕ) (hx : 16 ≤ x) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    let N := 2*a*c*(a+c)
    ((triples x a c).card:ℝ) * (log x)^3 ≤ B*x*((N:ℝ)/N.totient)^3 := by
  let N := 2*a*c*(a+c)
  let R := (N:ℝ)/N.totient
  have hn : 0 < N := by unfold N;positivity
  have he : 2 ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 a) c) (a+c)
  have hR : 1 ≤ R := ratio_one N hn
  have hR' : 1 ≤ R^3 := one_le_pow₀ hR
  have hx' : (16:ℝ) ≤ x := by exact_mod_cast hx
  have lx : 0 < log x := log_pos (by linarith)
  have h4 : 0 < log 4 := log_pos (by norm_num)
  change ((triples x a c).card:ℝ) * (log x)^3 ≤ B*x*R^3
  by_cases big : 4^128 ≤ x
  · obtain ⟨Y,hY,lo,hi⟩ := powers x big
    obtain ⟨hg,hg'⟩ := normalizer N Y hn he hY
    have h := absorb x Y R (G N Y) hx' (by exact_mod_cast hY)
      (by exact_mod_cast lo) (by exact_mod_cast hi) hR hg hg'
    have hb : (2*A+3)*256^3 ≤ B := le_add_of_nonneg_right (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right (sift x a c Y ha hc hY) (by positivity))
    apply h.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg x)) (zero_le_one.trans hR')
  have h0 : ((triples x a c).card:ℝ) ≤ x := by
    exact_mod_cast (card_le_card (filter_subset _ (range x))).trans_eq (card_range x)
  have hlog : log x ≤ 128 * log 4 := by
    have hu : (x:ℝ) ≤ 4^128 := by exact_mod_cast le_of_not_ge big
    have h := log_le_log (by positivity : 0 < (x:ℝ)) hu
    rw [log_pow] at h
    exact_mod_cast h
  have hA : 0 < A := exp_pos _
  have hb : (128*log 4)^3 ≤ B := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ (x:ℝ) * (128*log 4)^3 := by gcongr
    _ ≤ B*x := by rw [mul_comm];gcongr
    _ ≤ B*x*R^3 := le_mul_of_one_le_right (mul_nonneg B_pos.le (Nat.cast_nonneg _)) hR'

end TripleUpper

open Finset Filter
open scoped Topology

namespace GeStep

noncomputable def u (n : ℕ) : ℝ := (n : ℝ) / (n.totient : ℝ)

noncomputable def H (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + 1024 / (p : ℝ))

lemma H_nonneg (n : ℕ) : 0 ≤ H n := prod_nonneg fun p _ => by positivity

lemma one_add_pow_le (n : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    (1 + y) ^ n ≤ 1 + (2 ^ n - 1) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hy2 : y ^ 2 ≤ y := by nlinarith
    calc (1 + y) ^ (n + 1) = (1 + y) * (1 + y) ^ n := by ring
      _ ≤ (1 + y) * (1 + (2 ^ n - 1) * y) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = 1 + 2 ^ n * y + (2 ^ n - 1) * y ^ 2 := by ring
      _ ≤ 1 + 2 ^ n * y + (2 ^ n - 1) * y := by
          have := mul_le_mul_of_nonneg_left hy2 (show (0:ℝ) ≤ 2 ^ n - 1 by linarith)
          linarith
      _ = 1 + (2 ^ (n + 1) - 1) * y := by ring

lemma factor_le {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ 9 ≤ 1 + 1024 / (p : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hy0 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
  have hy1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one hq]; linarith
  have he : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    field_simp; ring
  rw [he]
  refine (one_add_pow_le 9 hy0 hy1).trans ?_
  have h511 : ((2 : ℝ) ^ 9 - 1) * (1 / ((p : ℝ) - 1)) = 511 / ((p : ℝ) - 1) := by ring
  have hle : 511 / ((p : ℝ) - 1) ≤ 1024 / (p : ℝ) := by
    rw [div_le_div_iff₀ hq (by linarith)]; nlinarith
  linarith

lemma u_eq (n : ℕ) (hn : 0 < n) :
    u n = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hR : (n.totient : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have h' := congrArg (fun m : ℕ => (m : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at h'
    rw [h']
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have hφ : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hP : (0:ℝ) < ∏ p ∈ n.primeFactors, ((p:ℝ) - 1) := prod_pos fun p hp => by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  unfold u
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hP.ne']
  linear_combination hR.symm

lemma u_pow_le (n : ℕ) (hn : 0 < n) : u n ^ 9 ≤ H n := by
  rw [u_eq n hn, ← prod_pow]
  unfold H
  refine prod_le_prod (fun p hp => ?_)
    (fun p hp => factor_le (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 9

lemma u_nonneg (n : ℕ) : 0 ≤ u n := by unfold u; positivity

lemma amgm3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

/-- The singular factor of the uniform triple bound, in terms of `H`. -/
lemma ratio_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((2*a*b*(a+b) : ℕ) : ℝ) / ((2*a*b*(a+b)).totient : ℝ)) ^ 3 ≤
      8 / 3 * (H a + H b + H (a + b)) := by
  set M := 2*a*b*(a+b)
  have hta : 0 < a.totient := Nat.totient_pos.mpr (by omega)
  have htb : 0 < b.totient := Nat.totient_pos.mpr (by omega)
  have htc : 0 < (a+b).totient := Nat.totient_pos.mpr (by omega)
  have hsup : a.totient * b.totient * (a+b).totient ≤ M.totient := by
    have h1 : a.totient ≤ (2*a).totient := by
      have := Nat.totient_super_multiplicative 2 a
      rwa [Nat.totient_two, one_mul] at this
    have h2 := Nat.totient_super_multiplicative (2*a) b
    have h3 := Nat.totient_super_multiplicative (2*a*b) (a+b)
    calc a.totient * b.totient * (a+b).totient
        ≤ (2*a).totient * b.totient * (a+b).totient := by gcongr
      _ ≤ (2*a*b).totient * (a+b).totient := by gcongr
      _ ≤ M.totient := h3
  have hsupR : (a.totient : ℝ) * b.totient * (a+b).totient ≤ (M.totient : ℝ) := by
    exact_mod_cast hsup
  have hpos : (0:ℝ) < (a.totient : ℝ) * b.totient * (a+b).totient := by
    have : (0:ℝ) < a.totient := by exact_mod_cast hta
    have : (0:ℝ) < b.totient := by exact_mod_cast htb
    have : (0:ℝ) < (a+b).totient := by exact_mod_cast htc
    positivity
  have hle : (M : ℝ) / (M.totient : ℝ) ≤ 2 * (u a * u b * u (a+b)) := by
    calc (M : ℝ) / (M.totient : ℝ)
        ≤ (M : ℝ) / ((a.totient : ℝ) * b.totient * (a+b).totient) :=
          div_le_div_of_nonneg_left (by positivity) hpos hsupR
      _ = 2 * (u a * u b * u (a+b)) := by
          have : (0:ℝ) < a.totient := by exact_mod_cast hta
          have : (0:ℝ) < b.totient := by exact_mod_cast htb
          have : (0:ℝ) < (a+b).totient := by exact_mod_cast htc
          unfold u; simp only [M]; push_cast; field_simp
  have h0 : 0 ≤ (M : ℝ) / (M.totient : ℝ) := by positivity
  have hua := u_nonneg a
  have hub := u_nonneg b
  have huc := u_nonneg (a+b)
  have hcube : ((M : ℝ) / (M.totient : ℝ)) ^ 3 ≤ 8 * (u a ^ 3 * u b ^ 3 * u (a+b) ^ 3) := by
    calc ((M : ℝ) / (M.totient : ℝ)) ^ 3 ≤ (2 * (u a * u b * u (a+b))) ^ 3 := by gcongr
      _ = 8 * (u a ^ 3 * u b ^ 3 * u (a+b) ^ 3) := by ring
  have ham := amgm3 (pow_nonneg hua 3) (pow_nonneg hub 3) (pow_nonneg huc 3)
  have e9 : ∀ t : ℝ, (t ^ 3) ^ 3 = t ^ 9 := fun t => by ring
  rw [e9, e9, e9] at ham
  have k1 := u_pow_le a (by omega)
  have k2 := u_pow_le b (by omega)
  have k3 := u_pow_le (a+b) (by omega)
  nlinarith

lemma sum_Icc_two_inv_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have : Icc 2 1 = ∅ := by decide
    rw [this]; norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Average of `H`, as in the merged average of the triple singular product. -/
theorem sum_H_le (D : ℕ) : ∑ n ∈ Ioc 0 D, H n ≤ Real.exp 1024 * (D : ℝ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  set Q : Finset ℕ := Nat.primesLE D
  have hsubQ : ∀ d ∈ Ioc 0 D, d.primeFactors ⊆ Q := fun d hd p hp => by
    simp only [Q, Nat.mem_primeFactors, Nat.mem_primesLE, mem_Ioc] at hd hp ⊢
    exact ⟨Nat.le_of_dvd hd.1 hp.2.1 |>.trans hd.2, hp.1⟩
  have hstep1 : ∑ d ∈ Ioc 0 D, H d =
      ∑ T ∈ Q.powerset, (∏ p ∈ T, (1024 / (p : ℝ))) *
        (((Ioc 0 D).filter (fun d => T ⊆ d.primeFactors)).card : ℝ) := by
    have hterm : ∀ d ∈ Ioc 0 D, H d =
        ∑ T ∈ Q.powerset, if T ⊆ d.primeFactors then ∏ p ∈ T, (1024 / (p : ℝ)) else 0 := by
      intro d hd
      unfold H
      rw [prod_one_add, ← sum_filter]
      congr 1
      ext T
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨h.trans (hsubQ d hd), h⟩, fun h => h.2⟩
    rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hstep2 : ∀ T ∈ Q.powerset,
      (∏ p ∈ T, (1024 / (p : ℝ))) * (((Ioc 0 D).filter (fun d => T ⊆ d.primeFactors)).card : ℝ)
        ≤ (D : ℝ) * ∏ p ∈ T, (1024 / (p : ℝ) ^ 2) := by
    intro T _
    have hcard : ((Ioc 0 D).filter (fun d => T ⊆ d.primeFactors)).card ≤ D / ∏ p ∈ T, p := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div D (∏ p ∈ T, p)]
      refine card_le_card fun d hd => ?_
      simp only [mem_filter] at hd ⊢
      exact ⟨hd.1, (prod_dvd_prod_of_subset _ _ _ hd.2).trans (Nat.prod_primeFactors_dvd d)⟩
    have hcardR : (((Ioc 0 D).filter (fun d => T ⊆ d.primeFactors)).card : ℝ) ≤
        (D : ℝ) * ∏ p ∈ T, (1 / (p : ℝ)) := by
      have h1 : (((Ioc 0 D).filter (fun d => T ⊆ d.primeFactors)).card : ℝ) ≤
          ((D / ∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ((D / ∏ p ∈ T, p : ℕ) : ℝ) ≤ (D : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := Nat.cast_div_le
      have h3 : (D : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) = (D : ℝ) * ∏ p ∈ T, (1 / (p : ℝ)) := by
        rw [Nat.cast_prod, div_eq_mul_inv, ← prod_inv_distrib]
        congr 1
        refine prod_congr rfl fun p _ => by rw [one_div]
      linarith
    have hprod_nn : 0 ≤ ∏ p ∈ T, (1024 / (p : ℝ)) := prod_nonneg fun p _ => by positivity
    calc (∏ p ∈ T, (1024 / (p : ℝ))) *
          (((Ioc 0 D).filter (fun d => T ⊆ d.primeFactors)).card : ℝ)
        ≤ (∏ p ∈ T, (1024 / (p : ℝ))) * ((D : ℝ) * ∏ p ∈ T, (1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hcardR hprod_nn
      _ = (D : ℝ) * ((∏ p ∈ T, (1024 / (p : ℝ))) * ∏ p ∈ T, (1 / (p : ℝ))) := by ring
      _ = (D : ℝ) * ∏ p ∈ T, (1024 / (p : ℝ) ^ 2) := by
          rw [← prod_mul_distrib]
          congr 1
          refine prod_congr rfl fun p _ => by ring
  have hstep3 : ∏ p ∈ Q, (1 + 1024 / (p : ℝ) ^ 2) ≤ Real.exp 1024 := by
    calc ∏ p ∈ Q, (1 + 1024 / (p : ℝ) ^ 2)
        ≤ ∏ p ∈ Q, Real.exp (1024 / (p : ℝ) ^ 2) :=
          prod_le_prod (fun p _ => by positivity) fun p _ => by
            linarith [Real.add_one_le_exp (1024 / (p : ℝ) ^ 2)]
      _ = Real.exp (∑ p ∈ Q, 1024 / (p : ℝ) ^ 2) := (Real.exp_sum Q _).symm
      _ ≤ Real.exp 1024 := by
          apply Real.exp_le_exp.mpr
          have hsub : Q ⊆ Icc 2 D := fun p hp => by
            simp only [Q, Nat.mem_primesLE, mem_Icc] at hp ⊢
            exact ⟨hp.2.two_le, hp.1⟩
          have hsum : ∑ p ∈ Q, (1024 : ℝ) / (p : ℝ) ^ 2 =
              1024 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
          have hle1 : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ n ∈ Icc 2 D, (1 : ℝ) / (n : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          have hle2 := sum_Icc_two_inv_sq_le D hD
          have hDinv : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
          linarith
  rw [hstep1]
  calc ∑ T ∈ Q.powerset, (∏ p ∈ T, (1024 / (p : ℝ))) *
          (((Ioc 0 D).filter (fun d => T ⊆ d.primeFactors)).card : ℝ)
      ≤ ∑ T ∈ Q.powerset, (D : ℝ) * ∏ p ∈ T, (1024 / (p : ℝ) ^ 2) := sum_le_sum hstep2
    _ = (D : ℝ) * ∑ T ∈ Q.powerset, ∏ p ∈ T, (1024 / (p : ℝ) ^ 2) := (mul_sum _ _ _).symm
    _ = (D : ℝ) * ∏ p ∈ Q, (1 + 1024 / (p : ℝ) ^ 2) := by rw [prod_one_add]
    _ ≤ (D : ℝ) * Real.exp 1024 := mul_le_mul_of_nonneg_left hstep3 (Nat.cast_nonneg D)
    _ = Real.exp 1024 * (D : ℝ) := by ring

lemma sum_comp_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (s t : Finset ℕ) (g : ℕ → ℕ)
    (hg : Set.InjOn g s) (hst : ∀ a ∈ s, g a ∈ t) :
    ∑ a ∈ s, f (g a) ≤ ∑ n ∈ t, f n := by
  rw [← sum_image hg]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => hf n)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
  exact hst a ha

/-- The three averages over `a ∈ [1, L]` of the singular factor, for `d ≤ L`. -/
lemma sum_ratio_le (L d : ℕ) (hd : d ≤ L) :
    ∑ a ∈ Icc 1 L, (H a + H (a + d) + H (a + (a + d))) ≤ 3 * (Real.exp 1024 * (3 * L : ℕ)) := by
  have hb := sum_H_le (3 * L)
  rw [sum_add_distrib, sum_add_distrib]
  have h1 : ∑ a ∈ Icc 1 L, H a ≤ ∑ n ∈ Ioc 0 (3 * L), H n :=
    sum_comp_le H H_nonneg _ _ id (fun _ _ _ _ h => h) (fun a ha => by
      simp only [mem_Icc, mem_Ioc, id] at ha ⊢; omega)
  have h2 : ∑ a ∈ Icc 1 L, H (a + d) ≤ ∑ n ∈ Ioc 0 (3 * L), H n :=
    sum_comp_le H H_nonneg _ _ (fun a => a + d) (fun _ _ _ _ h => by simpa using h)
      (fun a ha => by simp only [mem_Icc, mem_Ioc] at ha ⊢; omega)
  have h3 : ∑ a ∈ Icc 1 L, H (a + (a + d)) ≤ ∑ n ∈ Ioc 0 (3 * L), H n :=
    sum_comp_le H H_nonneg _ _ (fun a => a + (a + d)) (fun x _ y _ h => by simp only at h; omega)
      (fun a ha => by simp only [mem_Icc, mem_Ioc] at ha ⊢; omega)
  linarith

-- Prime gaps

lemma nth_sm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nth_prime (n : ℕ) : (n.nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

lemma gap_pos (n : ℕ) : 1 ≤ primeGap n := by
  unfold primeGap; have := nth_sm (by omega : n < n + 1); omega

lemma nth_add_gap (n : ℕ) : Nat.nth Nat.Prime n + primeGap n = Nat.nth Nat.Prime (n + 1) := by
  unfold primeGap; have := nth_sm (by omega : n < n + 1); omega

lemma sum_mem_le (N : ℕ) (T : Finset ℕ) :
    (∑ i ∈ range N, if i.nth Nat.Prime ∈ T then (1:ℝ) else 0) ≤ (T.card : ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card_of_injOn (fun i : ℕ => Nat.nth Nat.Prime i)
    (fun i hi => (mem_filter.mp hi).2) (fun x _ y _ h => nth_sm.injective h)

/-- Each counted comparison gives a prime triple with gaps `(a, a+d)` or `(a+d, a)`. -/
lemma count_le (N L d : ℕ) :
    (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ L ∧
      Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) ≤
    ∑ a ∈ Icc 1 L, (((TripleUpper.triples ((N+1).nth Nat.Prime) a (a+d)).card : ℝ) +
      (TripleUpper.triples ((N+1).nth Nat.Prime) (a+d) a).card) := by
  set x := (N+1).nth Nat.Prime
  have hpt : ∀ i ∈ range N,
      (if max (primeGap i) (primeGap (i+1)) ≤ L ∧
        Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) ≤
      ∑ a ∈ Icc 1 L, ((if i.nth Nat.Prime ∈ TripleUpper.triples x a (a+d) then (1:ℝ) else 0) +
        (if i.nth Nat.Prime ∈ TripleUpper.triples x (a+d) a then (1:ℝ) else 0)) := by
    intro i hi
    have hiN : i < N := mem_range.mp hi
    have hnn : ∀ a ∈ Icc 1 L, (0:ℝ) ≤
        (if i.nth Nat.Prime ∈ TripleUpper.triples x a (a+d) then (1:ℝ) else 0) +
        (if i.nth Nat.Prime ∈ TripleUpper.triples x (a+d) a then (1:ℝ) else 0) := fun a _ => by
      positivity
    split_ifs with hc
    swap
    · exact sum_nonneg hnn
    obtain ⟨hmax, hdist⟩ := hc
    have g1 := gap_pos i
    have g2 := gap_pos (i+1)
    have e1 := nth_add_gap i
    have e2 : Nat.nth Nat.Prime (i+1) + primeGap (i+1) = Nat.nth Nat.Prime (i+2) :=
      nth_add_gap (i+1)
    have hx : i.nth Nat.Prime < x := nth_sm (by omega : i < N + 1)
    have hp0 := nth_prime i
    have hp1 := nth_prime (i+1)
    have hp2 := nth_prime (i+2)
    unfold Nat.dist at hdist
    rcases le_or_gt (primeGap i) (primeGap (i+1)) with hle | hlt
    · -- gaps (a, a+d) with a = primeGap i
      have ha : primeGap i ∈ Icc 1 L := by
        simp only [mem_Icc]; constructor <;> omega
      have hmem : i.nth Nat.Prime ∈ TripleUpper.triples x (primeGap i) (primeGap i + d) := by
        simp only [TripleUpper.triples, mem_filter, mem_range]
        refine ⟨hx, hp0, ?_, ?_⟩
        · rwa [e1]
        · have : i.nth Nat.Prime + primeGap i + (primeGap i + d) = (i+2).nth Nat.Prime := by
            omega
          rwa [this]
      refine le_trans ?_ (single_le_sum hnn ha)
      rw [if_pos hmem]; split_ifs <;> norm_num
    · -- gaps (a+d, a) with a = primeGap (i+1)
      have ha : primeGap (i+1) ∈ Icc 1 L := by
        simp only [mem_Icc]; constructor <;> omega
      have hmem : i.nth Nat.Prime ∈ TripleUpper.triples x (primeGap (i+1) + d) (primeGap (i+1)) := by
        simp only [TripleUpper.triples, mem_filter, mem_range]
        refine ⟨hx, hp0, ?_, ?_⟩
        · have : i.nth Nat.Prime + (primeGap (i+1) + d) = (i+1).nth Nat.Prime := by omega
          rwa [this]
        · have : i.nth Nat.Prime + (primeGap (i+1) + d) + primeGap (i+1) =
              (i+2).nth Nat.Prime := by omega
          rwa [this]
      refine le_trans ?_ (single_le_sum hnn ha)
      rw [if_pos hmem]; split_ifs <;> norm_num
  refine (sum_le_sum hpt).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_add_distrib]
  exact add_le_add (sum_mem_le N _) (sum_mem_le N _)

theorem pi_lower : ∃ y0 : ℕ, ∀ y : ℕ, y0 ≤ y →
    (y : ℝ) / 3 ≤ (Nat.primeCounting y : ℝ) * Real.log y := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨max ⌈a⌉₊ 3, fun y hy => ?_⟩
  have hy3 : (3 : ℝ) ≤ y := by exact_mod_cast (le_max_right _ _).trans hy
  have hya : a ≤ (y : ℝ) + 1 := by
    have : (⌈a⌉₊ : ℝ) ≤ y := by exact_mod_cast (le_max_left _ _).trans hy
    linarith [Nat.le_ceil a]
  have h1 := ha _ hya
  simp only [Real.norm_eq_abs, id] at h1
  have h1' : Real.log ((y : ℝ) + 1) ≤ 1 / 4 * ((y : ℝ) + 1) := by
    have := le_abs_self (Real.log ((y : ℝ) + 1))
    rw [abs_of_pos (by linarith : (0 : ℝ) < y + 1)] at h1
    linarith
  have h2 := Chebyshev.psi_le_primeCounting_mul_log y
  have h3 := Chebyshev.psi_ge y
  have h4 := Real.log_two_gt_d9
  nlinarith

theorem primeCounting_nth_prime (N : ℕ) : Nat.primeCounting (N.nth Nat.Prime) = N + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime N, if_pos (nth_prime N)]

/-- The step, from any uniform prime triple bound with the factor `(M/φ(M))^3`. -/
theorem main_of_bound (B : ℝ) (hB0 : 0 < B)
    (hB : ∀ x a c : ℕ, 16 ≤ x → 1 ≤ a → 1 ≤ c →
      ((TripleUpper.triples x a c).card : ℝ) * (Real.log x) ^ 3 ≤
        B * x * ((((2*a*c*(a+c) : ℕ) : ℝ) / ((2*a*c*(a+c)).totient : ℝ))) ^ 3) :
    ∀ K : ℕ, 1 < K → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let T := (N + 1).nth Nat.Prime / N + 1
      ∀ d : ℕ, (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ K * T ∧
        Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) / N ≤
          C / ((K * T : ℕ) : ℝ) := by
  intro K hK
  obtain ⟨y0, hy0⟩ := pi_lower
  have hE : 0 < Real.exp 1024 := Real.exp_pos _
  set A : ℝ := 48 * B * Real.exp 1024 with hA
  have hA0 : 0 < A := by positivity
  have hK0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  refine ⟨2916 * A * (K:ℝ)^2, by positivity, ?_⟩
  refine eventually_atTop.mpr ⟨y0 + 16, fun N hN => ?_⟩
  intro T d
  have hT : T = (N + 1).nth Nat.Prime / N + 1 := rfl
  set P := (N + 1).nth Nat.Prime with hPdef
  set L := K * T with hLdef
  have hNP : N + 1 ≤ P := nth_sm.id_le (N + 1)
  have hN1 : 1 ≤ N := by omega
  have hNR : (0:ℝ) < N := by exact_mod_cast hN1
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.le_add_left 1 _
  have hL1 : 1 ≤ L := by rw [hLdef]; nlinarith
  have hLR : (0:ℝ) < (L:ℝ) := by exact_mod_cast hL1
  by_cases hdL : L < d
  · have hz : (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ L ∧
        Nat.dist (primeGap i) (primeGap (i+1)) = d then (1:ℝ) else 0) = 0 := by
      refine sum_eq_zero fun i _ => if_neg ?_
      rintro ⟨h1, h2⟩
      unfold Nat.dist at h2
      have := max_le_iff.mp h1
      omega
    rw [hz, zero_div]; positivity
  push Not at hdL
  have hP16 : 16 ≤ P := by omega
  have hPR : (16:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP16
  have hlg : 0 < Real.log P := Real.log_pos (by linarith)
  set lg := Real.log P with hlgdef
  have hl3 : 0 < lg ^ 3 := by positivity
  have hterm : ∀ a ∈ Icc 1 L, ((TripleUpper.triples P a (a+d)).card : ℝ) + (TripleUpper.triples P (a+d) a).card ≤
      B * P / lg ^ 3 * (16 / 3) * (H a + H (a+d) + H (a + (a+d))) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have h1 := hB P a (a+d) hP16 ha1 (by omega)
    have h2 := hB P (a+d) a hP16 (by omega) ha1
    have r1 := ratio_le a (a+d) ha1 (by omega)
    have r2 := ratio_le (a+d) a (by omega) ha1
    have eH : H (a + d + a) = H (a + (a + d)) := congrArg H (by ring)
    rw [eH] at r2
    have hBP : 0 ≤ B * (P:ℝ) := by positivity
    have c1 : ((TripleUpper.triples P a (a+d)).card : ℝ) ≤
        B * P * (8 / 3 * (H a + H (a+d) + H (a + (a+d)))) / lg ^ 3 := by
      rw [le_div_iff₀ hl3]
      exact h1.trans (mul_le_mul_of_nonneg_left r1 hBP)
    have c2 : ((TripleUpper.triples P (a+d) a).card : ℝ) ≤
        B * P * (8 / 3 * (H (a+d) + H a + H (a + (a+d)))) / lg ^ 3 := by
      rw [le_div_iff₀ hl3]
      exact h2.trans (mul_le_mul_of_nonneg_left r2 hBP)
    have e : B * P / lg ^ 3 * (16 / 3) * (H a + H (a+d) + H (a + (a+d))) =
        B * P * (8 / 3 * (H a + H (a+d) + H (a + (a+d)))) / lg ^ 3 +
          B * P * (8 / 3 * (H (a+d) + H a + H (a + (a+d)))) / lg ^ 3 := by ring
    linarith
  have hS := sum_ratio_le L d hdL
  have hfinal : (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ L ∧
        Nat.dist (primeGap i) (primeGap (i+1)) = d then (1:ℝ) else 0) ≤ A * P * L / lg ^ 3 := by
    calc _ ≤ _ := count_le N L d
      _ ≤ ∑ a ∈ Icc 1 L, B * P / lg ^ 3 * (16 / 3) * (H a + H (a+d) + H (a + (a+d))) :=
          sum_le_sum hterm
      _ = B * P / lg ^ 3 * (16 / 3) * ∑ a ∈ Icc 1 L, (H a + H (a+d) + H (a + (a+d))) := by
          rw [mul_sum]
      _ ≤ B * P / lg ^ 3 * (16 / 3) * (3 * (Real.exp 1024 * ((3 * L : ℕ) : ℝ))) := by
          gcongr
      _ = A * P * L / lg ^ 3 := by rw [hA]; push_cast; ring
  -- Chebyshev: P ≤ 9 N log P
  have hcheb := hy0 P (by omega)
  rw [show P = (N + 1).nth Nat.Prime from rfl, primeCounting_nth_prime (N + 1)] at hcheb
  have hP9 : (P:ℝ) ≤ 9 * N * lg := by
    have : ((N + 1 + 1 : ℕ) : ℝ) ≤ 3 * N := by push_cast; linarith [(show (1:ℝ) ≤ N by exact_mod_cast hN1)]
    have h' : (P:ℝ) / 3 ≤ ((N + 1 + 1 : ℕ) : ℝ) * lg := hcheb
    nlinarith
  -- T ≤ 2P/N
  have hTle : (T:ℝ) ≤ 2 * P / N := by
    rw [hT]; push_cast
    have h1 : (((P / N : ℕ)) : ℝ) ≤ (P:ℝ) / N := Nat.cast_div_le
    have h2 : (1:ℝ) ≤ (P:ℝ) / N := by
      rw [le_div_iff₀ hNR]; have : (N:ℝ) + 1 ≤ P := by exact_mod_cast hNP
      linarith
    have h3 : (2:ℝ) * P / N = (P:ℝ) / N + (P:ℝ) / N := by ring
    linarith
  have hLle : (L:ℝ) ≤ 2 * K * P / N := by
    rw [hLdef]; push_cast
    have := mul_le_mul_of_nonneg_left hTle hK0.le
    calc (K:ℝ) * T ≤ K * (2 * P / N) := this
      _ = 2 * K * P / N := by ring
  have key : A * P * (L:ℝ) ^ 2 ≤ 2916 * A * (K:ℝ) ^ 2 * N * lg ^ 3 := by
    have hP0 : (0:ℝ) ≤ P := by positivity
    calc A * P * (L:ℝ) ^ 2 ≤ A * P * (2 * K * P / N) ^ 2 := by gcongr
      _ = 4 * A * (K:ℝ) ^ 2 * (P:ℝ) ^ 3 / (N:ℝ) ^ 2 := by field_simp; ring_nf
      _ ≤ 4 * A * (K:ℝ) ^ 2 * (9 * N * lg) ^ 3 / (N:ℝ) ^ 2 := by gcongr
      _ = 2916 * A * (K:ℝ) ^ 2 * N * lg ^ 3 := by field_simp; ring
  rw [div_le_div_iff₀ hNR hLR]
  calc _ ≤ (A * P * L / lg ^ 3) * L := mul_le_mul_of_nonneg_right hfinal hLR.le
    _ = A * P * (L:ℝ) ^ 2 / lg ^ 3 := by ring
    _ ≤ 2916 * A * (K:ℝ) ^ 2 * N * lg ^ 3 / lg ^ 3 := by gcongr
    _ = 2916 * A * (K:ℝ) ^ 2 * N := by field_simp

end GeStep

open Finset Filter
open scoped Topology

namespace CollStep

-- T → ∞ (copied from @bennybuoy's reduction Erdos218.erdos_218.variants.ge.R2.H2.R1, `cutoff_grows`)
lemma cutoff_grows :
    Tendsto (fun N : ℕ => (((N+1).nth Nat.Prime / N + 1 : ℕ) : ℝ)) atTop atTop := by
  let p := fun N : ℕ => (N+1).nth Nat.Prime
  have hp : Tendsto (fun N => (p N : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun n => by
      have h := Nat.add_two_le_nth_prime (n+1)
      dsimp [p]
      omega) tendsto_id
  apply tendsto_atTop.2
  intro b
  let c := Real.log 4 + 1
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop 0, hp.eventually (eventually_gt_atTop 1),
    hp.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)),
    (Real.tendsto_log_atTop.comp hp).eventually (eventually_ge_atTop (b * c))]
      with N hN hpN hpi hlog
  rw [Nat.floor_natCast] at hpi
  have hcount : N ≤ (p N).primeCounting := by
    have h := Nat.monotone_primeCounting' (Nat.le_succ (p N))
    rw [show (p N).primeCounting' = N + 1 from Nat.primeCounting'_nth_eq _] at h
    exact (Nat.le_succ N).trans h
  have hbound := (le_div_iff₀ (Real.log_pos hpN)).mp
    ((show (N : ℝ) ≤ (p N).primeCounting by exact_mod_cast hcount).trans hpi)
  have hceil : p N ≤ N * (p N / N + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N]
    exact (Nat.lt_div_mul_add hN).le
  have hr : (p N : ℝ) ≤ (N : ℝ) * ((p N / N + 1 : ℕ) : ℝ) := by exact_mod_cast hceil
  change b * c ≤ Real.log (p N) at hlog
  change _ ≤ c * (p N : ℝ) at hbound
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) * c by positivity)
  change _ ≤ _ * ((p N / N + 1 : ℕ) : ℝ)
  nlinarith only [hbound, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left hr hc.le]

end CollStep
namespace LeStep

lemma gap_sum (m N : ℕ) :
    ∑ n ∈ range N, primeGap (n + m) + Nat.nth Nat.Prime m = Nat.nth Nat.Prime (N + m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_right_comm, ih, GeStep.nth_add_gap]
    congr 1
    omega

-- The average gap `t N` of the reductions is at most `T + 1`, `T = p_{N+1} / N + 1`.
lemma t_le (N : ℕ) (hN : 0 < N) :
    1 + (∑ n ∈ range N, ((primeGap n : ℝ) + primeGap (n + 1))) / (2 * (N : ℝ)) ≤
      (((N + 1).nth Nat.Prime / N + 1 : ℕ) : ℝ) + 1 := by
  have h0 := gap_sum 0 N
  have h1 := gap_sum 1 N
  simp only [add_zero] at h0
  have hmono : Nat.nth Nat.Prime N ≤ Nat.nth Nat.Prime (N + 1) :=
    GeStep.nth_sm.monotone (Nat.le_succ N)
  have a0 : (∑ n ∈ range N, (primeGap n : ℝ)) ≤ ((N + 1).nth Nat.Prime : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast (show ∑ n ∈ range N, primeGap n ≤ (N + 1).nth Nat.Prime by omega)
  have a1 : (∑ n ∈ range N, (primeGap (n + 1) : ℝ)) ≤ ((N + 1).nth Nat.Prime : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ n ∈ range N, primeGap (n + 1) ≤ (N + 1).nth Nat.Prime by omega)
  have hs : (∑ n ∈ range N, ((primeGap n : ℝ) + primeGap (n + 1))) ≤
      2 * ((N + 1).nth Nat.Prime : ℝ) := by
    rw [sum_add_distrib]; linarith
  have hceil : (N + 1).nth Nat.Prime ≤ N * ((N + 1).nth Nat.Prime / N + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N]
    exact (Nat.lt_div_mul_add hN).le
  have hr : ((N + 1).nth Nat.Prime : ℝ) ≤ (N : ℝ) * (((N + 1).nth Nat.Prime / N + 1 : ℕ) : ℝ) := by
    exact_mod_cast hceil
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have : (∑ n ∈ range N, ((primeGap n : ℝ) + primeGap (n + 1))) / (2 * (N : ℝ)) ≤
      (((N + 1).nth Nat.Prime / N + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

lemma t_nonneg (N : ℕ) :
    0 ≤ 1 + (∑ n ∈ range N, ((primeGap n : ℝ) + primeGap (n + 1))) / (2 * (N : ℝ)) := by
  have : 0 ≤ (∑ n ∈ range N, ((primeGap n : ℝ) + primeGap (n + 1))) / (2 * (N : ℝ)) :=
    div_nonneg (sum_nonneg fun n _ => by positivity) (by positivity)
  linarith

lemma dist_le_floor (x y : ℕ) (r : ℝ) (h : |(x : ℝ) - y| ≤ r) : Nat.dist x y ≤ ⌊r⌋₊ := by
  apply Nat.le_floor
  rcases le_total x y with hxy | hxy
  · have e : Nat.dist x y = y - x := by
      unfold Nat.dist; rw [Nat.sub_eq_zero_of_le hxy, zero_add]
    have hc : (x : ℝ) ≤ y := by exact_mod_cast hxy
    rw [e, Nat.cast_sub hxy]
    rw [abs_of_nonpos (by linarith)] at h
    linarith
  · have e : Nat.dist x y = x - y := by
      unfold Nat.dist; rw [Nat.sub_eq_zero_of_le hxy, add_zero]
    have hc : (y : ℝ) ≤ x := by exact_mod_cast hxy
    rw [e, Nat.cast_sub hxy]
    rw [abs_of_nonneg (by linarith)] at h
    linarith

lemma ind_le (v : ℝ) (x y M D : ℕ) (h1 : v ≤ 1) (_h0 : 0 ≤ v)
    (hc : v ≠ 0 → max x y ≤ M ∧ Nat.dist x y ≤ D) :
    v ≤ ∑ d ∈ range (D + 1), (if max x y ≤ M ∧ Nat.dist x y = d then (1:ℝ) else 0) := by
  by_cases hv : v = 0
  · rw [hv]; exact sum_nonneg fun d _ => by split_ifs <;> norm_num
  · obtain ⟨hm, hd⟩ := hc hv
    rw [sum_eq_single (Nat.dist x y)]
    · rw [if_pos ⟨hm, rfl⟩]; exact h1
    · intro d _ hne
      rw [if_neg]
      intro h'
      exact hne h'.2.symm
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot

lemma count_bound (N M D : ℕ) (C : ℝ) (v : ℕ → ℝ)
    (hv : ∀ n, v n ≤ ∑ d ∈ range (D + 1), (if max (primeGap n) (primeGap (n+1)) ≤ M ∧
      Nat.dist (primeGap n) (primeGap (n+1)) = d then (1:ℝ) else 0))
    (hcnt : ∀ d, (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ M ∧
      Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) / N ≤ C / (M : ℝ))
    (hN : 0 < N) :
    ∑ n ∈ range N, v n ≤ ((D : ℝ) + 1) * (N * (C / M)) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ n ∈ range N, v n ≤ ∑ d ∈ range (D + 1), ∑ n ∈ range N,
      (if max (primeGap n) (primeGap (n+1)) ≤ M ∧
        Nat.dist (primeGap n) (primeGap (n+1)) = d then (1:ℝ) else 0) := by
    rw [sum_comm]; exact sum_le_sum fun n _ => hv n
  have h2 : ∀ d ∈ range (D + 1), (∑ n ∈ range N,
      (if max (primeGap n) (primeGap (n+1)) ≤ M ∧
        Nat.dist (primeGap n) (primeGap (n+1)) = d then (1:ℝ) else 0)) ≤ N * (C / M) := by
    intro d _
    have := hcnt d
    rw [div_le_iff₀ hN0] at this
    linarith
  have h3 := sum_le_sum h2
  rw [sum_const, card_range, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

-- Step le.R2.H1.R1.H1 for one large `N`.
lemma le1_bound (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (k N T : ℕ) (hk : 0 < k) (hN : 0 < N)
    (hkr : 2 * C / ε < (k : ℝ)) (hT : 4 * C / ε < (T : ℝ)) (tt : ℝ) (htt : tt ≤ T + 1)
    (htt0 : 0 ≤ tt)
    (hcnt : ∀ d, (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ 2 * T ∧
        Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) / N ≤
          C / ((2 * T : ℕ) : ℝ)) :
    (∑ n ∈ range N, if max (primeGap n : ℝ) (primeGap (n+1) : ℝ) ≤ tt then
      (if |(primeGap n : ℝ) - (primeGap (n+1) : ℝ)| ≤ tt / k then (1:ℝ) else 0) else 0)
        < ε * N := by
  have hTr : (0:ℝ) < T := lt_trans (by positivity) hT
  have hT1 : (1:ℝ) ≤ T := by
    have : 0 < T := by exact_mod_cast hTr
    exact_mod_cast this
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hv : ∀ n, (if max (primeGap n : ℝ) (primeGap (n+1) : ℝ) ≤ tt then
      (if |(primeGap n : ℝ) - (primeGap (n+1) : ℝ)| ≤ tt / k then (1:ℝ) else 0) else 0) ≤
      ∑ d ∈ range (⌊tt / k⌋₊ + 1), (if max (primeGap n) (primeGap (n+1)) ≤ 2 * T ∧
        Nat.dist (primeGap n) (primeGap (n+1)) = d then (1:ℝ) else 0) := by
    intro n
    apply ind_le
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · intro hne
      split_ifs at hne with h1 h2
      · refine ⟨?_, dist_le_floor _ _ _ h2⟩
        have : ((max (primeGap n) (primeGap (n+1)) : ℕ) : ℝ) ≤ ((2 * T : ℕ) : ℝ) := by
          push_cast [Nat.cast_max]; linarith
        exact_mod_cast this
      · exact absurd rfl hne
      · exact absurd rfl hne
  have key := count_bound N (2 * T) ⌊tt / k⌋₊ C _ hv hcnt hN
  have hcast : ((2 * T : ℕ) : ℝ) = 2 * T := by push_cast; ring
  rw [hcast] at key
  have hD : (⌊tt / k⌋₊ : ℝ) ≤ 2 * T / k := by
    have := Nat.floor_le (div_nonneg htt0 hk0.le)
    have h2 : tt / k ≤ 2 * T / k := div_le_div_of_nonneg_right (by linarith) hk0.le
    linarith
  have hb1 : ((⌊tt / k⌋₊ : ℝ) + 1) * (C / (2 * T)) ≤ (2 * T / k + 1) * (C / (2 * T)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have he : (2 * (T : ℝ) / k + 1) * (C / (2 * T)) = C / k + C / (2 * T) := by
    field_simp
  have h6 : C / k < ε / 2 := by
    rw [div_lt_iff₀ hε] at hkr; rw [div_lt_iff₀ hk0]; nlinarith
  have h7 : C / (2 * T) < ε / 4 := by
    rw [div_lt_iff₀ hε] at hT; rw [div_lt_iff₀ (by positivity)]; nlinarith
  calc _ ≤ _ := key
    _ = N * (((⌊tt / k⌋₊ : ℝ) + 1) * (C / (2 * T))) := by ring
    _ < N * ε := by apply mul_lt_mul_of_pos_left _ hN0; linarith
    _ = ε * N := by ring

-- Step le.R2.H2.R1.H1 for one large `N`, with `d = ε / (4 C)`.
lemma le2_bound (C ε K : ℝ) (hC : 0 < C) (hε : 0 < ε) (hK : 1 ≤ K) (N T : ℕ) (hN : 0 < N)
    (hT : 4 * C / ε < (T : ℝ)) (tt : ℝ) (htt : tt ≤ T + 1) (htt0 : 0 ≤ tt)
    (hcnt : ∀ d, (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ 2 * ⌈K⌉₊ * T ∧
        Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) / N ≤
          C / ((2 * ⌈K⌉₊ * T : ℕ) : ℝ)) :
    (∑ n ∈ range N, if tt < min (primeGap n : ℝ) (primeGap (n+1) : ℝ) ∧
      max (primeGap n : ℝ) (primeGap (n+1) : ℝ) ≤ K * tt ∧
      |(primeGap n : ℝ) - (primeGap (n+1) : ℝ)| ≤ ε / (4 * C) * tt then (1:ℝ) else 0)
        < ε * N := by
  have hTr : (0:ℝ) < T := lt_trans (by positivity) hT
  have hT1 : (1:ℝ) ≤ T := by
    have : 0 < T := by exact_mod_cast hTr
    exact_mod_cast this
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hc1 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hc0 : (1:ℝ) ≤ (⌈K⌉₊ : ℝ) := hK.trans hc1
  have hdd0 : 0 < ε / (4 * C) := by positivity
  have hv : ∀ n, (if tt < min (primeGap n : ℝ) (primeGap (n+1) : ℝ) ∧
      max (primeGap n : ℝ) (primeGap (n+1) : ℝ) ≤ K * tt ∧
      |(primeGap n : ℝ) - (primeGap (n+1) : ℝ)| ≤ ε / (4 * C) * tt then (1:ℝ) else 0) ≤
      ∑ d ∈ range (⌊ε / (4 * C) * tt⌋₊ + 1),
        (if max (primeGap n) (primeGap (n+1)) ≤ 2 * ⌈K⌉₊ * T ∧
          Nat.dist (primeGap n) (primeGap (n+1)) = d then (1:ℝ) else 0) := by
    intro n
    apply ind_le
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · intro hne
      split_ifs at hne with h
      · obtain ⟨_, hm, hd⟩ := h
        refine ⟨?_, dist_le_floor _ _ _ hd⟩
        have : ((max (primeGap n) (primeGap (n+1)) : ℕ) : ℝ) ≤ ((2 * ⌈K⌉₊ * T : ℕ) : ℝ) := by
          push_cast [Nat.cast_max]
          have e1 : K * tt ≤ K * (T + 1) := mul_le_mul_of_nonneg_left htt (by linarith)
          have e2 : K * ((T : ℝ) + 1) ≤ 2 * ⌈K⌉₊ * T := by nlinarith
          linarith
        exact_mod_cast this
      · exact absurd rfl hne
  have key := count_bound N (2 * ⌈K⌉₊ * T) ⌊ε / (4 * C) * tt⌋₊ C _ hv hcnt hN
  have hcast : ((2 * ⌈K⌉₊ * T : ℕ) : ℝ) = 2 * (⌈K⌉₊ : ℝ) * T := by push_cast; ring
  rw [hcast] at key
  have hD : (⌊ε / (4 * C) * tt⌋₊ : ℝ) ≤ ε / (4 * C) * (2 * T) := by
    have := Nat.floor_le (mul_nonneg hdd0.le htt0)
    have : ε / (4 * C) * tt ≤ ε / (4 * C) * (2 * T) :=
      mul_le_mul_of_nonneg_left (by linarith) hdd0.le
    linarith
  have hb1 : C / (2 * (⌈K⌉₊ : ℝ) * T) ≤ C / (2 * T) := by
    apply div_le_div_of_nonneg_left hC.le (by positivity); nlinarith
  have hb2 : ((⌊ε / (4 * C) * tt⌋₊ : ℝ) + 1) * (C / (2 * (⌈K⌉₊ : ℝ) * T)) ≤
      (ε / (4 * C) * (2 * T) + 1) * (C / (2 * T)) :=
    mul_le_mul (by linarith) hb1 (by positivity)
      (add_nonneg (mul_nonneg hdd0.le (by positivity)) zero_le_one)
  have he : (ε / (4 * C) * (2 * (T : ℝ)) + 1) * (C / (2 * T)) = ε / 4 + C / (2 * T) := by
    field_simp
  have h7 : C / (2 * T) < ε / 4 := by
    rw [div_lt_iff₀ hε] at hT; rw [div_lt_iff₀ (by positivity)]; nlinarith
  calc _ ≤ _ := key
    _ = N * (((⌊ε / (4 * C) * tt⌋₊ : ℝ) + 1) * (C / (2 * (⌈K⌉₊ : ℝ) * T))) := by ring
    _ < N * ε := by apply mul_lt_mul_of_pos_left _ hN0; linarith
    _ = ε * N := by ring

end LeStep

theorem le2_of_bound (hb : ∀ K : ℕ, 1 < K → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let T := (N + 1).nth Nat.Prime / N + 1
      ∀ d : ℕ, (∑ i ∈ range N, if max (primeGap i) (primeGap (i+1)) ≤ K * T ∧
        Nat.dist (primeGap i) (primeGap (i+1)) = d then (1 : ℝ) else 0) / N ≤
          C / ((K * T : ℕ) : ℝ)) : OMA.R_Erdos218_erdos_218_variants_le_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos218_erdos_218_variants_le_R2_H2_R1.H1
  intro g t strip total K hK ε hε
  have hc : 0 < ⌈K⌉₊ := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨C, hC, hev⟩ := hb (2 * ⌈K⌉₊) (by omega)
  refine ⟨ε / (4 * C), by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0,
    CollStep.cutoff_grows.eventually (eventually_gt_atTop (4 * C / ε))] with N hN hN0 hT
  exact LeStep.le2_bound C ε K hC hε hK N _ hN0 hT (t N) (LeStep.t_le N hN0)
    (LeStep.t_nonneg N) hN


theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_le_R2_H2_R1.H1 :=
  le2_of_bound (GeStep.main_of_bound TripleUpper.B TripleUpper.B_pos
    (fun x a c hx ha hc => TripleUpper.uniform x a c hx ha hc))
