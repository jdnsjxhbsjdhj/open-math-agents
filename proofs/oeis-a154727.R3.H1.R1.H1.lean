import OMAReductions.R_oeis_a154727_R3_H1_R1

-- Step oeis-a154727.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a154727.R3.H1.R1
-- Credit: @mattdax

/-
On this interval n² < 10⁵. Hence only divisors below 10 contribute,
and the only negative terms come from 2, 3, 5 and 7. Bound each of
these from below after multiplying by 500. A short table of rational
bounds on log n reduces the remaining comparisons to integer arithmetic.
Both primality and squarefreeness tables are checked in the kernel.
-/

-- Credit: @teamwong111 for the small-divisor estimate in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a154727.R3.lean#L21-L26 (via LTS Wiki)

namespace SmallDivisorBounds

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Lower and upper bounds for 100 log n. -/
private def lo (n : ℕ) : ℕ :=
  if n < 10 then 207 else if n < 15 then 230 else if n < 32 then 270 else
  if n < 64 then 346 else if n < 128 then 415 else 485

private def hi (n : ℕ) : ℕ :=
  if n < 10 then 231 else if n < 15 then 271 else if n < 32 then 347 else
  if n < 64 then 416 else if n < 128 then 486 else 624

private def cost (n l : ℕ) : ℕ := 2 * hi n - 5 * l

private def debt (n q : ℕ) : ℕ :=
  (if 2 ∣ q then cost n 69 else 0) +
  (if 3 ∣ q then cost n 109 else 0) +
  (if 5 ∣ q then cost n 160 else 0) +
  (if 7 ∣ q then cost n 160 else 0)

/-- Bit p marks a prime among 0 through 308. -/
private def pr (p : ℕ) : Bool :=
  Nat.testBit 260756538988659766570112987579750138930162986517306632831103860626516723598839340612457212076 p

/-- Bit q marks a squarefree integer among 0 through 616. -/
private def sf (q : ℕ) : Bool :=
  Nat.testBit 253647096580689797699539528948570753114615070132384255749161605168022545501181348607989600920122895390559760419937007877172926237276207633407378538897775940463393138247203779643783703790 q

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem primes_checked : ∀ p : Fin 309, pr p.val = true ↔ p.val.Prime := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem sf_checked : ∀ q : Fin 617, sf q.val = true ↔ Squarefree q.val := by
  decide +kernel

/-- Sum f over the eligible complements q = 2n - p with p < k. -/
private def tally (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => tally n f p + if pr p && sf (2 * n - p) then f (2 * n - p) else 0

private def row (n : ℕ) : Prop :=
  50000 * n + 2 * lo n * tally n (debt n) n < 2 * lo n * tally n (fun _ => 2 * lo n) n

private instance (n : ℕ) : Decidable (row n) := by unfold row; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rows₁ : ∀ i : Fin 100, row (i.val + 8) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rows₂ : ∀ i : Fin 100, row (i.val + 108) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rows₃ : ∀ i : Fin 101, row (i.val + 208) := by
  decide +kernel

private theorem rows_checked {n : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308) : row n := by
  by_cases h₁ : n < 108
  · have hr : row (n - 8 + 8) := rows₁ ⟨n - 8, by omega⟩
    rwa [Nat.sub_add_cancel hn] at hr
  by_cases h₂ : n < 208
  · have hr : row (n - 108 + 108) := rows₂ ⟨n - 108, by omega⟩
    rwa [Nat.sub_add_cancel (by omega : 108 ≤ n)] at hr
  · have hr : row (n - 208 + 208) := rows₃ ⟨n - 208, by omega⟩
    rwa [Nat.sub_add_cancel (by omega : 208 ≤ n)] at hr

private lemma tally_eq {n k : ℕ} (hn : n ≤ 308) (hk : k ≤ n) (f : ℕ → ℕ) :
    tally n f k = ∑ p ∈ (range k).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
      f (2 * n - p) := by
  rw [sum_filter]
  induction k with
  | zero => simp [tally]
  | succ p ih =>
    have hp : pr p = true ↔ p.Prime := primes_checked ⟨p, by omega⟩
    have hq : sf (2 * n - p) = true ↔ Squarefree (2 * n - p) :=
      sf_checked ⟨2 * n - p, by omega⟩
    rw [sum_range_succ, tally, ih (by omega)]
    simp only [Bool.and_eq_true, hp, hq]

private lemma bracket {n a b L H : ℕ} (ha : 0 < a) (han : a ≤ n) (hnb : n ≤ b)
    (hl : (L : ℝ) ≤ 100 * Real.log a) (hh : 100 * Real.log b ≤ (H : ℝ)) :
    (L : ℝ) ≤ 100 * Real.log n ∧ 100 * Real.log n ≤ (H : ℝ) := by
  have hn := ha.trans_le han
  have h₁ := Real.log_le_log (by exact_mod_cast ha : 0 < (a : ℝ))
    (by exact_mod_cast han : (a : ℝ) ≤ n)
  have h₂ := Real.log_le_log (by exact_mod_cast hn : 0 < (n : ℝ))
    (by exact_mod_cast hnb : (n : ℝ) ≤ b)
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num)),
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans hh⟩

set_option maxHeartbeats 800000 in
private lemma log_bounds {n : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308) :
    (lo n : ℝ) ≤ 100 * Real.log n ∧ 100 * Real.log n ≤ (hi n : ℝ) := by
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have l3 := Real.log_three_gt_d9
  have u3 := Real.log_three_lt_d9
  have l5 := Real.log_five_gt_d9
  have u5 := Real.log_five_lt_d9
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have h512 : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
    norm_num
  unfold lo hi
  split_ifs
  · refine bracket (a := 8) (b := 10) (by decide) (by omega) (by omega) ?_ ?_ <;>
      norm_num <;> linarith
  · refine bracket (a := 10) (b := 15) (by decide) (by omega) (by omega) ?_ ?_ <;>
      norm_num <;> linarith
  · refine bracket (a := 15) (b := 32) (by decide) (by omega) (by omega) ?_ ?_ <;>
      norm_num <;> linarith
  · refine bracket (a := 32) (b := 64) (by decide) (by omega) (by omega) ?_ ?_ <;>
      norm_num <;> linarith
  · refine bracket (a := 64) (b := 128) (by decide) (by omega) (by omega) ?_ ?_ <;>
      norm_num <;> linarith
  · refine bracket (a := 128) (b := 512) (by decide) (by omega) (by omega) ?_ ?_ <;>
      norm_num <;> linarith

/-- Beyond the units digit range the kernel is zero. -/
private lemma cutoff {n d : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308) (hd : 10 ≤ d) :
    2 * Real.log n / 5 ≤ Real.log d := by
  have hpos : 0 < n := by omega
  have hpow : (n : ℝ) ^ 2 ≤ (10 : ℝ) ^ 5 := by
    calc (n : ℝ) ^ 2 ≤ (308 : ℝ) ^ 2 := by gcongr; exact_mod_cast hu
      _ ≤ (10 : ℝ) ^ 5 := by norm_num
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact (show 2 * Real.log n / 5 ≤ Real.log 10 by linarith).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hd))

private lemma prime_cost {n d l : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308)
    (hd : d.Prime) (hl : (l : ℝ) ≤ 100 * Real.log d) :
    -(cost n l : ℝ) ≤ 500 * ((μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0) := by
  have hc : 2 * (hi n : ℝ) ≤ (cost n l : ℝ) + 5 * l := by
    exact_mod_cast (show 2 * hi n ≤ cost n l + 5 * l by unfold cost; omega)
  have hm : max (2 * Real.log n / 5 - Real.log d) 0 ≤ (cost n l : ℝ) / 500 :=
    max_le (by linarith [(log_bounds hn hu).2]) (by positivity)
  rw [moebius_apply_prime hd]
  push_cast
  linarith

private lemma single {n d : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308) (hd : 0 < d) :
    (if d = 1 then 2 * (lo n : ℝ) else 0) -
      ((if d = 2 then (cost n 69 : ℝ) else 0) +
       (if d = 3 then (cost n 109 : ℝ) else 0) +
       (if d = 5 then (cost n 160 : ℝ) else 0) +
       (if d = 7 then (cost n 160 : ℝ) else 0)) ≤
    500 * ((μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0) := by
  by_cases h : d < 10
  · interval_cases d <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero, zero_sub, sub_zero]
    · rw [moebius_apply_one, Int.cast_one, Nat.cast_one, Real.log_one, sub_zero, one_mul]
      linarith [(log_bounds hn hu).1, le_max_left (2 * Real.log n / 5) (0 : ℝ)]
    · exact prime_cost (d := 2) (l := 69) hn hu (by decide)
        (by norm_num; linarith [Real.log_two_gt_d9])
    · exact prime_cost (d := 3) (l := 109) hn hu (by decide)
        (by norm_num; linarith [Real.log_three_gt_d9])
    · simp [show μ 4 = 0 by decide +kernel]
    · exact prime_cost (d := 5) (l := 160) hn hu (by decide)
        (by norm_num; linarith [Real.log_five_gt_d9])
    · simp [show μ 6 = 1 by decide +kernel]
    · have h57 : Real.log 5 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
      exact prime_cost (d := 7) (l := 160) hn hu (by decide)
        (by norm_num; linarith [Real.log_five_gt_d9])
    · simp [show μ 8 = 0 by decide +kernel]
    · simp [show μ 9 = 0 by decide +kernel]
  · have hz := max_eq_right (sub_nonpos.mpr (cutoff hn hu (Nat.le_of_not_lt h)))
    simp [hz, show d ≠ 1 by omega, show d ≠ 2 by omega, show d ≠ 3 by omega,
      show d ≠ 5 by omega, show d ≠ 7 by omega]

private lemma sum_bound {n q : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308) (hq : 0 < q) :
    2 * (lo n : ℝ) - (debt n q : ℝ) ≤
      500 * ∑ d ∈ q.divisors, (μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0 := by
  have h := Finset.sum_le_sum (s := q.divisors)
    (fun _ hd => single hn hu (Nat.pos_of_mem_divisors hd))
  rw [← Finset.mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h
  simpa only [sum_ite_eq', Nat.mem_divisors, ne_eq, hq.ne', not_false_eq_true, and_true,
    one_dvd, ↓reduceIte,
    debt, Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero] using h

private lemma certified {n : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308) :
    50000 * (n : ℝ) < 2 * (lo n : ℝ) *
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
        (2 * (lo n : ℝ) - (debt n (2 * n - p) : ℝ)) := by
  have hr := rows_checked hn hu
  unfold row at hr
  have h : 50000 * (n : ℝ) + 2 * (lo n : ℝ) * (tally n (debt n) n : ℝ) <
      2 * (lo n : ℝ) * (tally n (fun _ => 2 * lo n) n : ℝ) := by exact_mod_cast hr
  rw [tally_eq hu le_rfl, tally_eq hu le_rfl] at h
  push_cast at h
  rw [sum_sub_distrib, mul_sub, lt_sub_iff_add_lt]
  exact h

private lemma unscale {n : ℕ} (hn : 8 ≤ n) (hu : n ≤ 308) {x : ℝ}
    (hx : 50000 * (n : ℝ) < 2 * (lo n : ℝ) * (500 * x)) :
    (n : ℝ) / (2 * Real.log n) < x := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hxpos : 0 < x := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * (lo n : ℝ) by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 500 by norm_num) h)
    exact (not_lt_of_ge (h'.trans (by positivity))) hx
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (log_bounds hn hu).1 hxpos.le]

end SmallDivisorBounds

open Finset SmallDivisorBounds

theorem OMA.solution : OMA.R_oeis_a154727_R3_H1_R1.H1 := by
  intro n hn hu
  apply unscale hn hu
  apply lt_of_lt_of_le (certified hn hu)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpn := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  exact sum_bound hn hu (by omega)
