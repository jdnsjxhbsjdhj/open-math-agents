import OMAStatements.S_oeis_a284026

-- Credit: @ipt01titus
/-!
# A284026 from a one-sided bound on partial sums

Group the two digits two ticks apart. After cancelling the moving front
between a pair and its translate by eight, all that remains is a binary
loss d. The no-repeat property makes this loss nonnegative. Its contribution
is 512 now and -2 eight indices earlier. Even a single loss would eventually
keep every partial sum at least 510, so a cofinal upper bound suffices.

The three tasks are a dynamical identity, a bound on unboundedly many sums
and a finite prefix. For the identity, the intended d k is one minus the
sum of the bits at (1,0) at times k+22 and k+24. The bound is open.
The conjectures are by Chai Wah Wu, https://oeis.org/A284026.
-/

namespace OMA.R_oeis_a284026_R2
open OMA.S_oeis_a284026 (a)
open PowerSeries Finset

/-- The paired eight-step difference is driven by a binary sequence. -/
def H1 : Prop :=
  ∃ d : ℕ → ℤ, (∀ k, 0 ≤ d k ∧ d k ≤ 1) ∧ ∀ k,
    a (k+32) + a (k+30) - 256 * (a (k+24) + a (k+22)) + 1020 =
      512 * d k - 2 * d (k+8)

/-- Just one strict upper bound for arbitrarily long initial sums. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧
    ∑ k ∈ range N, (a (k+32) + a (k+30) - 256 * (a (k+24) + a (k+22)) + 1020) < 510

/-- The finite input to the coefficient calculation. -/
def H3 : Prop :=
  ∀ n : ℕ, n < 33 → a n = match n with
    | 0 => 1
    | 1 => 3
    | 2 => 7
    | 3 => 13
    | 4 => 25
    | 5 => 59
    | 6 => 127
    | 7 => 215
    | 8 => 407
    | 9 => 957
    | 10 => 2029
    | 11 => 3429
    | 12 => 6437
    | 13 => 15245
    | 14 => 32665
    | 15 => 55067
    | 16 => 103967
    | 17 => 245271
    | 18 => 518935
    | 19 => 876821
    | 20 => 1646865
    | 21 => 3899667
    | 22 => 8355843
    | 23 => 14090241
    | 24 => 26607617
    | 25 => 62783491
    | 26 => 132841475
    | 27 => 224460801
    | 28 => 421593089
    | 29 => 998309891
    | 30 => 2139095043
    | 31 => 3607101441
    | 32 => 6811549697
    | _ => 0

/-- Two cofinal estimates force the loss to vanish. The first puts a second
unit in the next eight places if there was already a loss. The second estimate
can no longer hold once both units are inside the summation range. -/
theorem rigidity (d : ℕ → ℤ) (hd : ∀ k, 0 ≤ d k ∧ d k ≤ 1)
    (small : ∀ K : ℕ, ∃ N : ℕ, K ≤ N ∧
      ∑ k ∈ range N, (512 * d k - 2 * d (k+8)) < 510) :
    ∀ k, d k = 0 := by
  let S := fun n => ∑ k ∈ range n, d k
  have mono : Monotone S := by
    intro m n h
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => (hd i).1)
  have cap (n : ℕ) : S (n+8) ≤ S n + 8 := by
    unfold S
    rw [sum_range_add]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ _j ∈ range 8, (1:ℤ) := sum_le_sum fun i _ => (hd (n+i)).2
      _ = 8 := by simp
  have estimate (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ 512 * S n - 2 * S (n+8) < 510 := by
    obtain ⟨n, hn, bound⟩ := small k
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at bound
    have shifted : S (n+8) = S 8 + ∑ i ∈ range n, d (i+8) := by
      unfold S
      rw [Nat.add_comm n 8, sum_range_add]
      simp only [Nat.add_comm 8]
    have pos : 0 ≤ S 8 := sum_nonneg (fun i _ => (hd i).1)
    refine ⟨n,hn,?_⟩
    change 512 * S n - 2 * (∑ i ∈ range n, d (i+8)) < 510 at bound
    omega
  intro k
  by_contra h
  have pos := (hd k).1
  have one : d k ≤ S (k+1) :=
    single_le_sum (f := d) (fun i _ => (hd i).1) (mem_range.mpr (by omega))
  obtain ⟨n, hn, first⟩ := estimate (k+1)
  obtain ⟨m, hm, second⟩ := estimate (n+8)
  have before := mono hn
  have after := mono hm
  have last := cap m
  omega

lemma paired_balance (form : H1) (bound : H2) (k : ℕ) :
    a (k+32) + a (k+30) - 256 * (a (k+24) + a (k+22)) + 1020 = 0 := by
  obtain ⟨d, hd, eq⟩ := form
  have zero : ∀ i, d i = 0 := by
    apply rigidity d hd
    intro K
    obtain ⟨N,hN,hs⟩ := bound K
    exact ⟨N,hN,by simpa only [eq] using hs⟩
  rw [eq, zero, zero]
  norm_num

lemma recurrence (form : H1) (bound : H2) (n : ℕ) (hn : 33 ≤ n) :
    a n = a (n-1) - a (n-2) + a (n-3) + 256 * a (n-8) - 256 * a (n-9) +
      256 * a (n-10) - 256 * a (n-11) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+33 := ⟨n-33,by omega⟩
  change a (k+33) = a (k+32) - a (k+31) + a (k+30) + 256 * a (k+25) -
    256 * a (k+24) + 256 * a (k+23) - 256 * a (k+22)
  linear_combination paired_balance form bound (k+1) - paired_balance form bound k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284026.R1.lean (via LTS Wiki)
-- Adapted from the R1 coefficient comparison to work directly with a.
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a284026.main := by
  intro form bound initVals
  unfold H3 at initVals
  have recur := recurrence form bound
  constructor
  · intro n hn
    exact_mod_cast recur n hn
  let F : PowerSeries ℚ := mk (fun n => (a n : ℚ))
  change F * (256 * X ^ 11 - 256 * X ^ 10 + 256 * X ^ 9 - 256 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1) = 4096 * X ^ 32 + 5120 * X ^ 30 + 1024 * X ^ 28 + 2560 * X ^ 27 - 1024 * X ^ 26 + 1536 * X ^ 25 - 4368 * X ^ 24 - 2560 * X ^ 23 - 3348 * X ^ 22 - 2560 * X ^ 21 - 772 * X ^ 20 - 10 * X ^ 19 - 1020 * X ^ 18 + 378 * X ^ 17 - 240 * X ^ 16 - 22 * X ^ 15 - 52 * X ^ 14 - 32 * X ^ 13 - 16 * X ^ 12 - 98 * X ^ 11 - 16 * X ^ 10 + 126 * X ^ 9 + 4 * X ^ 8 + 122 * X ^ 7 + 80 * X ^ 6 + 40 * X ^ 5 + 16 * X ^ 4 + 8 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1
  have lhs : F * (256 * X ^ 11 - 256 * X ^ 10 + 256 * X ^ 9 - 256 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ) = F + (-1:ℤ) • (F*X^1) + (1:ℤ) • (F*X^2) + (-1:ℤ) • (F*X^3) + (-256:ℤ) • (F*X^8) + (256:ℤ) • (F*X^9) + (-256:ℤ) • (F*X^10) + (256:ℤ) • (F*X^11) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have rhs : (4096 * X ^ 32 + 5120 * X ^ 30 + 1024 * X ^ 28 + 2560 * X ^ 27 - 1024 * X ^ 26 + 1536 * X ^ 25 - 4368 * X ^ 24 - 2560 * X ^ 23 - 3348 * X ^ 22 - 2560 * X ^ 21 - 772 * X ^ 20 - 10 * X ^ 19 - 1020 * X ^ 18 + 378 * X ^ 17 - 240 * X ^ 16 - 22 * X ^ 15 - 52 * X ^ 14 - 32 * X ^ 13 - 16 * X ^ 12 - 98 * X ^ 11 - 16 * X ^ 10 + 126 * X ^ 9 + 4 * X ^ 8 + 122 * X ^ 7 + 80 * X ^ 6 + 40 * X ^ 5 + 16 * X ^ 4 + 8 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 : PowerSeries ℚ) = (4096:ℤ) • X^32 + (5120:ℤ) • X^30 + (1024:ℤ) • X^28 + (2560:ℤ) • X^27 + (-1024:ℤ) • X^26 + (1536:ℤ) • X^25 + (-4368:ℤ) • X^24 + (-2560:ℤ) • X^23 + (-3348:ℤ) • X^22 + (-2560:ℤ) • X^21 + (-772:ℤ) • X^20 + (-10:ℤ) • X^19 + (-1020:ℤ) • X^18 + (378:ℤ) • X^17 + (-240:ℤ) • X^16 + (-22:ℤ) • X^15 + (-52:ℤ) • X^14 + (-32:ℤ) • X^13 + (-16:ℤ) • X^12 + (-98:ℤ) • X^11 + (-16:ℤ) • X^10 + (126:ℤ) • X^9 + (4:ℤ) • X^8 + (122:ℤ) • X^7 + (80:ℤ) • X^6 + (40:ℤ) • X^5 + (16:ℤ) • X^4 + (8:ℤ) • X^3 + (5:ℤ) • X^2 + (2:ℤ) • X^1 + (1:ℤ) • X^0 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_zsmul,coeff_mul_X_pow',F,coeff_mk,coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn : 33 ≤ n
  · have hr := recur n hn
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega,
      show n ≠ 32 by omega, show n ≠ 30 by omega, show n ≠ 28 by omega, show n ≠ 27 by omega, show n ≠ 26 by omega, show n ≠ 25 by omega, show n ≠ 24 by omega, show n ≠ 23 by omega, show n ≠ 22 by omega, show n ≠ 21 by omega, show n ≠ 20 by omega, show n ≠ 19 by omega, show n ≠ 18 by omega, show n ≠ 17 by omega, show n ≠ 16 by omega, show n ≠ 15 by omega, show n ≠ 14 by omega, show n ≠ 13 by omega, show n ≠ 12 by omega, show n ≠ 11 by omega, show n ≠ 10 by omega, show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega,ite_true,ite_false]
    have hRat : (a n : ℚ) = a (n-1) - a (n-2) + a (n-3) + 256*a (n-8) - 256*a (n-9) + 256*a (n-10) - 256*a (n-11) := by exact_mod_cast hr
    norm_num
    linarith [hRat]
  · rw [initVals n (by omega), initVals (n-1) (by omega), initVals (n-2) (by omega), initVals (n-3) (by omega), initVals (n-8) (by omega), initVals (n-9) (by omega), initVals (n-10) (by omega), initVals (n-11) (by omega)]
    interval_cases n <;> norm_num

end OMA.R_oeis_a284026_R2
