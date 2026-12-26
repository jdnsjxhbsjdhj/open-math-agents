import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
The difference of two logarithmic divisor sums gives the Barban–Vehov weight.
The small product range uses a floor error and diagonalizes the least common multiple
average by summing the totients of common divisors.
The large product range expands the complementary divisor sums into a term
supported on prime powers and a product of two tails. The same identity also
handles cutoffs above the summation limit.

See S. Graham, J. Number Theory 10 (1978), 83–94, and C. An, arXiv:2206.10104,
Theorem 1.3 and Sections 4–6.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset

private noncomputable def bvWeight (w y : ℝ) (d : ℕ) : ℝ :=
  if (d : ℝ) ≤ w then (ArithmeticFunction.moebius d : ℝ)
  else if (d : ℝ) ≤ y then
    (ArithmeticFunction.moebius d : ℝ) * (Real.log (y / (d : ℝ)) / Real.log (y / w))
  else 0

private def Target : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (w y : ℝ), 2 ≤ w → 2 * w ≤ y →
      ∀ N : ℕ,
        ∑ n ∈ Finset.Ioc ⌊w⌋₊ N, (∑ d ∈ n.divisors, bvWeight w y d) ^ 2 ≤
          C * (N : ℝ) / Real.log (y / w)

private noncomputable def grahamWeight (u : ℝ) (d : ℕ) : ℝ :=
  if (d : ℝ) ≤ u then (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d)
  else 0

private noncomputable def grahamCoeff (u : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, grahamWeight u d

private noncomputable def grahamMoment (w y : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, grahamCoeff w n * grahamCoeff y n

private noncomputable def lcmAverage (w y : ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 ⌊w⌋₊, ∑ e ∈ Ioc 0 ⌊y⌋₊,
    (grahamWeight w d * grahamWeight y e) / (d.lcm e : ℝ)

-- Graham, Journal of Number Theory 10 (1978), pp. 83–94.
-- When w * y ≤ N, counting multiples reduces the moment to this average.
def H1 : Prop :=
  let weight (u : ℝ) (d : ℕ) : ℝ :=
    if (d : ℝ) ≤ u then (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d) else 0
  let coeff (u : ℝ) (r : ℕ) : ℝ :=
    ∑ d ∈ Ioc 0 ⌊u⌋₊, if r ∣ d then weight u d / (d : ℝ) else 0
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (w y : ℝ), 1 ≤ w → w ≤ y →
    |(∑ r ∈ Ioc 0 ⌊w⌋₊, (r.totient : ℝ) * coeff w r * coeff y r) - Real.log w| ≤ C

-- The terms supported on prime powers in the complementary divisor expansion.
def H2 : Prop :=
  let tail (u : ℝ) (n : ℕ) : ℝ :=
    ∑ d ∈ n.divisors, if u < (d : ℝ) then
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / u) else 0
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (w y : ℝ) (N : ℕ), 1 ≤ w → w ≤ y → y ≤ N →
    |(∑ n ∈ Ioc 1 N, ArithmeticFunction.vonMangoldt n *
        (ArithmeticFunction.vonMangoldt n + tail w n + tail y n)) -
      (N : ℝ) * Real.log (w * y / N)| ≤ C * N

-- The omitted divisors give a complementary sum with the reversed logarithm.
def H3 : Prop :=
  ∀ (u : ℝ) (n : ℕ), 1 < n → 0 < u →
    (∑ d ∈ n.divisors, if (d : ℝ) ≤ u then
      (ArithmeticFunction.moebius d : ℝ) * Real.log (u / d) else 0) =
    ArithmeticFunction.vonMangoldt n +
      ∑ d ∈ n.divisors, if u < (d : ℝ) then
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / u) else 0

-- The remaining term in the large product range.
def H4 : Prop :=
  let tail (u : ℝ) (n : ℕ) : ℝ :=
    ∑ d ∈ n.divisors, if u < (d : ℝ) then
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / u) else 0
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (w y : ℝ) (N : ℕ),
    1 ≤ w → w ≤ y → y ≤ N → (N : ℝ) < w * y →
    |(∑ n ∈ Ioc 1 N, tail w n * tail y n) - (N : ℝ) * Real.log ((N : ℝ) / y)| ≤ C * N

section Proof

private theorem coeff_saturated (h : H3) (u : ℝ) (n : ℕ) (hn : 1 < n) (hu : (n : ℝ) ≤ u) :
    grahamCoeff u n = ArithmeticFunction.vonMangoldt n := by
  have hu0 : 0 < u := (by exact_mod_cast (show 0 < n by omega) : 0 < (n : ℝ)).trans_le hu
  have htail : (∑ d ∈ n.divisors, if u < (d : ℝ) then
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / u) else 0) = 0 := by
    apply sum_eq_zero
    intro d hd
    have hdle : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    have hdu : (d : ℝ) ≤ u := (by exact_mod_cast hdle : (d : ℝ) ≤ n).trans hu
    rw [if_neg (not_lt_of_ge hdu)]
  have hc := h u n hn hu0
  change grahamCoeff u n = _ at hc
  rwa [htail, add_zero] at hc

private theorem totient_gcd_sum {A d e : ℕ} (hd : 0 < d) (hdA : d ≤ A) :
    (∑ r ∈ Ioc 0 A, if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) = (d.gcd e : ℝ) := by
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left _ hd
  have hfilter : (Ioc 0 A).filter (fun r => r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
    ext r
    rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2, hg.ne'⟩
    · intro h
      exact ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.1 hd, (Nat.le_of_dvd hd h.1.1).trans hdA⟩, h.1⟩
  rw [← sum_filter, hfilter, ← Nat.cast_sum, Nat.sum_totient]

private theorem lcm_diagonal (A B : ℕ) (a b : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 A, ∑ e ∈ Ioc 0 B, a d * b e / (d.lcm e : ℝ)) =
      ∑ r ∈ Ioc 0 A, (r.totient : ℝ) *
        (∑ d ∈ Ioc 0 A, if r ∣ d then a d / (d : ℝ) else 0) *
        (∑ e ∈ Ioc 0 B, if r ∣ e then b e / (e : ℝ) else 0) := by
  calc
    _ = ∑ d ∈ Ioc 0 A, ∑ e ∈ Ioc 0 B, ∑ r ∈ Ioc 0 A,
        if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (a d / (d : ℝ)) * (b e / (e : ℝ)) else 0 := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      have hd0 := (mem_Ioc.mp hd).1
      have he0 := (mem_Ioc.mp he).1
      have hdl : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have hel : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
      have hl : (d.lcm e : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd0 he0).ne'
      have hcross : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d e
      calc
        _ = (d.gcd e : ℝ) * (a d / (d : ℝ)) * (b e / (e : ℝ)) := by
          field_simp [hdl, hel, hl]
          linear_combination -(a d * b e) * hcross
        _ = _ := by
          rw [← totient_gcd_sum hd0 (mem_Ioc.mp hd).2, sum_mul, sum_mul]
          apply sum_congr rfl
          intro r _
          split_ifs <;> simp
    _ = ∑ d ∈ Ioc 0 A, ∑ r ∈ Ioc 0 A, ∑ e ∈ Ioc 0 B,
        if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (a d / (d : ℝ)) * (b e / (e : ℝ)) else 0 := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ Ioc 0 A, ∑ d ∈ Ioc 0 A, ∑ e ∈ Ioc 0 B,
        if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (a d / (d : ℝ)) * (b e / (e : ℝ)) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      conv_rhs => rw [mul_assoc, sum_mul, mul_sum]
      apply sum_congr rfl
      intro d _
      conv_rhs => rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases hd : r ∣ d <;> by_cases he : r ∣ e <;> simp [hd, he, mul_assoc]

private theorem weight_eq (w y : ℝ) (hw : 0 < w) (hwy : w < y) (d : ℕ) (hd : 0 < d) :
    bvWeight w y d = (grahamWeight y d - grahamWeight w d) / Real.log (y / w) := by
  have hy : 0 < y := hw.trans hwy
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases hdw : (d : ℝ) ≤ w
  · simp only [bvWeight, grahamWeight, if_pos hdw, if_pos (hdw.trans hwy.le)]
    rw [Real.log_div hy.ne' hd'.ne', Real.log_div hw.ne' hd'.ne',
      Real.log_div hy.ne' hw.ne']
    have hne : Real.log y - Real.log w ≠ 0 :=
      sub_ne_zero.mpr (Real.log_lt_log hw hwy).ne'
    apply (eq_div_iff hne).mpr
    ring
  · by_cases hdy : (d : ℝ) ≤ y
    · simp only [bvWeight, grahamWeight, if_neg hdw, if_pos hdy, sub_zero]
      ring
    · simp [bvWeight, grahamWeight, hdw, hdy]

private theorem coeff_eq (w y : ℝ) (hw : 0 < w) (hwy : w < y) (n : ℕ) :
    ∑ d ∈ n.divisors, bvWeight w y d =
      (grahamCoeff y n - grahamCoeff w n) / Real.log (y / w) := by
  simp only [grahamCoeff, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro d hd
  exact weight_eq w y hw hwy d (Nat.pos_of_mem_divisors hd)

private theorem log_sum (u : ℝ) (hu : 0 < u) (m : ℕ) :
    ∑ d ∈ Ioc 0 m, Real.log (u / (d : ℝ)) =
      (m : ℝ) * Real.log u - Real.log (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le m) _, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), Real.log_div hu.ne' (by positivity),
      Nat.cast_succ]
    ring

private theorem weight_abs_sum (u : ℝ) (hu : 1 ≤ u) :
    ∑ d ∈ Ioc 0 ⌊u⌋₊, |grahamWeight u d| ≤ u := by
  let m := ⌊u⌋₊
  have hu0 : 0 < u := by linarith
  have hm : 0 < m := (show 1 ≤ m from Nat.le_floor (by simpa using hu))
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hst := Stirling.le_log_factorial_stirling hm.ne'
  have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hfac : (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by linarith
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos hu0 hm0)) hm0.le
  have hrew : (m : ℝ) * (u / m - 1) = u - m := by
    field_simp [hm0.ne']
  rw [hrew, Real.log_div hu0.ne' hm0.ne', mul_sub] at hlog
  calc
    ∑ d ∈ Ioc 0 m, |grahamWeight u d| ≤ ∑ d ∈ Ioc 0 m, Real.log (u / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
      have hdle : (d : ℝ) ≤ u := (Nat.le_floor_iff hu0.le).mp (mem_Ioc.mp hd).2
      have hlogd : 0 ≤ Real.log (u / (d : ℝ)) :=
        Real.log_nonneg ((le_div_iff₀ hd0).mpr (by simpa using hdle))
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [grahamWeight, if_pos hdle, abs_mul, abs_of_nonneg hlogd]
      exact mul_le_of_le_one_left hlogd hmu
    _ ≤ u := by rw [log_sum u hu0 m]; linarith

private theorem coeff_filter (u : ℝ) (n : ℕ) (hn : 0 < n) :
    grahamCoeff u n = ∑ d ∈ Ioc 0 ⌊u⌋₊, if d ∣ n then grahamWeight u d else 0 := by
  rw [grahamCoeff, ← sum_filter]
  symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩
  · intro d hd hnot
    have hdpos := Nat.pos_of_mem_divisors hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdu : ¬ (d : ℝ) ≤ u := by
      intro h
      exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hdpos, Nat.le_floor h⟩, hdvd⟩)
    simp [grahamWeight, hdu]

private theorem moment_floor (w y : ℝ) (N : ℕ) :
    grahamMoment w y N =
      ∑ d ∈ Ioc 0 ⌊w⌋₊, ∑ e ∈ Ioc 0 ⌊y⌋₊,
        ((N / d.lcm e : ℕ) : ℝ) * (grahamWeight w d * grahamWeight y e) := by
  unfold grahamMoment
  have hD (n : ℕ) (hn : n ∈ Ioc 0 N) :
      grahamCoeff w n * grahamCoeff y n =
        ∑ d ∈ Ioc 0 ⌊w⌋₊, ∑ e ∈ Ioc 0 ⌊y⌋₊,
          if d.lcm e ∣ n then grahamWeight w d * grahamWeight y e else 0 := by
    rw [coeff_filter w n (mem_Ioc.mp hn).1, coeff_filter y n (mem_Ioc.mp hn).1]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]
  rw [sum_congr rfl hD, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

private theorem div_error (N k : ℕ) (hk : 0 < k) :
    |((N / k : ℕ) : ℝ) - (N : ℝ) / k| ≤ 1 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hupper : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
  have hlow : (N : ℝ) / k ≤ ((N / k : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hk').mpr
    have hnat : N < (N / k + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    exact_mod_cast hnat.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem moment_approx (w y : ℝ) (hw : 1 ≤ w) (hy : 1 ≤ y) (N : ℕ) :
    |grahamMoment w y N - (N : ℝ) * lcmAverage w y| ≤ w * y := by
  rw [moment_floor w y, lcmAverage]
  have heq :
      (∑ d ∈ Ioc 0 ⌊w⌋₊, ∑ e ∈ Ioc 0 ⌊y⌋₊,
        ((N / d.lcm e : ℕ) : ℝ) * (grahamWeight w d * grahamWeight y e)) -
        (N : ℝ) * (∑ d ∈ Ioc 0 ⌊w⌋₊, ∑ e ∈ Ioc 0 ⌊y⌋₊,
          grahamWeight w d * grahamWeight y e / (d.lcm e : ℝ)) =
      ∑ d ∈ Ioc 0 ⌊w⌋₊, ∑ e ∈ Ioc 0 ⌊y⌋₊,
        (((N / d.lcm e : ℕ) : ℝ) - (N : ℝ) / (d.lcm e : ℝ)) *
          (grahamWeight w d * grahamWeight y e) := by
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    ring
  rw [heq]
  calc
    _ ≤ ∑ d ∈ Ioc 0 ⌊w⌋₊, ∑ e ∈ Ioc 0 ⌊y⌋₊,
        |grahamWeight w d| * |grahamWeight y e| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
      have hk := Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1
      rw [abs_mul, abs_mul (grahamWeight w d)]
      exact mul_le_of_le_one_left (by positivity) (div_error N (d.lcm e) hk)
    _ ≤ w * y := by
      simp only [← mul_sum, ← sum_mul]
      exact mul_le_mul (weight_abs_sum w hw) (weight_abs_sum y hy)
        (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)

private noncomputable def grahamTail (u : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if u < (d : ℝ) then
    (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / u) else 0

private theorem moment_expand (hs : H3) (w y : ℝ) (N : ℕ)
    (hw : 1 ≤ w) (hy : 1 ≤ y) (hN : 1 ≤ N) :
    grahamMoment w y N = Real.log w * Real.log y +
      (∑ n ∈ Ioc 1 N, ArithmeticFunction.vonMangoldt n *
        (ArithmeticFunction.vonMangoldt n + grahamTail w n + grahamTail y n)) +
      (∑ n ∈ Ioc 1 N, grahamTail w n * grahamTail y n) := by
  have hsplit : Ioc 0 N = insert 1 (Ioc 1 N) := by
    ext n
    simp only [mem_Ioc, mem_insert]
    omega
  have hone (u : ℝ) (hu : 1 ≤ u) : grahamCoeff u 1 = Real.log u := by
    simp [grahamCoeff, grahamWeight, hu]
  unfold grahamMoment
  rw [hsplit, sum_insert (by simp), hone w hw, hone y hy, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hw' : grahamCoeff w n = ArithmeticFunction.vonMangoldt n + grahamTail w n :=
    hs w n (mem_Ioc.mp hn).1 (by linarith)
  have hy' : grahamCoeff y n = ArithmeticFunction.vonMangoldt n + grahamTail y n :=
    hs y n (mem_Ioc.mp hn).1 (by linarith)
  rw [hw', hy']
  ring

private theorem log_prod_le {w y : ℝ} {N : ℕ} (hw : 1 ≤ w) (hy : 1 ≤ y)
    (hwN : w ≤ N) (hyN : y ≤ N) :
    |Real.log w * Real.log y| ≤ 4 * (N : ℝ) := by
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hlog (u : ℝ) (hu : 1 ≤ u) (huN : u ≤ (N : ℝ)) :
      Real.log u ≤ 2 * Real.sqrt N := by
    have h := Real.log_le_rpow_div hN0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    linarith [Real.log_le_log (show 0 < u by linarith) huN]
  have hmul := mul_le_mul (hlog w hw hwN) (hlog y hy hyN)
    (Real.log_nonneg hy) (by positivity : 0 ≤ 2 * Real.sqrt N)
  rw [abs_of_nonneg (mul_nonneg (Real.log_nonneg hw) (Real.log_nonneg hy))]
  calc
    _ ≤ (2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) := hmul
    _ = 4 * (N : ℝ) := by nlinarith only [Real.sq_sqrt hN0]

private theorem of_moments : H1 → H2 → H3 → H4 → Target := by
  rintro ⟨C₁, hC₁, hsmall⟩ ⟨C₂, hC₂, hprimes⟩ hsaturation ⟨C₄, hC₄, htails⟩
  let K := max (C₁ + 1) (C₂ + C₄ + 4)
  have hK : 0 ≤ K := (by positivity : 0 ≤ C₂ + C₄ + 4).trans (le_max_right _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 4 * K / Real.log 2, by positivity, ?_⟩
  intro w y hw hwy N
  have hwpos : 0 < w := by linarith
  have hwy' : w < y := by linarith
  let L := Real.log (y / w)
  have hLlo : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by
    rw [le_div_iff₀ hwpos]; exact hwy)
  have hLpos : 0 < L := hlog2.trans_le hLlo
  by_cases hNw : (N : ℝ) ≤ w
  · have hempty : Ioc ⌊w⌋₊ N = ∅ :=
      Ioc_eq_empty_of_le (Nat.le_floor hNw)
    rw [hempty, sum_empty]
    positivity
  set v := min y (N : ℝ)
  have hvw : w ≤ v := le_min hwy'.le (le_of_not_ge hNw)
  have hvN : v ≤ (N : ℝ) := min_le_right _ _
  have hvy : v ≤ y := min_le_left _ _
  have hw1 : 1 ≤ w := by linarith
  have hv1 : 1 ≤ v := hw1.trans hvw
  have hNnonneg : 0 ≤ (N : ℝ) := by positivity
  have moment (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ (N : ℝ)) :
      |grahamMoment a b N - (N : ℝ) * Real.log a| ≤ K * N := by
    by_cases hp : a * b ≤ (N : ℝ)
    · have happrox := moment_approx a b ha (ha.trans hab) N
      have hbnd : |lcmAverage a b - Real.log a| ≤ C₁ := by
        rw [lcmAverage, lcm_diagonal]
        exact hsmall a b ha hab
      have hmain := mul_le_mul_of_nonneg_left hbnd hNnonneg
      calc
        |grahamMoment a b N - (N : ℝ) * Real.log a| =
            |(grahamMoment a b N - (N : ℝ) * lcmAverage a b) +
              (N : ℝ) * (lcmAverage a b - Real.log a)| := by congr 1; ring
        _ ≤ |grahamMoment a b N - (N : ℝ) * lcmAverage a b| +
              (N : ℝ) * |lcmAverage a b - Real.log a| := by
          simpa only [abs_mul, abs_of_nonneg hNnonneg] using
            abs_add_le (grahamMoment a b N - (N : ℝ) * lcmAverage a b)
              ((N : ℝ) * (lcmAverage a b - Real.log a))
        _ ≤ (C₁ + 1) * N := by linarith
        _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_left _ _) hNnonneg
    · have hb1 : 1 ≤ b := ha.trans hab
      have hN1 : 1 ≤ N := by exact_mod_cast hb1.trans hb
      have ha0 : 0 < a := by linarith
      have hb0 : 0 < b := by linarith
      have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      let P := ∑ n ∈ Ioc 1 N, ArithmeticFunction.vonMangoldt n *
        (ArithmeticFunction.vonMangoldt n + grahamTail a n + grahamTail b n)
      let S := ∑ n ∈ Ioc 1 N, grahamTail a n * grahamTail b n
      have hP : |P - (N : ℝ) * Real.log (a * b / N)| ≤ C₂ * N := hprimes a b N ha hab hb
      have hS : |S - (N : ℝ) * Real.log ((N : ℝ) / b)| ≤ C₄ * N :=
        htails a b N ha hab hb (lt_of_not_ge hp)
      have hlogsum : (N : ℝ) * Real.log (a * b / N) +
          (N : ℝ) * Real.log ((N : ℝ) / b) = (N : ℝ) * Real.log a := by
        rw [Real.log_div (mul_ne_zero ha0.ne' hb0.ne') hN0.ne', Real.log_mul ha0.ne' hb0.ne',
          Real.log_div hN0.ne' hb0.ne']
        ring
      have hexpand : grahamMoment a b N = Real.log a * Real.log b + P + S :=
        moment_expand hsaturation a b N ha hb1 hN1
      calc
        _ = |(Real.log a * Real.log b + (P - (N : ℝ) * Real.log (a * b / N))) +
            (S - (N : ℝ) * Real.log ((N : ℝ) / b))| := by
          rw [hexpand]
          congr 1
          linarith only [hlogsum]
        _ ≤ |Real.log a * Real.log b + (P - (N : ℝ) * Real.log (a * b / N))| +
            |S - (N : ℝ) * Real.log ((N : ℝ) / b)| := abs_add_le _ _
        _ ≤ (C₂ + C₄ + 4) * N := by
          have hlogprod := log_prod_le ha hb1 (hab.trans hb) hb
          have hsum := abs_add_le (Real.log a * Real.log b) (P - (N : ℝ) * Real.log (a * b / N))
          linarith only [hP, hS, hlogprod, hsum]
        _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_right _ _) hNnonneg
  have henergy :
      ∑ n ∈ Ioc 0 N, (grahamCoeff v n - grahamCoeff w n) ^ 2 ≤
        (N : ℝ) * L + 4 * K * N := by
    have heq : ∑ n ∈ Ioc 0 N, (grahamCoeff v n - grahamCoeff w n) ^ 2 =
        grahamMoment v v N + grahamMoment w w N - 2 * grahamMoment w v N := by
      simp only [grahamMoment, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      ring
    rw [heq]
    have hvv := (abs_le.mp (moment v v hv1 le_rfl hvN)).2
    have hww := (abs_le.mp (moment w w hw1 le_rfl (hvw.trans hvN))).2
    have hwv := (abs_le.mp (moment w v hw1 hvw hvN)).1
    have hvlog : Real.log v - Real.log w ≤ L := by
      dsimp [L]
      rw [Real.log_div (hwpos.trans hwy').ne' hwpos.ne']
      linarith [Real.log_le_log (show 0 < v by linarith) hvy]
    have hmul := mul_le_mul_of_nonneg_left hvlog hNnonneg
    linarith only [hvv, hww, hwv, hmul, show (N : ℝ) * (Real.log v - Real.log w) =
      (N : ℝ) * Real.log v - (N : ℝ) * Real.log w from mul_sub ..]
  have hrestrict :
      ∑ n ∈ Ioc ⌊w⌋₊ N, (grahamCoeff v n - grahamCoeff w n) ^ 2 ≤
        (N : ℝ) * L + 4 * K * N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => sq_nonneg _)) henergy
    intro n hn
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2⟩
  have hsum :
      ∑ n ∈ Ioc ⌊w⌋₊ N, (∑ d ∈ n.divisors, bvWeight w y d) ^ 2 =
        (∑ n ∈ Ioc ⌊w⌋₊ N, (grahamCoeff v n - grahamCoeff w n) ^ 2) / L ^ 2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro n hn
    have he : grahamCoeff y n = grahamCoeff v n := by
      change grahamCoeff y n = grahamCoeff (min y (N : ℝ)) n
      by_cases h : y ≤ (N : ℝ)
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h)]
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Ioc.mp hn).2
        have hfloor : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
        have hn1 : 1 < n := by have := (mem_Ioc.mp hn).1; omega
        rw [coeff_saturated hsaturation y n hn1 (hnN.trans (le_of_not_ge h)),
          coeff_saturated hsaturation _ n hn1 hnN]
    rw [coeff_eq w y hwpos hwy', he, div_pow]
  rw [hsum]
  refine (div_le_div_of_nonneg_right hrestrict (sq_nonneg _)).trans ?_
  have hconst : 4 * K ≤ (4 * K / Real.log 2) * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hLlo (by positivity)
  have hscaled := mul_le_mul_of_nonneg_right hconst hNnonneg
  apply (div_le_iff₀ (sq_pos_of_pos hLpos)).mpr
  calc
    (N : ℝ) * L + 4 * K * N ≤ (1 + 4 * K / Real.log 2) * N * L := by
      linear_combination hscaled
    _ = ((1 + 4 * K / Real.log 2) * N / L) * L ^ 2 := by
      field_simp [hLpos.ne']

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  of_moments

end Proof

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
