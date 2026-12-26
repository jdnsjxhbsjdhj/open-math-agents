import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677, formalized by the
-- Formal Conjectures authors. Reductions by @sntntHb, @tshephard-ca
-- (citing @MacChan1203 and Danesh–Bianchetti), and @Ethan-prog-netizen.
-- Related common-divisor observations in root notes by @Ethant35 and
-- @vincentmstark-spec. The elementary log factorial estimates g_mono
-- through T_bounds adapt @meishijin10086's Nagura (1952) formalization
-- for Erdos677 in PR #344810. Its ladder idea is also used here.
--
-- Distance-two case. We reuse our adjacent-case explicit Chebyshev
-- bounds for R1.H4.R2.H1.R2.H2, including two weighted factorial
-- certificates found by linear programming. The gaps between the
-- intervals are now too large for the same global bound. We locate
-- every possible common prime power in a union of short windows.
-- A multiplier difference j in {1,...,5} and the two bounding ratios
-- give simultaneous inequalities for the earlier multiplier. clearJ
-- rules out the gaps between the windows. A log binomial bound handles
-- narrow windows and the explicit estimates handle the wider ones.
-- The last part of this file gives a subdivision of the (m/k,(m-n)/k)
-- rectangle, with the covering windows and their costs verified by Lean.
-- The finite cases have a separate ladder with prime powers or multiples
-- of them. All numerical tests are checked by the kernel.

namespace CellBound
open Finset Real Chebyshev ArithmeticFunction

private noncomputable def F (n : ℕ) := Real.log (n.factorial : ℝ)
private noncomputable def chunks (n k : ℕ) := F (n+k) - F n - F k

private lemma factor_sum (N n : ℕ) (hn : n ≤ N) :
    F n = ∑ d ∈ Icc 0 N, (Λ d) * (↑(n / d) : ℝ) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have h : F (n+1) = F n + Real.log (n+1 : ℕ) := by
      unfold F
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),add_comm]
    rw [h, ih (by omega), ← ArithmeticFunction.vonMangoldt_sum]
    have hd : (n+1).divisors = (Icc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_true,
        mem_filter, mem_Icc, zero_le, true_and]
      exact ⟨fun h => ⟨(Nat.le_of_dvd (by omega) h).trans hn,h⟩,And.right⟩
    rw [hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> simp [mul_add]

private lemma chunks_sum (n k : ℕ) :
    chunks n k = ∑ d ∈ Icc 0 (n+k), (Λ d) *
      ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) := by
  unfold chunks
  rw [factor_sum _ _ (le_refl (n+k)),factor_sum (n+k) n (by omega),factor_sum (n+k) k (by omega),
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by ring

private lemma carry (n k d : ℕ) :
    0 ≤ ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ∧
    ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd]
  have h := Nat.pos_of_ne_zero hd
  have hl : n/d + k/d ≤ (n+k)/d := Nat.div_add_div_le_add_div
  have hu : (n+k)/d < n/d + k/d + 2 := by
    rw [Nat.div_lt_iff_lt_mul h]
    have h₁ := Nat.mod_lt n h
    have h₂ := Nat.mod_lt k h
    nlinarith [Nat.div_add_mod n d, Nat.div_add_mod k d]
  constructor
  · have : (↑(n/d) : ℝ) + ↑(k/d) ≤ ↑((n+k)/d) := by exact_mod_cast hl
    linarith
  · have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) + ↑(k/d) + 1 := by
      exact_mod_cast (show (n+k)/d ≤ n/d+k/d+1 by omega)
    linarith

private lemma chunks_le (n k y : ℕ)
    (hy : ∀ d : ℕ, IsPrimePow d → y < d → d ≤ n+k → (n+k)/d ≤ n/d) :
    chunks n k ≤ ψ y := by
  rw [chunks_sum,psi_eq_sum_Icc,Nat.floor_natCast]
  let S := (Icc 0 (n+k)).filter (· ≤ y)
  calc
    _ ≤ ∑ d ∈ S, Λ d := by
      rw [show S = _ from rfl, sum_filter]
      refine sum_le_sum fun d hd => ?_
      split
      · exact mul_le_of_le_one_right vonMangoldt_nonneg (carry n k d).2
      next h =>
        by_cases hh : IsPrimePow d
        · have hle := hy d hh (by omega) (mem_Icc.mp hd).2
          refine mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg ?_
          have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) := by exact_mod_cast hle
          linarith [(show (0 : ℝ) ≤ ↑(k/d) by positivity)]
        · simp [vonMangoldt_eq_zero_iff.mpr hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)

private lemma chunks_eq (n k : ℕ) :
    chunks n k = log ((n+k).choose k : ℝ) := by
  unfold chunks F
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
  have h : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n + k)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  ring

private lemma psi_gap (n k : ℕ) (h : k ≤ n) :
    ψ ↑(n+k) ≤ ψ n + chunks n k := by
  rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,chunks_sum]
  have hi : Icc 0 n = (Icc 0 (n+k)).filter (· ≤ n) := by ext; simp; omega
  rw [hi, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg vonMangoldt_nonneg (carry n k d).1)
  next hn =>
    have hd' := (mem_Icc.mp hd).2
    have hp : (1:ℝ) ≤ ↑((n+k)/d) := by
      exact_mod_cast (show 1 ≤ (n+k)/d from (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa))
    rw [Nat.div_eq_of_lt (show n < d by omega),Nat.div_eq_of_lt (show k < d by omega)]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    exact le_mul_of_one_le_right vonMangoldt_nonneg hp
private lemma odd_row (k : ℕ) :
    (k+1+k).choose k ≤ 2^(k+k) := by
  have h : ({k,k+1} : Finset ℕ) ⊆ range (k+1+k+1) := by
    intro i hi
    simp at hi ⊢
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := (k+1+k).choose) h (fun _ _ _ => Nat.zero_le _)
  have he := Nat.choose_symm (show k ≤ k+1+k by omega)
  rw [show k+1+k-k = k+1 by omega] at he
  rw [sum_insert (by simp), sum_singleton, he,Nat.sum_range_choose,
    show k+1+k = k+k+1 by omega, pow_succ] at ht
  rw [show k+1+k = k+k+1 by omega]
  omega

private lemma rough (n : ℕ) : ψ n ≤ (1.39 : ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · rw [psi_eq_zero_of_lt_two (by exact_mod_cast (show n < 2 by omega))]
      positivity
    let k := n / 2
    have hk : k + k ≤ n ∧ n ≤ k + k + 1 := by unfold k; omega
    have help (m : ℕ) (hm : k ≤ m) (he : n = m+k)
        (hc : (m+k).choose k ≤ 2^(k+k)) :
        ψ n ≤ (1.39 : ℝ) * n := by
      have hl := ih m (by omega)
      have hg := psi_gap m k hm
      rw [chunks_eq] at hg
      have ht : log ((m+k).choose k : ℝ) ≤ log ((2:ℝ)^(k+k)) :=
        Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ m+k)) (by exact_mod_cast hc)
      rw [Real.log_pow] at ht
      have hlog := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (show (0 : ℝ) ≤ k by positivity)
      rw [he]
      push_cast at *
      linarith
    by_cases eq : n = k+k
    · exact help k le_rfl eq (Nat.choose_le_two_pow _ _)
    · exact help (k+1) (by omega) (by omega) (odd_row k)
private noncomputable def T (x : ℝ) : ℝ := Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private lemma g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
  rw [Real.log_div ha0.ne' hb.ne'] at h1
  have h2 : b * (Real.log a - Real.log b) ≤ a - b := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hmul : b * (a / b - 1) = a - b := by field_simp
    linarith
  have h3 : 0 ≤ (b - a) * Real.log a :=
    mul_nonneg (by linarith) (Real.log_nonneg ha)
  nlinarith

private lemma stirling_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · simp
    · obtain ⟨hlo, hhi⟩ := ih hpos
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hup : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at hup
      have hup' : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hup hn0.le
        have hmul : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
        linarith
      have hdn : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at hdn
      have hdn' : ((n : ℝ) + 1) * (Real.log n - Real.log ((n : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hdn (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        have hmul : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      constructor <;> linarith

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + Real.log x + 1 := by
  unfold T
  set n := ⌊x⌋₊ with hn_def
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hlo, hhi⟩ := stirling_nat_bounds n hn1
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  constructor
  · by_cases hx2 : x < 2
    · have hn_eq : n = 1 := by
        have : n < 2 := (Nat.floor_lt (by linarith)).mpr hx2
        omega
      rw [hn_eq]
      simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog2 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2.le
      have h2 := Real.log_two_lt_d9
      nlinarith
    · push Not at hx2
      have hxm1 : 1 ≤ x - 1 := by linarith
      have hxm1_le_n : x - 1 ≤ (n : ℝ) := by linarith
      have hg := g_mono hxm1 hxm1_le_n
      have hlog_step : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at hlog_step
      have hmul : (x - 1) * (Real.log x - Real.log (x - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step (by linarith : 0 ≤ x - 1)
        have hsim : (x - 1) * (x / (x - 1) - 1) = 1 := by field_simp; ring
        linarith
      linarith
  · have hg := g_mono hn1R hn_le_x
    have hlog := Real.log_le_log (by linarith) hn_le_x
    linarith

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (c : ℕ) : ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hc]
    have h1 : (⌊x / (c : ℝ)⌋₊ : ℝ) ≤ x / (c : ℝ) := Nat.floor_le (by positivity)
    have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have h2 : ((⌊x / (c : ℝ)⌋₊ * c : ℕ) : ℝ) ≤ x := by
      push_cast; exact (le_div_iff₀ hcR).mp h1
    exact (Nat.le_floor_iff hx).mpr h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hc)]
    calc ((⌊x⌋₊ / c : ℕ) : ℝ) * c = (((⌊x⌋₊ / c) * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ c
      _ ≤ x := Nat.floor_le hx


/-- An entry (i,a) contributes a*i copies of log(⌊n/i⌋!). -/
private abbrev Blocks := List (ℕ × ℕ)
private def remSum (u : ℕ) : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => u%i*a + remSum u xs
private def weight : Blocks → ℕ
  | [] => 0
  | (_,a)::xs => a + weight xs
private def mass : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => i*a + mass xs
private def good (xs : Blocks) := xs.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 260))
private def binaryExponents : List ℕ := [0, 0, 65536, 103872, 131072, 152169, 169408, 183982, 196608, 207744, 217705, 226717, 234944, 242512, 249518, 256041, 262144, 267875, 273280, 278392, 283241, 287854, 292253, 296456, 300480, 304339, 308048, 311616, 315054, 318372, 321577, 324678, 327680, 330589, 333411, 336152, 338816, 341406, 343928, 346384, 348777, 351112, 353390, 355615, 357789, 359914, 361992, 364025, 366016, 367965, 369875, 371748, 373584, 375384, 377152, 378887, 380590, 382264, 383908, 385524, 387113, 388676, 390214, 391727, 393216, 394681, 396125, 397547, 398947, 400328, 401688, 403029, 404352, 405656, 406942, 408211, 409464, 410700, 411920, 413124, 414313, 415488, 416648, 417794, 418926, 420045, 421151, 422244, 423325, 424393, 425450, 426494, 427528, 428550, 429561, 430562, 431552, 432531, 433501, 434461, 435411, 436352, 437284, 438206, 439120, 440024, 440920, 441808, 442688, 443559, 444423, 445278, 446126, 446967, 447800, 448626, 449444, 450256, 451060, 451858, 452649, 453434, 454212, 454984, 455750, 456509, 457263, 458010, 458752, 459487, 460217, 460942, 461661, 462374, 463083, 463786, 464483, 465176, 465864, 466546, 467224, 467897, 468565, 469229, 469888, 470542, 471192, 471837, 472478, 473115, 473747, 474376, 475000, 475620, 476236, 476848, 477456, 478060, 478660, 479257, 479849, 480438, 481024, 481606, 482184, 482759, 483330, 483898, 484462, 485024, 485581, 486136, 486687, 487235, 487780, 488322, 488861, 489396, 489929, 490459, 490986, 491509, 492030, 492548, 493064, 493576, 494086, 494593, 495097, 495599, 496098, 496594, 497088, 497579, 498067, 498553, 499037, 499518, 499997, 500473, 500947, 501419, 501888, 502355, 502820, 503282, 503742, 504200, 504656, 505109, 505560, 506009, 506456, 506901, 507344, 507785, 508224, 508661, 509095, 509528, 509959, 510387, 510814, 511239, 511662, 512083, 512503, 512920, 513336, 513750, 514162, 514572, 514980, 515387, 515792, 516195, 516596, 516996, 517394, 517791, 518185, 518579, 518970, 519360, 519748, 520135, 520520, 520904, 521286, 521666, 522045, 522423, 522799, 523173, 523546, 523917, 524288, 524656, 525023, 525389, 525753]
private def lg (i : ℕ) := binaryExponents[i]?.getD 0
private def encloses (i : ℕ) := decide (2^lg i ≤ i^65536 ∧ i^65536 < 2^(lg i + 1))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private lemma enclosed : (List.range 260).all (fun j => encloses (j+1)) = true := by
  decide +kernel
private def tally : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => lg i * a + tally xs
private noncomputable def logs (n : ℕ) : Blocks → ℝ
  | [] => 0
  | (i,a)::xs => (i:ℝ) * a * F (n/i) + logs n xs

private lemma remBound (u : ℕ) (xs : Blocks) (h : good xs = true) : remSum u xs ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.add_le_add (Nat.mul_le_mul_right a (Nat.mod_lt _ h.1.1).le) (ih h.2)

private lemma logs_eq (n : ℕ) (xs : Blocks) (h : good xs = true) :
    logs n xs = ∑ d ∈ Icc 0 n, Λ d * ((↑(n/d):ℝ) * weight xs - remSum (n/d) xs) := by
  induction xs with
  | nil => simp [logs,weight,remSum]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [logs,ih h.2,factor_sum n _ (Nat.div_le_self n i),mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm i d,← Nat.div_div_eq_div_mul,weight,remSum]
    push_cast
    have he : (i:ℝ) * ↑(n/d/i) + ↑(n/d%i) = ↑(n/d) := by exact_mod_cast Nat.div_add_mod _ _
    linear_combination (Λ d * a) * he

private lemma weighted_upper (n : ℕ) (xs ys : Blocks) (hx : good xs = true) (hy : good ys = true)
    (he : weight xs = weight ys) (A B R : ℕ)
    (chk : ((List.range 3200).all fun i =>
      decide (remSum (i+1) ys + A ≤ remSum (i+1) xs + B)) = true)
    (hr : mass ys + A ≤ B + R) :
    logs n xs - logs n ys ≤ (B - (A:ℝ)) * ψ n + R * (1.39 * (n:ℝ) / 3200) := by
  have hsub : Icc 0 (n/3200) = (Icc 0 n).filter (· ≤ n/3200) := by
    ext d
    simp
    omega
  have tail : ψ (↑(n/3200) : ℝ) ≤ 1.39 * (n:ℝ) / 3200 := by
    have h : (↑(n/3200) : ℝ) * 3200 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 3200
    linarith [rough (n/3200)]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg R)))
  rw [logs_eq n xs hx,logs_eq n ys hy,he,← sum_sub_distrib,
      psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,hsub,
      sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases hd' : d = 0
  · simp [hd']
  have hl : 1 ≤ n/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (mem_Icc.mp hd).2)
  split
  · have h : remSum (n/d) ys + A ≤ remSum (n/d) xs + B + R := by
      have := remBound (n/d) ys hy
      omega
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) + R := by exact_mod_cast h
    linear_combination Λ d * ht
  next h =>
    have hm : n/d < 3200 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [mul_comm]
      exact lt_of_not_ge (fun h' => h ((Nat.le_div_iff_mul_le (by decide)).mpr h'))
    have hc := of_decide_eq_true (List.all_eq_true.mp chk (n/d-1) (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel hl] at hc
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) := by exact_mod_cast hc
    rw [mul_zero]
    linear_combination Λ d * ht

private lemma lg_bound {i : ℕ} (hi : 0 < i) (hit : i ≤ 260) :
    lg i * Real.log 2 ≤ 65536 * Real.log (i:ℝ) ∧
    65536 * Real.log (i:ℝ) ≤ (lg i + (1:ℝ)) * Real.log 2 := by
  have h := List.all_eq_true.mp enclosed (i-1) (List.mem_range.mpr (by omega))
  change encloses (i-1+1) = true at h
  rw [Nat.sub_add_cancel hi, encloses, decide_eq_true_eq] at h
  have hl : (2:ℝ)^(lg i) ≤ (i:ℝ)^65536 := by exact_mod_cast h.1
  have hu : (i:ℝ)^65536 < (2:ℝ)^(lg i + 1) := by exact_mod_cast h.2
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log (by positivity) hu.le
  rw [Real.log_pow,Real.log_pow] at hlo hhi
  push_cast at hlo hhi
  exact ⟨hlo,hhi⟩

private lemma piece {n i : ℕ} (hi : 0 < i) (hit : i ≤ 260) (hin : i ≤ n) :
    n * (Real.log n - 1) - n * (lg i + (1:ℝ)) * Real.log 2 / 65536 - i * (Real.log n + 1) ≤
      i * F (n/i) ∧
    i * F (n/i) ≤ n * (Real.log n - 1) - n * (lg i:ℝ) * Real.log 2 / 65536 + i * (Real.log n + 1) := by
  have h : (0:ℝ) < i := by positivity
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hi hin
  have h1 : 1 ≤ (n:ℝ) / i := by rw [le_div_iff₀ h,one_mul]; exact_mod_cast hin
  have h2 : (n:ℝ) / i ≤ n :=
    div_le_self hn.le (by exact_mod_cast hi)
  obtain ⟨l,u⟩ := T_bounds h1
  have lt := Real.log_le_log (by positivity) h2
  have hT : T ((n:ℝ)/i) = F (n/i) := by
    unfold T F
    rw [floor_div_nat hn.le, Nat.floor_natCast]
  rw [hT] at l u
  obtain ⟨hl,hu⟩ := lg_bound hi hit
  have he : (i:ℝ) * ((n:ℝ)/i * Real.log ((n:ℝ)/i) - (n:ℝ)/i) = n*(Real.log n - 1) - n*Real.log i := by
    rw [Real.log_div hn.ne' h.ne']
    field_simp
    ring
  constructor
  · linear_combination (i:ℝ) * l + (i:ℝ) * lt + (n:ℝ)/65536 * hu - he + h.le
  · linear_combination (i:ℝ) * u + (i:ℝ) * lt + (n:ℝ)/65536 * hl + he

private theorem logs_bounds {n : ℕ} (hn : 260 ≤ n) (xs : Blocks) (hx : good xs = true) :
    n*(Real.log n - 1) * weight xs - n * ((tally xs:ℝ) + weight xs) * Real.log 2 / 65536 -
      mass xs * (Real.log n + 1) ≤ logs n xs ∧
    logs n xs ≤ n*(Real.log n - 1) * weight xs - n * (tally xs:ℝ) * Real.log 2 / 65536 +
      mass xs * (Real.log n + 1) := by
  induction xs with
  | nil => simp [weight,logs,mass,tally]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨l,u⟩ := piece hx.1.1 hx.1.2 (hx.1.2.trans hn)
    obtain ⟨l',u'⟩ := ih hx.2
    rw [weight,logs,mass,tally]
    push_cast
    constructor
    · linear_combination (a:ℝ) * l + l'
    · linear_combination (a:ℝ) * u + u'
private def posL : List (ℕ × ℕ) := [(1, 9999999999), (6, 1666666667), (10, 1000000000), (14, 714285714), (15, 666666667), (21, 476190476), (22, 376392832), (25, 4631724), (26, 384615385), (32, 40532561), (33, 303030303), (34, 255969354), (35, 105342997), (38, 209828220), (39, 78072190), (44, 39076311), (46, 167619480), (48, 79491), (49, 28755500), (51, 60357125), (55, 104890956), (56, 3067472), (57, 133270388), (58, 45444647), (60, 51695019), (62, 59948827), (63, 6523492), (64, 6440729), (69, 12673563), (74, 47503802), (84, 70289390), (85, 27389736), (86, 36814310), (91, 4361385), (95, 9828435), (97, 1918308), (100, 4601455), (101, 17307174), (106, 26730809), (111, 27634437), (115, 60726960), (119, 36515305), (126, 5013886), (129, 3864152), (131, 5854346), (132, 2243332), (133, 13523783), (136, 9537073), (139, 2655922), (142, 12974024), (144, 598950), (146, 19800684), (150, 6458425), (151, 3974411), (155, 5906454), (160, 26517009), (161, 7427054), (166, 16209412), (167, 1837348), (173, 7198957), (180, 26925416), (194, 2018362), (197, 1363922), (203, 9502437), (209, 11500421), (210, 30260580), (218, 6356079), (219, 12420139), (223, 9390390), (225, 18244525), (235, 24912691), (236, 9772715), (242, 7104784), (245, 17017037), (247, 8992739), (252, 1646112), (258, 12961686), (259, 1589399)]
private def negL : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 769230769), (16, 81065122), (17, 511938709), (19, 526315789), (23, 360027926), (24, 4824713), (28, 162014318), (29, 188399968), (30, 513544697), (31, 148182551), (37, 99648781), (40, 25457195), (42, 270664473), (43, 200746329), (45, 102081313), (47, 102897760), (50, 2315862), (52, 29649801), (53, 53461617), (59, 54626790), (61, 10579710), (66, 112962852), (67, 11514163), (70, 85592839), (71, 25948048), (72, 46953827), (73, 67815885), (76, 3322836), (78, 44342499), (79, 1055540), (81, 11718906), (82, 14785314), (83, 32418823), (89, 5714940), (93, 23623546), (98, 61871890), (104, 13928603), (105, 36217124), (109, 12186854), (110, 48730968), (114, 48858636), (127, 5009416), (130, 15493859), (141, 4863492), (154, 10388017), (177, 5370948), (192, 1563693), (193, 1374949), (199, 15390524), (202, 2071452), (206, 21946836), (213, 8346087), (230, 1487654), (231, 12984780), (238, 10879446), (241, 21859141)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testL : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negL + 0 ≤ remSum (n+1) posL + 10000000177)) = true := by
  decide +kernel
private def posU : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 572286819), (17, 588235294), (19, 431018546), (20, 18135652), (23, 259915473), (24, 167581005), (29, 299735499), (30, 376922351), (31, 115548960), (37, 27450550), (41, 213609594), (42, 172233350), (43, 51441050), (44, 34046911), (45, 98530157), (47, 15600328), (50, 511848), (53, 18715337), (56, 5078736), (59, 75116798), (61, 30373600), (63, 4661202), (66, 50322343), (67, 27227133), (68, 32319503), (70, 106281838), (72, 19515677), (73, 17646747), (76, 27485115), (78, 14815088), (79, 10896920), (81, 26738732), (97, 8933529), (99, 3025610), (100, 6916669), (102, 33001272), (104, 1864241), (105, 40191704), (110, 17161529), (112, 10720068), (113, 95218), (114, 29234653), (116, 9318615), (117, 15249200), (118, 9703699), (119, 5474521), (138, 7810457), (142, 131278), (144, 9572036), (147, 14670754), (149, 14043798), (151, 10295515), (154, 11138811), (160, 6327283), (165, 10155817), (166, 9977584), (167, 1637365), (170, 8778805), (174, 22820696), (175, 10771713), (178, 31043988), (179, 15376529), (188, 3774998), (189, 20266368), (190, 28060656), (192, 2476226), (206, 14260067), (207, 5483395), (213, 20711180), (223, 15430427), (227, 10043297), (229, 8673651), (230, 3583557), (238, 6679602), (245, 16029495), (250, 1774739), (254, 5332761), (256, 1018528), (257, 3301272), (258, 4019049), (260, 1001690)]
private def negU : List (ℕ × ℕ) := [(1, 9999999992), (6, 1666666667), (10, 1000000000), (14, 531409189), (15, 666666667), (21, 407241211), (22, 454545455), (26, 286143409), (28, 91438263), (32, 8148223), (33, 100644685), (34, 294117647), (35, 285714286), (38, 144451960), (39, 29630177), (40, 9067826), (46, 89607439), (48, 29471296), (51, 66002544), (55, 67068889), (57, 101348869), (58, 149867750), (65, 7040890), (77, 32727304), (80, 9353559), (82, 58063344), (83, 5653942), (85, 34609864), (87, 45641392), (88, 4707986), (89, 17329751), (90, 54627867), (93, 18533492), (94, 31287012), (95, 65017259), (96, 22411749), (98, 15153641), (106, 7803828), (108, 10997524), (109, 16544466), (115, 1950287), (123, 23916157), (133, 12330358), (140, 1187909), (155, 11232208), (163, 2858331), (164, 6561760), (177, 49314052), (194, 2145270), (199, 925699), (203, 14390278), (210, 32860241), (217, 2702793), (221, 24649993), (222, 4575092)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testU : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negU + 9999999128 ≤ remSum (n+1) posU + 0)) = true := by
  decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpL (n : ℕ) (hn : 260 ≤ n) :
    0.959 * n - 51 * (Real.log n + 1) ≤ ψ n := by
  have gposL : good posL = true := by decide +kernel
  have wposL : weight posL = 17737264251 := by decide +kernel
  have mposL : mass posL = 257163710511 := by decide +kernel
  have tposL : tally posL = 2159858774807986 := by decide +kernel
  have gnegL : good negL = true := by decide +kernel
  have wnegL : weight negL = 17737264251 := by decide +kernel
  have mnegL : mass negL = 247640213277 := by decide +kernel
  have tnegL : tally negL = 3077262547984958 := by decide +kernel
  have he : weight posL = weight negL := wposL.trans wnegL.symm
  have l := (logs_bounds hn posL gposL).1
  have r := (logs_bounds hn negL gnegL).2
  have hh := weighted_upper n posL negL gposL gnegL he
    0 10000000177 237640213100 testL (by rw [mnegL])
  rw [wposL, mposL, tposL] at l
  rw [wnegL, mnegL, tnegL] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpU (n : ℕ) (hn : 260 ≤ n) :
    ψ n ≤ 1.039 * n + 51 * (Real.log n + 1) := by
  have gposU : good posU = true := by decide +kernel
  have wposU : weight posU = 17128357742 := by decide +kernel
  have mposU : mass posU = 255139872568 := by decide +kernel
  have tposU : tally posU = 2913950601578971 := by decide +kernel
  have gnegU : good negU = true := by decide +kernel
  have wnegU : weight negU = 17128357742 := by decide +kernel
  have mnegU : mass negU = 209136221958 := by decide +kernel
  have tnegU : tally negU = 1940990931108779 := by decide +kernel
  have he : weight posU = weight negU := wposU.trans wnegU.symm
  have l := (logs_bounds hn posU gposU).1
  have r := (logs_bounds hn negU gnegU).2
  have hh := weighted_upper n posU negU gposU gnegU he
    9999999128 0 219136221086 testU (by rw [mnegU])
  rw [wposU, mposU, tposU] at l
  rw [wnegU, mnegU, tnegU] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]

private lemma lower_main (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (a : ℝ) (ha : 1 ≤ a)
    (h : a*(k:ℝ) ≤ m) :
    k * (Real.log ((a:ℝ)+1) + a / ((a:ℝ)+1)) - 3 * Real.log (m+k:ℕ) - 2 ≤ chunks m k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (0:ℝ) < m := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  have h' : (a:ℝ)*k ≤ m := h
  have hx : (1:ℝ) ≤ ↑(m+k) := by push_cast; linarith
  have t (n : ℕ) : T n = F n := by simp [T,F]
  have hl := (T_bounds hx).1
  have hu := (T_bounds hm').2
  have hv := (T_bounds hk').2
  rw [t] at hl hu hv
  have h1 := Real.log_le_log hm0 (by push_cast; linarith : (m:ℝ) ≤ ↑(m+k))
  have h2 := Real.log_le_log hk0 (by push_cast; linarith : (k:ℝ) ≤ ↑(m+k))
  have hlo : (a:ℝ)+1 ≤ (m+k:ℕ) / (k:ℝ) := by
    rw [le_div_iff₀ hk0]
    push_cast
    linarith
  have ha1 := Real.log_le_log (by positivity) hlo
  rw [Real.log_div (by positivity) hk0.ne'] at ha1
  have ha2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (m:ℝ)/↑(m+k) by positivity)
  rw [Real.log_div hm0.ne' (by positivity)] at ha2
  have he : (k:ℝ) * (a/((a:ℝ)+1)) ≤ m * (1 - (m:ℝ)/↑(m+k)) := by
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h' hk0.le]
  unfold chunks
  push_cast at *
  linear_combination hl + hu + hv + h1 + h2 + (k:ℝ) * ha1 + (m:ℝ) * ha2 + he


private lemma log_cap {x k : ℕ} (hx : 1 ≤ x) (h : x ≤ 201*k) :
    Real.log x ≤ 16 + (k:ℝ)/50000 := by
  have ht : Real.log 10050000 ≤ 17 := by
    have hle : (10050000 : ℝ) ≤ 2^24 := by norm_num
    have hlt := Real.log_le_log (by norm_num) hle
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith [Real.log_two_lt_d9]
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < x/10050000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hh
  have he : (x:ℝ) ≤ 201*k := by exact_mod_cast h
  linarith

private lemma gap_large (x k : ℕ) (hx : k ≤ x) (hk : 50000 ≤ k) (hu : x ≤ 11*k) :
    ψ x < ψ (↑(x+k) : ℝ) := by
  have hl := sharpL (x+k) (by omega)
  have hh := sharpU x (by omega)
  have h1 := log_cap (x:=x) (k:=k) (by omega) (by omega)
  have h2 := log_cap (x:=x+k) (k:=k) (by omega) (by omega)
  have h3 : (50000:ℝ) ≤ k := by exact_mod_cast hk
  have h4 : (x:ℝ) ≤ 11*k := by exact_mod_cast hu
  push_cast at *
  linarith


/-- Bound the least common multiples at multiples of six. -/
private def lcmTest : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, i, q =>
    let u := i+1
    let r := Nat.lcm q u
    decide (u < 48 ∨ u%6 ≠ 0 ∨ r ≤ 2^(9*(u/6))) && lcmTest t u r

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem testSmall : lcmTest 7200 0 1 = true := by decide +kernel

private lemma lcm_step (i : ℕ) : Nat.lcmUpto (i+1) = Nat.lcm (Nat.lcmUpto i) (i+1) := by
  have h : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by ext; simp; omega
  simp only [Nat.lcmUpto, h, Finset.lcm_insert, id_eq]
  exact Nat.lcm_comm _ _

private lemma lcm_sound (t i k : ℕ) (hk : 8 ≤ k) (hlt : i < 6*k) (hle : 6*k ≤ i+t)
    (ht : lcmTest t i (Nat.lcmUpto i)) : Nat.lcmUpto (6*k) ≤ 2^(9*k) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    simp only [lcmTest, Bool.and_eq_true,decide_eq_true_eq,← lcm_step] at ht
    by_cases hi : i+1 = 6*k
    · rw [hi, show 6*k/6 = k by omega] at ht
      exact ht.1.resolve_left (by omega) |>.resolve_left (by omega)
    exact ih (i+1) (by omega) (by omega) ht.2

private lemma little (k : ℕ) (hk : 8 ≤ k) (hu : k ≤ 1200) :
    ψ (↑(6*k) : ℝ) ≤ (6.7:ℝ)*k := by
  have t := lcm_sound 7200 0 k hk (by omega) (by omega) (by
    rw [show Nat.lcmUpto 0 = 1 by simp [Nat.lcmUpto]]; exact testSmall)
  rw [psi_eq_log_lcmUpto]
  have hu : ((Nat.lcmUpto (6*k)):ℝ) ≤ 2^(9*k) := by exact_mod_cast t
  have hp := Real.log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) hu
  rw [Real.log_pow] at hp
  push_cast at hp
  nlinarith [Real.log_two_lt_d9]

private lemma log_6k {k : ℕ} (hk : 0 < k) :
    Real.log ((6*k:ℕ) : ℝ) ≤ 8 + (k:ℝ)/1200 := by
  have ht : Real.log 7200 ≤ 9 := by
    have hh : (7200:ℝ)^10 ≤ 2^129 := by norm_num
    have hl := Real.log_le_log (by norm_num) hh
    rw [Real.log_pow,Real.log_pow] at hl
    push_cast at hl
    linarith [Real.log_two_lt_d9]
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < ↑(6*k:ℕ)/7200 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hl
  push_cast at *
  linarith

private lemma whole (k : ℕ) (hk : 8 ≤ k) :
    ψ (↑(6*k) : ℝ) ≤ (6.7:ℝ)*k := by
  by_cases h : k ≤ 1200
  · exact little k hk h
  have hl := log_6k (k:=k) (by omega)
  have hk' : (1200:ℝ) ≤ k := by exact_mod_cast (show 1200 ≤ k by omega)
  have hu := sharpU (6*k) (by omega)
  push_cast at *
  linarith

private lemma whole' (k : ℕ) (hk : 50000 ≤ k) :
    ψ (↑(6*k) : ℝ) ≤ (6.26:ℝ)*k := by
  have hl := log_cap (x:=6*k) (k:=k) (by omega) (by omega)
  have hk' : (50000:ℝ) ≤ k := by exact_mod_cast hk
  have hu := sharpU (6*k) (by omega)
  push_cast at *
  linarith
private lemma above500 (m k : ℕ) (hk : 8 ≤ k) (hm : 500*k ≤ m) :
    (6.7:ℝ) * k < chunks m k := by
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hpos : 0 < m := by omega
  have hl : (k:ℝ) * Real.log m ≤ F (m+k) - F m := by
    clear hk hk' hk0 hm
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Real.log m ≤ Real.log (m+k+1 : ℕ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show m ≤ m+k+1 by omega))
      have he : F (m+(k+1)) = Real.log (m+k+1 : ℕ) + F (m+k) := by
        unfold F
        rw [← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      rw [he,Nat.cast_succ]
      linarith
  have hu := (T_bounds (by linarith : (1:ℝ) ≤ k)).2
  rw [show T k = F k by simp [T,F]] at hu
  have hp : (500:ℝ) ≤ m / (k:ℝ) := by rw [le_div_iff₀ hk0]; exact_mod_cast hm
  have hr := Real.log_le_log (by norm_num) hp
  rw [Real.log_div (by positivity) hk0.ne'] at hr
  have h500 : (6.2:ℝ) ≤ Real.log 500 := by
    have t : (2:ℝ)^896 ≤ 500^100 := by
      exact_mod_cast (by decide +kernel : (2:ℕ)^896 ≤ 500^100)
    have ht := Real.log_le_log (by positivity) t
    rw [Real.log_pow,Real.log_pow] at ht
    push_cast at ht
    linarith [Real.log_two_gt_d9]
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < k/8 by positivity)
  rw [Real.log_div hk0.ne' (by norm_num)] at ht
  have hw := Real.log_le_log (show (0:ℝ) < 8 by norm_num) (show (8:ℝ) ≤ 2^3 by norm_num)
  rw [Real.log_pow] at hw
  push_cast at hw
  unfold chunks
  linarith [mul_le_mul_of_nonneg_left (h500.trans hr) hk0.le,Real.log_two_lt_d9]

private lemma above200 (m k : ℕ) (hk : 50000 ≤ k) (hm : 200*k ≤ m) :
    (6.26:ℝ) * k < chunks m k := by
  have hk' : (50000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hpos : 0 < m := by omega
  have hl : (k:ℝ) * Real.log m ≤ F (m+k) - F m := by
    clear hk hk' hk0 hm
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Real.log m ≤ Real.log (m+k+1 : ℕ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show m ≤ m+k+1 by omega))
      have he : F (m+(k+1)) = Real.log (m+k+1 : ℕ) + F (m+k) := by
        unfold F
        rw [← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      rw [he,Nat.cast_succ]
      linarith
  have hu := (T_bounds (by linarith : (1:ℝ) ≤ k)).2
  rw [show T k = F k by simp [T,F]] at hu
  have hp : (200:ℝ) ≤ m / (k:ℝ) := by rw [le_div_iff₀ hk0]; exact_mod_cast hm
  have hr := Real.log_le_log (by norm_num) hp
  rw [Real.log_div (by positivity) hk0.ne'] at hr
  have h200 : (5.29:ℝ) ≤ Real.log 200 := by
    have t : (2:ℝ)^764 ≤ 200^100 := by
      exact_mod_cast (by decide +kernel : (2:ℕ)^764 ≤ 200^100)
    have ht := Real.log_le_log (by positivity) t
    rw [Real.log_pow,Real.log_pow] at ht
    push_cast at ht
    linarith [Real.log_two_gt_d9]
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < k/50000 by positivity)
  rw [Real.log_div hk0.ne' (by norm_num)] at ht
  have hw := Real.log_le_log (show (0:ℝ) < 50000 by norm_num) (show (50000:ℝ) ≤ 2^16 by norm_num)
  rw [Real.log_pow] at hw
  push_cast at hw
  unfold chunks
  linarith [mul_le_mul_of_nonneg_left (h200.trans hr) hk0.le,Real.log_two_lt_d9]


private def MatchAll (n m k : ℕ) : Prop :=
  ∀ q : ℕ, IsPrimePow q → (n/q < (n+k)/q ↔ m/q < (m+k)/q)

private lemma between {x k : ℕ} (h : ψ x < ψ (↑(x+k) : ℝ)) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ q ≤ x+k := by
  by_contra! hn
  apply h.ne
  rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast]
  apply Finset.sum_subset
  · exact fun d hd => mem_Icc.mpr ⟨Nat.zero_le _, le_trans (mem_Icc.mp hd).2 (by omega)⟩
  intro d hd he
  apply vonMangoldt_eq_zero_iff.mpr
  simp only [mem_Icc,zero_le,true_and] at hd he
  exact fun hh => (hn d hh (by omega)).not_ge hd

private lemma no_after {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m)
    (ex : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k) : False := by
  obtain ⟨q,hq,hl,hr⟩ := ex
  have hp := h q hq
  rw [Nat.div_eq_of_lt hl,Nat.div_eq_of_lt (show n+k < q by omega)] at hp
  have t : 1 ≤ (m+k)/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  exact Nat.not_lt_zero _ (hp.mpr t)

private lemma no_first {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m)
    (h2 : m+k ≤ 2*n) (ex : ∃ q : ℕ, IsPrimePow q ∧ n < q ∧ q ≤ n+k) : False := by
  obtain ⟨q,hq,hl,hr⟩ := ex
  have hp := h q hq
  rw [Nat.div_eq_of_lt hl] at hp
  have t : 1 ≤ (n+k)/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have t' : 1 ≤ m/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hr.trans hnm)
  have t'' : (m+k)/q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega


private lemma shared {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m)
    (q : ℕ) (hp : IsPrimePow q) (hq : 0 < q) (hm : m/q < (m+k)/q) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ n < u*q ∧ u*q ≤ n+k ∧ m < v*q ∧ v*q ≤ m+k := by
  have hn := (h q hp).mpr hm
  refine ⟨(n+k)/q,(m+k)/q,Nat.zero_lt_of_lt hn,?_,(Nat.div_lt_iff_lt_mul hq).mp hn,
    Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul hq).mp hm,Nat.div_mul_le_self _ _⟩
  exact (Nat.div_le_div_right hnm).trans_lt hm

private lemma short_common {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m)
    (hd : m ≤ n+5*k) (q : ℕ) (hp : IsPrimePow q) (hq : 0 < q) (hm : m/q < (m+k)/q) :
    q ≤ 6*k := by
  obtain ⟨u,v,_,hu,ht,_,_,hv⟩ := shared h hnm q hp hq hm
  nlinarith [Nat.mul_le_mul_right q (show u+1 ≤ v by omega)]

private lemma no_far {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m)
    (hd : m ≤ n+5*k) (ex : ∃ p : ℕ, IsPrimePow p ∧
      ((m < p ∧ p ≤ m+k) ∨ (6*k < p ∧ ∃ v : ℕ, m < v*p ∧ v*p ≤ m+k))) : False := by
  obtain ⟨q,hq,hh⟩ := ex
  rcases hh with hh | ⟨hg,v,hv,hw⟩
  · exact no_after h hnm ⟨q,hq,hh⟩
  apply (short_common h hnm hd q hq (by omega) _).not_gt hg
  exact ((Nat.div_lt_iff_lt_mul (by omega)).mpr hv).trans_le
    ((Nat.le_div_iff_mul_le (by omega)).mpr hw)
private def sieve (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt+1)).all fun i => decide (i < 2 ∨ p % i ≠ 0)

private lemma sieved {p : ℕ} (h : sieve p) : p.Prime := by
  simp only [sieve,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨h.1,fun i hi hh => mt Nat.dvd_iff_mod_eq_zero.mp
    ((h.2 i (by omega)).resolve_left (by omega))⟩

private def primeCheck (q : ℕ) : Bool :=
  if q ≤ 5001 then sieve q
  else decide (q < 5001*5001 ∧ q.gcd (Nat.factorial 5001) = 1)

private lemma check_ok {q : ℕ} (h : primeCheck q = true) : q.Prime := by
  unfold primeCheck at h
  split at h
  · exact sieved h
  next ht =>
    rw [decide_eq_true_eq] at h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, fun i hi hl hd => ?_⟩
    have hb := hl.trans (Nat.sqrt_lt.mpr h.1).le
    have hc := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hb)
    rw [h.2,Nat.dvd_one] at hc
    omega

/-- For small k the ladder allows a multiple of a prime power as well.
The next prime supplies a fallback if k is too large for that power. -/
private def ladder (b : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | a, [] => decide (b ≤ a)
  | a, (p,e,v,r) :: xs =>
    let q := p^e
    let s := v*q
    primeCheck p && decide (0 < e ∧ s ≤ a + max 8 (a/500)) &&
      (decide (v = 1) || (primeCheck r && decide (s ≤ r ∧ 6*(r-a-1) < q))) &&
      ladder b s xs

private def Escape (m k : ℕ) : Prop :=
  ∃ p : ℕ, IsPrimePow p ∧
      ((m < p ∧ p ≤ m+k) ∨ (6*k < p ∧ ∃ v : ℕ, m < v*p ∧ v*p ≤ m+k))

private lemma climb (m k b : ℕ) (hk : 8 ≤ k) (hm : m < b) (hc : m ≤ 500*k)
    (a : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) (ha : a ≤ m) (hw : ladder b a L) : Escape m k := by
  induction L generalizing a with
  | nil => simp only [ladder,decide_eq_true_eq] at hw; omega
  | cons t xs ih =>
    rcases t with ⟨p,e,v,r⟩
    simp only [ladder,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hw
    by_cases hu : v*p^e ≤ m
    · exact ih _ hu hw.2
    have hp := (isPrimePow_nat_iff _).mpr ⟨p,e,check_ok hw.1.1.1,hw.1.1.2.1,rfl⟩
    have hv : v*p^e ≤ m+k := by have := hw.1.1.2.2; omega
    rcases hw.1.2 with he | ⟨hr,hrr,hq⟩
    · rw [he,one_mul] at hu hv
      exact ⟨_,hp,Or.inl ⟨by omega,hv⟩⟩
    by_cases hf : r ≤ m+k
    · exact ⟨r,(check_ok hr).isPrimePow,Or.inl ⟨by omega,hf⟩⟩
    exact ⟨_,hp,Or.inr ⟨by omega,v,by omega,hv⟩⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover16 (m k : ℕ) (hk : 8 ≤ k) (ha : 16 ≤ m) (hb : m < 1691)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 1691 hk hb hm 16
    [(23,1,1,0),(31,1,1,0),(37,1,1,0),(43,1,1,0),(47,1,1,0),(53,1,1,0),
     (61,1,1,0),(67,1,1,0),(73,1,1,0),(79,1,1,0),(83,1,1,0),(89,1,1,0),
     (97,1,1,0),(103,1,1,0),(109,1,1,0),(113,1,1,0),(11,2,1,0),(127,1,1,0),
     (131,1,1,0),(139,1,1,0),(73,1,2,149),(151,1,1,0),(157,1,1,0),(163,1,1,0),
     (167,1,1,0),(173,1,1,0),(181,1,1,0),(61,1,3,191),(191,1,1,0),(199,1,1,0),
     (103,1,2,211),(211,1,1,0),(73,1,3,223),(227,1,1,0),(233,1,1,0),(241,1,1,0),
     (83,1,3,251),(257,1,1,0),(263,1,1,0),(271,1,1,0),(277,1,1,0),(283,1,1,0),
     (97,1,3,293),(293,1,1,0),(149,1,2,307),(61,1,5,307),(313,1,1,0),(317,1,1,0),
     (3,4,4,331),(331,1,1,0),(337,1,1,0),(7,3,1,0),(349,1,1,0),(353,1,1,0),
     (359,1,1,0),(367,1,1,0),(373,1,1,0),(379,1,1,0),(383,1,1,0),(389,1,1,0),
     (397,1,1,0),(401,1,1,0),(409,1,1,0),(139,1,3,419),(421,1,1,0),(107,1,4,431),
     (433,1,1,0),(439,1,1,0),(443,1,1,0),(449,1,1,0),(457,1,1,0),(463,1,1,0),
     (467,1,1,0),(79,1,6,479),(479,1,1,0),(487,1,1,0),(491,1,1,0),(499,1,1,0),
     (503,1,1,0),(509,1,1,0),(103,1,5,521),(523,1,1,0),(23,2,1,0),(179,1,3,541),
     (541,1,1,0),(547,1,1,0),(277,1,2,557),(557,1,1,0),(563,1,1,0),(571,1,1,0),
     (577,1,1,0),(73,1,8,587),(587,1,1,0),(593,1,1,0),(601,1,1,0),(607,1,1,0),
     (613,1,1,0),(619,1,1,0),(313,1,2,631),(631,1,1,0),(71,1,9,641),(647,1,1,0),
     (653,1,1,0),(661,1,1,0),(223,1,3,673),(677,1,1,0),(683,1,1,0),(691,1,1,0),
     (233,1,3,701),(701,1,1,0),(709,1,1,0),(239,1,3,719),(719,1,1,0),(727,1,1,0),
     (733,1,1,0),(739,1,1,0),(743,1,1,0),(751,1,1,0),(757,1,1,0),(761,1,1,0),
     (769,1,1,0),(773,1,1,0),(389,1,2,787),(131,1,6,787),(787,1,1,0),(397,1,2,797),
     (797,1,1,0),(67,1,12,809),(811,1,1,0),(409,1,2,821),(823,1,1,0),(829,1,1,0),
     (167,1,5,839),(839,1,1,0),(11,2,7,853),(853,1,1,0),(859,1,1,0),(863,1,1,0),
     (79,1,11,877),(877,1,1,0),(883,1,1,0),(887,1,1,0),(179,1,5,907),(449,1,2,907),
     (151,1,6,907),(911,1,1,0),(919,1,1,0),(103,1,9,929),(929,1,1,0),(937,1,1,0),
     (941,1,1,0),(947,1,1,0),(953,1,1,0),(31,2,1,0),(967,1,1,0),(971,1,1,0),
     (977,1,1,0),(983,1,1,0),(991,1,1,0),(997,1,1,0),(67,1,15,1009),(1013,1,1,0),
     (1021,1,1,0),(7,3,3,1031),(1033,1,1,0),(1039,1,1,0),(349,1,3,1049),(1051,1,1,0),
     (353,1,3,1061),(1063,1,1,0),(1069,1,1,0),(359,1,3,1087),(271,1,4,1087),(1091,1,1,0),
     (1097,1,1,0),(1103,1,1,0),(1109,1,1,0),(1117,1,1,0),(1123,1,1,0),(1129,1,1,0),
     (379,1,3,1151),(229,1,5,1151),(1153,1,1,0),(61,1,19,1163),(1163,1,1,0),(1171,1,1,0),
     (131,1,9,1181),(1187,1,1,0),(1193,1,1,0),(1201,1,1,0),(151,1,8,1213),(1213,1,1,0),
     (1217,1,1,0),(1223,1,1,0),(1231,1,1,0),(1237,1,1,0),(83,1,15,1249),(1249,1,1,0),
     (419,1,3,1259),(1259,1,1,0),(181,1,7,1277),(67,1,19,1277),(1279,1,1,0),(1283,1,1,0),
     (1291,1,1,0),(1297,1,1,0),(1303,1,1,0),(1307,1,1,0),(263,1,5,1319),(1321,1,1,0),
     (1327,1,1,0),(11,3,1,0),(223,1,6,1361),(673,1,2,1361),(677,1,2,1361),(1361,1,1,0),
     (1367,1,1,0),(1373,1,1,0),(1381,1,1,0),(463,1,3,1399),(127,1,11,1399),(1399,1,1,0),
     (67,1,21,1409),(1409,1,1,0),(109,1,13,1423),(1423,1,1,0),(1429,1,1,0),(1433,1,1,0),
     (1439,1,1,0),(1447,1,1,0),(1453,1,1,0),(1459,1,1,0),(163,1,9,1471),(1471,1,1,0),
     (739,1,2,1481),(1483,1,1,0),(1489,1,1,0),(1493,1,1,0),(1499,1,1,0),(137,1,11,1511),
     (1511,1,1,0),(379,1,4,1523),(1523,1,1,0),(1531,1,1,0),(3,4,19,1543),(1543,1,1,0),
     (1549,1,1,0),(1553,1,1,0),(1559,1,1,0),(1567,1,1,0),(1571,1,1,0),(1579,1,1,0),
     (1583,1,1,0),(227,1,7,1597),(1597,1,1,0),(1601,1,1,0),(1609,1,1,0),(1613,1,1,0),
     (1621,1,1,0),(1627,1,1,0),(109,1,15,1637),(1637,1,1,0),(137,1,12,1657),(127,1,13,1657),
     (1657,1,1,0),(1663,1,1,0),(1669,1,1,0),(419,1,4,1693),(421,1,4,1693),(89,1,19,1693)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover1691 (m k : ℕ) (hk : 8 ≤ k) (ha : 1691 ≤ m) (hb : m < 3421)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 3421 hk hb hm 1691
    [(1699,1,1,0),(569,1,3,1709),(1709,1,1,0),(101,1,17,1721),(1723,1,1,0),(577,1,3,1733),
     (1733,1,1,0),(1741,1,1,0),(1747,1,1,0),(1753,1,1,0),(1759,1,1,0),(883,1,2,1777),
     (887,1,2,1777),(1777,1,1,0),(1783,1,1,0),(1789,1,1,0),(599,1,3,1801),(1801,1,1,0),
     (67,1,27,1811),(1811,1,1,0),(107,1,17,1823),(1823,1,1,0),(1831,1,1,0),(613,1,3,1847),
     (1847,1,1,0),(103,1,18,1861),(1861,1,1,0),(1867,1,1,0),(1873,1,1,0),(1879,1,1,0),
     (157,1,12,1889),(1889,1,1,0),(271,1,7,1901),(1901,1,1,0),(1907,1,1,0),(1913,1,1,0),
     (113,1,17,1931),(643,1,3,1931),(1933,1,1,0),(647,1,3,1949),(1949,1,1,0),(1951,1,1,0),
     (653,1,3,1973),(281,1,7,1973),(1973,1,1,0),(1979,1,1,0),(1987,1,1,0),(1993,1,1,0),
     (1999,1,1,0),(2003,1,1,0),(2011,1,1,0),(2017,1,1,0),(3,4,25,2027),(2029,1,1,0),
     (97,1,21,2039),(2039,1,1,0),(89,1,23,2053),(2053,1,1,0),(229,1,9,2063),(2069,1,1,0),
     (67,1,31,2081),(2083,1,1,0),(2089,1,1,0),(233,1,9,2099),(2099,1,1,0),(3,4,26,2111),
     (2113,1,1,0),(101,1,21,2129),(2129,1,1,0),(2137,1,1,0),(2143,1,1,0),(239,1,9,2153),
     (2153,1,1,0),(2161,1,1,0),(241,1,9,2179),(311,1,7,2179),(2179,1,1,0),(3,7,1,0),
     (439,1,5,2203),(2203,1,1,0),(2207,1,1,0),(2213,1,1,0),(2221,1,1,0),(743,1,3,2237),
     (2237,1,1,0),(2243,1,1,0),(2251,1,1,0),(251,1,9,2267),(2267,1,1,0),(2273,1,1,0),
     (2281,1,1,0),(2287,1,1,0),(2293,1,1,0),(2297,1,1,0),(461,1,5,2309),(2311,1,1,0),
     (773,1,3,2333),(179,1,13,2333),(2333,1,1,0),(2341,1,1,0),(2347,1,1,0),(2351,1,1,0),
     (2357,1,1,0),(197,1,12,2371),(2371,1,1,0),(2377,1,1,0),(2383,1,1,0),(2389,1,1,0),
     (2393,1,1,0),(2399,1,1,0),(83,1,29,2411),(2411,1,1,0),(2417,1,1,0),(2423,1,1,0),
     (3,5,10,2437),(2437,1,1,0),(2441,1,1,0),(2447,1,1,0),(491,1,5,2459),(2459,1,1,0),
     (2467,1,1,0),(2473,1,1,0),(2477,1,1,0),(191,1,13,2503),(131,1,19,2503),(227,1,11,2503),
     (2503,1,1,0),(251,1,10,2521),(1259,1,2,2521),(2521,1,1,0),(281,1,9,2531),(2531,1,1,0),
     (2539,1,1,0),(2543,1,1,0),(2551,1,1,0),(2557,1,1,0),(641,1,4,2579),(643,1,4,2579),
     (2579,1,1,0),(199,1,13,2591),(2593,1,1,0),(17,2,9,2609),(2609,1,1,0),(2617,1,1,0),
     (2621,1,1,0),(239,1,11,2633),(2633,1,1,0),(139,1,19,2647),(2647,1,1,0),(59,1,45,2657),
     (2663,1,1,0),(2671,1,1,0),(2677,1,1,0),(2683,1,1,0),(2689,1,1,0),(2693,1,1,0),
     (2699,1,1,0),(2707,1,1,0),(2713,1,1,0),(2719,1,1,0),(101,1,27,2729),(2731,1,1,0),
     (83,1,33,2741),(2741,1,1,0),(2749,1,1,0),(2753,1,1,0),(251,1,11,2767),(2767,1,1,0),
     (73,1,38,2777),(2777,1,1,0),(557,1,5,2789),(2791,1,1,0),(2797,1,1,0),(2803,1,1,0),
     (937,1,3,2819),(2819,1,1,0),(257,1,11,2833),(2833,1,1,0),(2837,1,1,0),(2843,1,1,0),
     (2851,1,1,0),(2857,1,1,0),(2861,1,1,0),(151,1,19,2879),(137,1,21,2879),(2879,1,1,0),
     (2887,1,1,0),(193,1,15,2897),(2903,1,1,0),(2909,1,1,0),(2917,1,1,0),(79,1,37,2927),
     (2927,1,1,0),(587,1,5,2939),(2939,1,1,0),(421,1,7,2953),(2953,1,1,0),(2957,1,1,0),
     (2963,1,1,0),(2971,1,1,0),(331,1,9,2999),(1493,1,2,2999),(499,1,6,2999),(3001,1,1,0),
     (59,1,51,3011),(3011,1,1,0),(3019,1,1,0),(3023,1,1,0),(433,1,7,3037),(3037,1,1,0),
     (3041,1,1,0),(3049,1,1,0),(1019,1,3,3061),(3061,1,1,0),(3067,1,1,0),(439,1,7,3079),
     (3079,1,1,0),(3083,1,1,0),(3089,1,1,0),(163,1,19,3109),(97,1,32,3109),(3109,1,1,0),
     (1039,1,3,3119),(3121,1,1,0),(149,1,21,3137),(3137,1,1,0),(449,1,7,3163),(137,1,23,3163),
     (3,5,13,3163),(3167,1,1,0),(3169,1,1,0),(353,1,9,3181),(3181,1,1,0),(3187,1,1,0),
     (3191,1,1,0),(457,1,7,3203),(3203,1,1,0),(3209,1,1,0),(3217,1,1,0),(3221,1,1,0),
     (3229,1,1,0),(809,1,4,3251),(811,1,4,3251),(3251,1,1,0),(3259,1,1,0),(11,2,27,3271),
     (3271,1,1,0),(1093,1,3,3299),(173,1,19,3299),(659,1,5,3299),(3301,1,1,0),(3307,1,1,0),
     (3313,1,1,0),(3319,1,1,0),(3323,1,1,0),(3331,1,1,0),(1669,1,2,3343),(3343,1,1,0),
     (3347,1,1,0),(479,1,7,3359),(3361,1,1,0),(1123,1,3,3371),(3373,1,1,0),(13,2,20,3389),
     (11,2,28,3389),(3391,1,1,0),(103,1,33,3407),(3407,1,1,0),(3413,1,1,0),(311,1,11,3433)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover3421 (m k : ℕ) (hk : 8 ≤ k) (ha : 3421 ≤ m) (hb : m < 5237)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 5237 hk hb hm 3421
    [(127,1,27,3433),(3433,1,1,0),(181,1,19,3449),(383,1,9,3449),(3449,1,1,0),(3457,1,1,0),
     (3463,1,1,0),(3469,1,1,0),(139,1,25,3491),(1741,1,2,3491),(349,1,10,3491),(3491,1,1,0),
     (3499,1,1,0),(167,1,21,3511),(3511,1,1,0),(3517,1,1,0),(881,1,4,3527),(3529,1,1,0),
     (3533,1,1,0),(3541,1,1,0),(3547,1,1,0),(79,1,45,3557),(3559,1,1,0),(1783,1,2,3571),
     (3571,1,1,0),(1193,1,3,3581),(3583,1,1,0),(359,1,10,3593),(3593,1,1,0),(277,1,13,3607),
     (3607,1,1,0),(3613,1,1,0),(3617,1,1,0),(3623,1,1,0),(3631,1,1,0),(3637,1,1,0),
     (3643,1,1,0),(1217,1,3,3659),(3659,1,1,0),(193,1,19,3671),(3673,1,1,0),(3677,1,1,0),
     (307,1,12,3691),(3691,1,1,0),(3697,1,1,0),(3701,1,1,0),(3709,1,1,0),(59,1,63,3719),
     (3719,1,1,0),(3727,1,1,0),(3733,1,1,0),(3739,1,1,0),(1249,1,3,3761),(751,1,5,3761),
     (3761,1,1,0),(3769,1,1,0),(1259,1,3,3779),(3779,1,1,0),(541,1,7,3793),(3793,1,1,0),
     (3797,1,1,0),(3803,1,1,0),(103,1,37,3821),(67,1,57,3821),(3823,1,1,0),(1277,1,3,3833),
     (3833,1,1,0),(167,1,23,3847),(3847,1,1,0),(3853,1,1,0),(193,1,20,3863),(3863,1,1,0),
     (79,1,49,3877),(3877,1,1,0),(3881,1,1,0),(3889,1,1,0),(433,1,9,3907),(71,1,55,3907),
     (3911,1,1,0),(3919,1,1,0),(3923,1,1,0),(3931,1,1,0),(101,1,39,3943),(3947,1,1,0),
     (659,1,6,3967),(283,1,14,3967),(3967,1,1,0),(1987,1,2,3989),(181,1,22,3989),(3989,1,1,0),
     (571,1,7,4001),(4003,1,1,0),(4007,1,1,0),(4013,1,1,0),(4021,1,1,0),(4027,1,1,0),
     (269,1,15,4049),(311,1,13,4049),(4051,1,1,0),(4057,1,1,0),(271,1,15,4073),(4073,1,1,0),
     (4079,1,1,0),(67,1,61,4091),(4093,1,1,0),(4099,1,1,0),(37,2,3,4111),(4111,1,1,0),
     (1373,1,3,4127),(4127,1,1,0),(4133,1,1,0),(4139,1,1,0),(691,1,6,4153),(4153,1,1,0),
     (4159,1,1,0),(463,1,9,4177),(167,1,25,4177),(4177,1,1,0),(523,1,8,4201),(131,1,32,4201),
     (2099,1,2,4201),(4201,1,1,0),(61,1,69,4211),(4217,1,1,0),(4219,1,1,0),(1409,1,3,4229),
     (4231,1,1,0),(157,1,27,4241),(4243,1,1,0),(109,1,39,4253),(4259,1,1,0),(4261,1,1,0),
     (1423,1,3,4271),(4273,1,1,0),(1427,1,3,4283),(4289,1,1,0),(4297,1,1,0),(269,1,16,4327),
     (479,1,9,4327),(617,1,7,4327),(4327,1,1,0),(17,2,15,4337),(4339,1,1,0),(79,1,55,4349),
     (4349,1,1,0),(4357,1,1,0),(4363,1,1,0),(257,1,17,4373),(4373,1,1,0),(337,1,13,4391),
     (1097,1,4,4391),(4391,1,1,0),(4397,1,1,0),(881,1,5,4409),(4409,1,1,0),(631,1,7,4421),
     (4423,1,1,0),(211,1,21,4441),(193,1,23,4441),(4447,1,1,0),(4451,1,1,0),(4457,1,1,0),
     (4463,1,1,0),(263,1,17,4481),(1493,1,3,4481),(4483,1,1,0),(499,1,9,4493),(4493,1,1,0),
     (643,1,7,4507),(4507,1,1,0),(4513,1,1,0),(4519,1,1,0),(4523,1,1,0),(197,1,23,4547),
     (227,1,20,4547),(4549,1,1,0),(67,1,68,4561),(4561,1,1,0),(4567,1,1,0),(2287,1,2,4583),
     (4583,1,1,0),(4591,1,1,0),(4597,1,1,0),(4603,1,1,0),(1153,1,4,4621),(4621,1,1,0),
     (463,1,10,4637),(4639,1,1,0),(4643,1,1,0),(4651,1,1,0),(4657,1,1,0),(4663,1,1,0),
     (73,1,64,4673),(4679,1,1,0),(293,1,16,4691),(4691,1,1,0),(127,1,37,4703),(4703,1,1,0),
     (673,1,7,4721),(59,1,80,4721),(4729,1,1,0),(4733,1,1,0),(2371,1,2,4751),(4751,1,1,0),
     (4759,1,1,0),(149,1,32,4783),(281,1,17,4783),(4783,1,1,0),(4789,1,1,0),(4793,1,1,0),
     (4801,1,1,0),(229,1,21,4813),(4817,1,1,0),(127,1,38,4831),(4831,1,1,0),(1613,1,3,4861),
     (131,1,37,4861),(607,1,8,4861),(4861,1,1,0),(487,1,10,4871),(4877,1,1,0),(349,1,14,4889),
     (4889,1,1,0),(79,1,62,4903),(4903,1,1,0),(4909,1,1,0),(2459,1,2,4919),(4919,1,1,0),
     (379,1,13,4931),(4933,1,1,0),(4937,1,1,0),(4943,1,1,0),(4951,1,1,0),(4957,1,1,0),
     (191,1,26,4967),(4973,1,1,0),(293,1,17,4987),(4987,1,1,0),(4993,1,1,0),(4999,1,1,0),
     (5003,1,1,0),(5011,1,1,0),(5021,1,1,0),(5023,1,1,0),(719,1,7,5039),(5039,1,1,0),
     (631,1,8,5051),(5051,1,1,0),(5059,1,1,0),(137,1,37,5077),(5077,1,1,0),(5087,1,1,0),
     (1699,1,3,5099),(5107,1,1,0),(5113,1,1,0),(5119,1,1,0),(223,1,23,5147),(571,1,9,5147),
     (5147,1,1,0),(5153,1,1,0),(1721,1,3,5167),(5171,1,1,0),(5179,1,1,0),(5189,1,1,0),
     (5197,1,1,0),(127,1,41,5209),(5209,1,1,0),(307,1,17,5227),(5227,1,1,0),(5237,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover5237 (m k : ℕ) (hk : 8 ≤ k) (ha : 5237 ≤ m) (hb : m < 7841)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 7841 hk hb hm 5237
    [(1049,1,5,5261),(1051,1,5,5261),(5261,1,1,0),(251,1,21,5273),(5281,1,1,0),(23,2,10,5297),
     (5297,1,1,0),(5303,1,1,0),(5309,1,1,0),(197,1,27,5323),(5323,1,1,0),(5333,1,1,0),
     (137,1,39,5347),(5351,1,1,0),(1787,1,3,5381),(131,1,41,5381),(5381,1,1,0),(5387,1,1,0),
     (5393,1,1,0),(5399,1,1,0),(5407,1,1,0),(5417,1,1,0),(5419,1,1,0),(89,1,61,5431),
     (5437,1,1,0),(5443,1,1,0),(5449,1,1,0),(2729,1,2,5471),(1367,1,4,5471),(5477,1,1,0),
     (5483,1,1,0),(1831,1,3,5501),(5503,1,1,0),(5507,1,1,0),(89,1,62,5519),(5527,1,1,0),
     (5531,1,1,0),(163,1,34,5557),(617,1,9,5557),(5563,1,1,0),(5573,1,1,0),(5581,1,1,0),
     (5591,1,1,0),(2801,1,2,5623),(1871,1,3,5623),(5623,1,1,0),(313,1,18,5639),(5641,1,1,0),
     (5651,1,1,0),(5659,1,1,0),(5669,1,1,0),(631,1,9,5683),(5689,1,1,0),(5693,1,1,0),
     (5701,1,1,0),(5711,1,1,0),(5717,1,1,0),(179,1,32,5737),(5737,1,1,0),(5743,1,1,0),
     (5749,1,1,0),(443,1,13,5779),(577,1,10,5779),(5779,1,1,0),(5783,1,1,0),(5791,1,1,0),
     (5801,1,1,0),(5807,1,1,0),(5813,1,1,0),(5821,1,1,0),(5827,1,1,0),(139,1,42,5839),
     (5849,1,1,0),(5857,1,1,0),(5867,1,1,0),(5869,1,1,0),(5879,1,1,0),(5881,1,1,0),
     (491,1,12,5897),(5903,1,1,0),(2957,1,2,5923),(5923,1,1,0),(5927,1,1,0),(2969,1,2,5939),
     (5939,1,1,0),(661,1,9,5953),(5953,1,1,0),(271,1,22,5981),(181,1,33,5981),(5981,1,1,0),
     (5987,1,1,0),(2999,1,2,6007),(6007,1,1,0),(6011,1,1,0),(317,1,19,6029),(6029,1,1,0),
     (6037,1,1,0),(6047,1,1,0),(6053,1,1,0),(1213,1,5,6067),(6073,1,1,0),(6079,1,1,0),
     (6091,1,1,0),(6101,1,1,0),(6113,1,1,0),(6121,1,1,0),(6133,1,1,0),(6143,1,1,0),
     (6151,1,1,0),(6163,1,1,0),(6173,1,1,0),(1237,1,5,6197),(6197,1,1,0),(6203,1,1,0),
     (6211,1,1,0),(6221,1,1,0),(6229,1,1,0),(79,2,1,0),(6247,1,1,0),(6257,1,1,0),
     (6269,1,1,0),(6277,1,1,0),(6287,1,1,0),(6299,1,1,0),(6311,1,1,0),(6323,1,1,0),
     (6329,1,1,0),(6337,1,1,0),(6343,1,1,0),(6353,1,1,0),(6361,1,1,0),(6373,1,1,0),
     (6379,1,1,0),(6389,1,1,0),(6397,1,1,0),(149,1,43,6421),(131,1,49,6421),(6427,1,1,0),
     (137,1,47,6449),(6451,1,1,0),(281,1,23,6469),(6473,1,1,0),(6481,1,1,0),(6491,1,1,0),
     (929,1,7,6521),(181,1,36,6521),(6529,1,1,0),(3271,1,2,6547),(6553,1,1,0),(6563,1,1,0),
     (6571,1,1,0),(6581,1,1,0),(157,1,42,6599),(6607,1,1,0),(6619,1,1,0),(829,1,8,6637),
     (6637,1,1,0),(109,1,61,6653),(6661,1,1,0),(6673,1,1,0),(6679,1,1,0),(6691,1,1,0),
     (6703,1,1,0),(6709,1,1,0),(6719,1,1,0),(127,1,53,6733),(6737,1,1,0),(397,1,17,6761),
     (6761,1,1,0),(6763,1,1,0),(11,2,56,6779),(6781,1,1,0),(6793,1,1,0),(6803,1,1,0),
     (3407,1,2,6823),(6827,1,1,0),(6833,1,1,0),(6841,1,1,0),(149,1,46,6857),(6863,1,1,0),
     (6871,1,1,0),(6883,1,1,0),(431,1,16,6899),(6907,1,1,0),(6917,1,1,0),(433,1,16,6947),
     (631,1,11,6947),(6949,1,1,0),(6961,1,1,0),(6971,1,1,0),(6983,1,1,0),(6991,1,1,0),
     (7001,1,1,0),(7013,1,1,0),(7027,1,1,0),(7039,1,1,0),(7043,1,1,0),(7057,1,1,0),
     (7069,1,1,0),(7079,1,1,0),(173,1,41,7103),(7103,1,1,0),(7109,1,1,0),(7121,1,1,0),
     (7129,1,1,0),(2381,1,3,7151),(7151,1,1,0),(7159,1,1,0),(797,1,9,7177),(7187,1,1,0),
     (7193,1,1,0),(7207,1,1,0),(7219,1,1,0),(7229,1,1,0),(7243,1,1,0),(7253,1,1,0),
     (1453,1,5,7283),(251,1,29,7283),(7283,1,1,0),(7297,1,1,0),(7309,1,1,0),(7321,1,1,0),
     (7333,1,1,0),(3673,1,2,7349),(7351,1,1,0),(491,1,15,7369),(7369,1,1,0),(3691,1,2,7393),
     (7393,1,1,0),(823,1,9,7411),(7417,1,1,0),(2477,1,3,7433),(7433,1,1,0),(677,1,11,7451),
     (7459,1,1,0),(467,1,16,7477),(7481,1,1,0),(7489,1,1,0),(7499,1,1,0),(7507,1,1,0),
     (7517,1,1,0),(7529,1,1,0),(7541,1,1,0),(7549,1,1,0),(7561,1,1,0),(7573,1,1,0),
     (7583,1,1,0),(7591,1,1,0),(7603,1,1,0),(7607,1,1,0),(7621,1,1,0),(509,1,15,7639),
     (7649,1,1,0),(479,1,16,7669),(7673,1,1,0),(7687,1,1,0),(7699,1,1,0),(7703,1,1,0),
     (7717,1,1,0),(7727,1,1,0),(7741,1,1,0),(7753,1,1,0),(7759,1,1,0),(2591,1,3,7789),
     (599,1,13,7789),(7793,1,1,0),(211,1,37,7817),(7817,1,1,0),(7829,1,1,0),(7841,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover7841 (m k : ℕ) (hk : 8 ≤ k) (ha : 7841 ≤ m) (hb : m < 11719)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 11719 hk hb hm 7841
    [(7853,1,1,0),(7867,1,1,0),(7879,1,1,0),(7883,1,1,0),(359,1,22,7901),(7907,1,1,0),
     (7919,1,1,0),(7933,1,1,0),(7937,1,1,0),(7951,1,1,0),(7963,1,1,0),(3989,1,2,7993),
     (7993,1,1,0),(157,1,51,8009),(8017,1,1,0),(277,1,29,8039),(8039,1,1,0),(8053,1,1,0),
     (8069,1,1,0),(8081,1,1,0),(8093,1,1,0),(8101,1,1,0),(8117,1,1,0),(8123,1,1,0),
     (2713,1,3,8147),(8147,1,1,0),(8161,1,1,0),(8171,1,1,0),(8179,1,1,0),(8191,1,1,0),
     (283,1,29,8209),(8221,1,1,0),(8237,1,1,0),(8243,1,1,0),(2753,1,3,8263),(8273,1,1,0),
     (8287,1,1,0),(8297,1,1,0),(8311,1,1,0),(8317,1,1,0),(8329,1,1,0),(1669,1,5,8353),
     (8353,1,1,0),(8369,1,1,0),(8377,1,1,0),(8389,1,1,0),(41,2,5,8419),(8419,1,1,0),
     (8431,1,1,0),(8447,1,1,0),(8461,1,1,0),(8467,1,1,0),(499,1,17,8501),(2833,1,3,8501),
     (8513,1,1,0),(8527,1,1,0),(8543,1,1,0),(317,1,27,8563),(8573,1,1,0),(8581,1,1,0),
     (8597,1,1,0),(8609,1,1,0),(8623,1,1,0),(8629,1,1,0),(8641,1,1,0),(8647,1,1,0),
     (8663,1,1,0),(8677,1,1,0),(8693,1,1,0),(8707,1,1,0),(8719,1,1,0),(8731,1,1,0),
     (8747,1,1,0),(8761,1,1,0),(131,1,67,8779),(8783,1,1,0),(419,1,21,8803),(8807,1,1,0),
     (8821,1,1,0),(8837,1,1,0),(8849,1,1,0),(8863,1,1,0),(8867,1,1,0),(2221,1,4,8887),
     (8893,1,1,0),(2969,1,3,8923),(8923,1,1,0),(8933,1,1,0),(8941,1,1,0),(8951,1,1,0),
     (8963,1,1,0),(8971,1,1,0),(4493,1,2,8999),(9001,1,1,0),(9013,1,1,0),(9029,1,1,0),
     (9043,1,1,0),(9059,1,1,0),(9067,1,1,0),(757,1,12,9091),(9091,1,1,0),(9109,1,1,0),
     (9127,1,1,0),(9137,1,1,0),(9151,1,1,0),(9161,1,1,0),(9173,1,1,0),(9187,1,1,0),
     (9203,1,1,0),(9221,1,1,0),(9239,1,1,0),(9257,1,1,0),(4637,1,2,9277),(9283,1,1,0),
     (9293,1,1,0),(9311,1,1,0),(9323,1,1,0),(9341,1,1,0),(9349,1,1,0),(223,1,42,9371),
     (9377,1,1,0),(9391,1,1,0),(9403,1,1,0),(9421,1,1,0),(9439,1,1,0),(193,1,49,9461),
     (9473,1,1,0),(9491,1,1,0),(9497,1,1,0),(9511,1,1,0),(9521,1,1,0),(9539,1,1,0),
     (9551,1,1,0),(1367,1,7,9587),(9587,1,1,0),(9601,1,1,0),(9619,1,1,0),(9631,1,1,0),
     (9649,1,1,0),(9661,1,1,0),(9679,1,1,0),(9697,1,1,0),(347,1,28,9719),(9733,1,1,0),
     (9749,1,1,0),(9767,1,1,0),(9781,1,1,0),(9791,1,1,0),(9803,1,1,0),(9817,1,1,0),
     (9833,1,1,0),(9851,1,1,0),(9859,1,1,0),(9871,1,1,0),(9887,1,1,0),(9901,1,1,0),
     (9907,1,1,0),(9923,1,1,0),(9941,1,1,0),(9949,1,1,0),(9967,1,1,0),(9973,1,1,0),
     (1249,1,8,10007),(10009,1,1,0),(3343,1,3,10037),(10039,1,1,0),(479,1,21,10061),(10079,1,1,0),
     (10099,1,1,0),(10111,1,1,0),(307,1,33,10133),(10151,1,1,0),(10169,1,1,0),(10181,1,1,0),
     (10193,1,1,0),(10211,1,1,0),(10223,1,1,0),(10243,1,1,0),(10259,1,1,0),(10273,1,1,0),
     (10289,1,1,0),(10303,1,1,0),(10321,1,1,0),(10337,1,1,0),(10357,1,1,0),(10369,1,1,0),
     (3463,1,3,10391),(10399,1,1,0),(5209,1,2,10427),(10433,1,1,0),(10453,1,1,0),(10463,1,1,0),
     (10477,1,1,0),(10487,1,1,0),(10501,1,1,0),(10513,1,1,0),(10531,1,1,0),(1319,1,8,10559),
     (10567,1,1,0),(2647,1,4,10589),(10607,1,1,0),(10627,1,1,0),(10639,1,1,0),(10657,1,1,0),
     (10667,1,1,0),(10687,1,1,0),(10691,1,1,0),(10711,1,1,0),(10729,1,1,0),(10739,1,1,0),
     (10753,1,1,0),(10771,1,1,0),(10789,1,1,0),(10799,1,1,0),(541,1,20,10831),(10837,1,1,0),
     (10853,1,1,0),(10867,1,1,0),(10883,1,1,0),(10903,1,1,0),(10909,1,1,0),(1093,1,10,10937),
     (10949,1,1,0),(10957,1,1,0),(10973,1,1,0),(10993,1,1,0),(11003,1,1,0),(151,1,73,11027),
     (11027,1,1,0),(11047,1,1,0),(11069,1,1,0),(11087,1,1,0),(11093,1,1,0),(11113,1,1,0),
     (11131,1,1,0),(11149,1,1,0),(11171,1,1,0),(11177,1,1,0),(11197,1,1,0),(11213,1,1,0),
     (239,1,47,11239),(11251,1,1,0),(11273,1,1,0),(11287,1,1,0),(11299,1,1,0),(11321,1,1,0),
     (11329,1,1,0),(11351,1,1,0),(11369,1,1,0),(11383,1,1,0),(11399,1,1,0),(11411,1,1,0),
     (11423,1,1,0),(11443,1,1,0),(11447,1,1,0),(11467,1,1,0),(11489,1,1,0),(11503,1,1,0),
     (11519,1,1,0),(11527,1,1,0),(11549,1,1,0),(11551,1,1,0),(643,1,18,11579),(11597,1,1,0),
     (11617,1,1,0),(11633,1,1,0),(5827,1,2,11657),(11677,1,1,0),(11699,1,1,0),(11719,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover11719 (m k : ℕ) (hk : 8 ≤ k) (ha : 11719 ≤ m) (hb : m < 17989)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 17989 hk hb hm 11719
    [(11731,1,1,0),(11743,1,1,0),(1307,1,9,11777),(11783,1,1,0),(11801,1,1,0),(11821,1,1,0),
     (11839,1,1,0),(659,1,18,11863),(11867,1,1,0),(11887,1,1,0),(11909,1,1,0),(11927,1,1,0),
     (11941,1,1,0),(11959,1,1,0),(11981,1,1,0),(11987,1,1,0),(12007,1,1,0),(12011,1,1,0),
     (547,1,22,12037),(12049,1,1,0),(12073,1,1,0),(12097,1,1,0),(12119,1,1,0),(12143,1,1,0),
     (12163,1,1,0),(1741,1,7,12197),(12211,1,1,0),(12227,1,1,0),(12251,1,1,0),(12269,1,1,0),
     (12289,1,1,0),(12301,1,1,0),(12323,1,1,0),(12347,1,1,0),(1237,1,10,12373),(12391,1,1,0),
     (12413,1,1,0),(12437,1,1,0),(12457,1,1,0),(12479,1,1,0),(12503,1,1,0),(12527,1,1,0),
     (12547,1,1,0),(12569,1,1,0),(12589,1,1,0),(12613,1,1,0),(12637,1,1,0),(12659,1,1,0),
     (12671,1,1,0),(12689,1,1,0),(12713,1,1,0),(12721,1,1,0),(12743,1,1,0),(12763,1,1,0),
     (12781,1,1,0),(12799,1,1,0),(12823,1,1,0),(12841,1,1,0),(12853,1,1,0),(613,1,21,12889),
     (12893,1,1,0),(12917,1,1,0),(12941,1,1,0),(12959,1,1,0),(12983,1,1,0),(13007,1,1,0),
     (13033,1,1,0),(13049,1,1,0),(13063,1,1,0),(4363,1,3,13093),(13109,1,1,0),(13127,1,1,0),
     (13151,1,1,0),(13177,1,1,0),(13187,1,1,0),(181,1,73,13217),(13229,1,1,0),(13249,1,1,0),
     (13267,1,1,0),(13291,1,1,0),(13313,1,1,0),(13339,1,1,0),(3,5,55,13367),(13381,1,1,0),
     (13399,1,1,0),(13421,1,1,0),(13441,1,1,0),(13463,1,1,0),(13487,1,1,0),(13513,1,1,0),
     (13537,1,1,0),(13553,1,1,0),(13577,1,1,0),(13597,1,1,0),(13619,1,1,0),(13633,1,1,0),
     (13649,1,1,0),(13669,1,1,0),(13693,1,1,0),(13711,1,1,0),(13729,1,1,0),(13751,1,1,0),
     (13763,1,1,0),(13789,1,1,0),(13807,1,1,0),(13831,1,1,0),(13841,1,1,0),(13859,1,1,0),
     (13883,1,1,0),(13907,1,1,0),(13933,1,1,0),(349,1,40,13963),(13967,1,1,0),(6997,1,2,13997),
     (14011,1,1,0),(14033,1,1,0),(14057,1,1,0),(14083,1,1,0),(14107,1,1,0),(257,1,55,14143),
     (14159,1,1,0),(14177,1,1,0),(14197,1,1,0),(14221,1,1,0),(14249,1,1,0),(14251,1,1,0),
     (4759,1,3,14281),(14303,1,1,0),(14327,1,1,0),(14347,1,1,0),(14369,1,1,0),(14389,1,1,0),
     (14411,1,1,0),(14437,1,1,0),(14461,1,1,0),(14489,1,1,0),(14503,1,1,0),(14519,1,1,0),
     (14543,1,1,0),(14563,1,1,0),(14591,1,1,0),(14593,1,1,0),(14621,1,1,0),(14639,1,1,0),
     (14657,1,1,0),(14683,1,1,0),(14699,1,1,0),(14723,1,1,0),(14747,1,1,0),(14771,1,1,0),
     (14797,1,1,0),(14821,1,1,0),(14843,1,1,0),(14869,1,1,0),(14897,1,1,0),(14923,1,1,0),
     (14951,1,1,0),(14969,1,1,0),(14983,1,1,0),(883,1,17,15013),(15031,1,1,0),(15061,1,1,0),
     (15091,1,1,0),(15121,1,1,0),(15149,1,1,0),(15173,1,1,0),(15199,1,1,0),(15227,1,1,0),
     (15241,1,1,0),(15271,1,1,0),(15299,1,1,0),(15329,1,1,0),(15359,1,1,0),(15383,1,1,0),
     (15413,1,1,0),(15443,1,1,0),(15473,1,1,0),(15497,1,1,0),(15527,1,1,0),(15551,1,1,0),
     (15581,1,1,0),(15607,1,1,0),(15629,1,1,0),(15649,1,1,0),(15679,1,1,0),(15683,1,1,0),
     (827,1,19,15727),(15739,1,1,0),(15767,1,1,0),(15797,1,1,0),(15823,1,1,0),(7927,1,2,15859),
     (15881,1,1,0),(15907,1,1,0),(15937,1,1,0),(15959,1,1,0),(15973,1,1,0),(16001,1,1,0),
     (16033,1,1,0),(16063,1,1,0),(16091,1,1,0),(16111,1,1,0),(16141,1,1,0),(599,1,27,16183),
     (16193,1,1,0),(16223,1,1,0),(16253,1,1,0),(16273,1,1,0),(16301,1,1,0),(16333,1,1,0),
     (16363,1,1,0),(16381,1,1,0),(16411,1,1,0),(16433,1,1,0),(16453,1,1,0),(16481,1,1,0),
     (16493,1,1,0),(16519,1,1,0),(16547,1,1,0),(16573,1,1,0),(16603,1,1,0),(16633,1,1,0),
     (16661,1,1,0),(16693,1,1,0),(16703,1,1,0),(16729,1,1,0),(16759,1,1,0),(16787,1,1,0),
     (16811,1,1,0),(16843,1,1,0),(16871,1,1,0),(16903,1,1,0),(16931,1,1,0),(16963,1,1,0),
     (16993,1,1,0),(17021,1,1,0),(17053,1,1,0),(17077,1,1,0),(17107,1,1,0),(17137,1,1,0),
     (17167,1,1,0),(17191,1,1,0),(17209,1,1,0),(17239,1,1,0),(17257,1,1,0),(17291,1,1,0),
     (17321,1,1,0),(17351,1,1,0),(17383,1,1,0),(17417,1,1,0),(17449,1,1,0),(17483,1,1,0),
     (17509,1,1,0),(17539,1,1,0),(17573,1,1,0),(17599,1,1,0),(17627,1,1,0),(17659,1,1,0),
     (17683,1,1,0),(17713,1,1,0),(17747,1,1,0),(17761,1,1,0),(17791,1,1,0),(17807,1,1,0),
     (17839,1,1,0),(17863,1,1,0),(17891,1,1,0),(17923,1,1,0),(17957,1,1,0),(17989,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover17989 (m k : ℕ) (hk : 8 ≤ k) (ha : 17989 ≤ m) (hb : m < 28229)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 28229 hk hb hm 17989
    [(18013,1,1,0),(18049,1,1,0),(18077,1,1,0),(18097,1,1,0),(18133,1,1,0),(18169,1,1,0),
     (18199,1,1,0),(18233,1,1,0),(18269,1,1,0),(18301,1,1,0),(18329,1,1,0),(18353,1,1,0),
     (18379,1,1,0),(18413,1,1,0),(18443,1,1,0),(18461,1,1,0),(18493,1,1,0),(18523,1,1,0),
     (18553,1,1,0),(18587,1,1,0),(18617,1,1,0),(18637,1,1,0),(18671,1,1,0),(18701,1,1,0),
     (18731,1,1,0),(18757,1,1,0),(18793,1,1,0),(18803,1,1,0),(18839,1,1,0),(18869,1,1,0),
     (18899,1,1,0),(18919,1,1,0),(18947,1,1,0),(18979,1,1,0),(19013,1,1,0),(19051,1,1,0),
     (19087,1,1,0),(19121,1,1,0),(19157,1,1,0),(19183,1,1,0),(19219,1,1,0),(19249,1,1,0),
     (19273,1,1,0),(19309,1,1,0),(19333,1,1,0),(587,1,33,19373),(19403,1,1,0),(19441,1,1,0),
     (19477,1,1,0),(19507,1,1,0),(19543,1,1,0),(19577,1,1,0),(19609,1,1,0),(307,1,64,19661),
     (19687,1,1,0),(19717,1,1,0),(19753,1,1,0),(19777,1,1,0),(19813,1,1,0),(19843,1,1,0),
     (19867,1,1,0),(19891,1,1,0),(19927,1,1,0),(19963,1,1,0),(19997,1,1,0),(20029,1,1,0),
     (20063,1,1,0),(20101,1,1,0),(20129,1,1,0),(20161,1,1,0),(20201,1,1,0),(20233,1,1,0),
     (20269,1,1,0),(20297,1,1,0),(20333,1,1,0),(20369,1,1,0),(20407,1,1,0),(20443,1,1,0),
     (20483,1,1,0),(20521,1,1,0),(20551,1,1,0),(20563,1,1,0),(20599,1,1,0),(20639,1,1,0),
     (20663,1,1,0),(20693,1,1,0),(20731,1,1,0),(20771,1,1,0),(20809,1,1,0),(20849,1,1,0),
     (20887,1,1,0),(20921,1,1,0),(20959,1,1,0),(20983,1,1,0),(21023,1,1,0),(21061,1,1,0),
     (21101,1,1,0),(21143,1,1,0),(21179,1,1,0),(21221,1,1,0),(21247,1,1,0),(21283,1,1,0),
     (21323,1,1,0),(21347,1,1,0),(21383,1,1,0),(21419,1,1,0),(21433,1,1,0),(21467,1,1,0),
     (21503,1,1,0),(21529,1,1,0),(21569,1,1,0),(21611,1,1,0),(21649,1,1,0),(21683,1,1,0),
     (21713,1,1,0),(21751,1,1,0),(21787,1,1,0),(21821,1,1,0),(21863,1,1,0),(21893,1,1,0),
     (21929,1,1,0),(21961,1,1,0),(22003,1,1,0),(22039,1,1,0),(22079,1,1,0),(22123,1,1,0),
     (22159,1,1,0),(22193,1,1,0),(22229,1,1,0),(22273,1,1,0),(22307,1,1,0),(22349,1,1,0),
     (22391,1,1,0),(22433,1,1,0),(22469,1,1,0),(22511,1,1,0),(22549,1,1,0),(22573,1,1,0),
     (22613,1,1,0),(22651,1,1,0),(22691,1,1,0),(22727,1,1,0),(22769,1,1,0),(22811,1,1,0),
     (22853,1,1,0),(22877,1,1,0),(22921,1,1,0),(22963,1,1,0),(23003,1,1,0),(23041,1,1,0),
     (23087,1,1,0),(23131,1,1,0),(23173,1,1,0),(23209,1,1,0),(23251,1,1,0),(23297,1,1,0),
     (23339,1,1,0),(23371,1,1,0),(23417,1,1,0),(23459,1,1,0),(23497,1,1,0),(23539,1,1,0),
     (23581,1,1,0),(23627,1,1,0),(23671,1,1,0),(23689,1,1,0),(23719,1,1,0),(23761,1,1,0),
     (23801,1,1,0),(23833,1,1,0),(23879,1,1,0),(23917,1,1,0),(23957,1,1,0),(24001,1,1,0),
     (24049,1,1,0),(24097,1,1,0),(24137,1,1,0),(24181,1,1,0),(24229,1,1,0),(24251,1,1,0),
     (24281,1,1,0),(24329,1,1,0),(24373,1,1,0),(24421,1,1,0),(24469,1,1,0),(24517,1,1,0),
     (24551,1,1,0),(24593,1,1,0),(24631,1,1,0),(24677,1,1,0),(24709,1,1,0),(24749,1,1,0),
     (24793,1,1,0),(24841,1,1,0),(24889,1,1,0),(24923,1,1,0),(24971,1,1,0),(25013,1,1,0),
     (25057,1,1,0),(25097,1,1,0),(25147,1,1,0),(25189,1,1,0),(25237,1,1,0),(25261,1,1,0),
     (25309,1,1,0),(25357,1,1,0),(25391,1,1,0),(25439,1,1,0),(25471,1,1,0),(4253,1,6,25523),
     (25561,1,1,0),(25609,1,1,0),(25657,1,1,0),(25703,1,1,0),(25747,1,1,0),(25793,1,1,0),
     (25841,1,1,0),(25889,1,1,0),(25939,1,1,0),(25981,1,1,0),(26029,1,1,0),(26053,1,1,0),
     (26099,1,1,0),(26141,1,1,0),(26189,1,1,0),(26237,1,1,0),(26267,1,1,0),(26317,1,1,0),
     (26357,1,1,0),(26407,1,1,0),(26459,1,1,0),(26501,1,1,0),(26539,1,1,0),(26591,1,1,0),
     (26641,1,1,0),(26693,1,1,0),(26737,1,1,0),(26783,1,1,0),(26833,1,1,0),(26881,1,1,0),
     (26927,1,1,0),(26959,1,1,0),(27011,1,1,0),(27061,1,1,0),(27109,1,1,0),(27143,1,1,0),
     (27197,1,1,0),(27241,1,1,0),(27283,1,1,0),(27337,1,1,0),(27367,1,1,0),(27409,1,1,0),
     (27457,1,1,0),(27509,1,1,0),(27551,1,1,0),(27583,1,1,0),(27631,1,1,0),(27673,1,1,0),
     (27701,1,1,0),(27751,1,1,0),(27803,1,1,0),(27851,1,1,0),(27901,1,1,0),(27953,1,1,0),
     (28001,1,1,0),(28057,1,1,0),(28111,1,1,0),(28163,1,1,0),(28219,1,1,0),(28229,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover28229 (m k : ℕ) (hk : 8 ≤ k) (ha : 28229 ≤ m) (hb : m < 45439)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 45439 hk hb hm 28229
    [(28283,1,1,0),(28319,1,1,0),(28351,1,1,0),(28403,1,1,0),(28447,1,1,0),(28499,1,1,0),
     (28549,1,1,0),(28603,1,1,0),(28657,1,1,0),(28711,1,1,0),(28759,1,1,0),(28813,1,1,0),
     (28867,1,1,0),(28921,1,1,0),(28961,1,1,0),(29017,1,1,0),(29063,1,1,0),(29101,1,1,0),
     (29153,1,1,0),(29209,1,1,0),(29251,1,1,0),(29303,1,1,0),(29347,1,1,0),(29401,1,1,0),
     (29453,1,1,0),(29501,1,1,0),(29537,1,1,0),(29587,1,1,0),(29641,1,1,0),(29683,1,1,0),
     (29741,1,1,0),(29789,1,1,0),(29837,1,1,0),(29881,1,1,0),(29927,1,1,0),(29983,1,1,0),
     (30029,1,1,0),(30089,1,1,0),(30139,1,1,0),(30197,1,1,0),(30253,1,1,0),(30313,1,1,0),
     (30367,1,1,0),(30427,1,1,0),(30469,1,1,0),(30529,1,1,0),(30577,1,1,0),(30637,1,1,0),
     (30697,1,1,0),(30757,1,1,0),(30817,1,1,0),(30871,1,1,0),(30931,1,1,0),(30983,1,1,0),
     (31039,1,1,0),(31091,1,1,0),(31153,1,1,0),(31193,1,1,0),(31253,1,1,0),(31307,1,1,0),
     (31357,1,1,0),(31397,1,1,0),(983,1,32,31469),(31517,1,1,0),(31573,1,1,0),(31627,1,1,0),
     (31687,1,1,0),(31741,1,1,0),(31799,1,1,0),(31859,1,1,0),(31907,1,1,0),(31963,1,1,0),
     (32009,1,1,0),(32069,1,1,0),(32119,1,1,0),(32183,1,1,0),(32237,1,1,0),(32299,1,1,0),
     (32363,1,1,0),(32423,1,1,0),(32479,1,1,0),(32537,1,1,0),(32587,1,1,0),(32647,1,1,0),
     (32707,1,1,0),(32771,1,1,0),(32833,1,1,0),(32887,1,1,0),(32941,1,1,0),(32999,1,1,0),
     (33053,1,1,0),(33119,1,1,0),(33181,1,1,0),(33247,1,1,0),(33311,1,1,0),(33377,1,1,0),
     (33427,1,1,0),(33493,1,1,0),(33547,1,1,0),(33613,1,1,0),(33679,1,1,0),(33739,1,1,0),
     (33797,1,1,0),(33863,1,1,0),(33923,1,1,0),(33967,1,1,0),(34033,1,1,0),(34061,1,1,0),
     (34129,1,1,0),(34183,1,1,0),(34231,1,1,0),(34297,1,1,0),(34361,1,1,0),(34429,1,1,0),
     (34487,1,1,0),(34549,1,1,0),(34613,1,1,0),(34679,1,1,0),(34747,1,1,0),(34807,1,1,0),
     (34871,1,1,0),(34939,1,1,0),(34981,1,1,0),(35027,1,1,0),(35089,1,1,0),(35159,1,1,0),
     (35227,1,1,0),(35291,1,1,0),(35353,1,1,0),(35423,1,1,0),(35491,1,1,0),(35543,1,1,0),
     (35603,1,1,0),(35671,1,1,0),(35731,1,1,0),(35801,1,1,0),(35869,1,1,0),(35933,1,1,0),
     (35999,1,1,0),(36067,1,1,0),(36137,1,1,0),(36209,1,1,0),(36277,1,1,0),(36343,1,1,0),
     (36389,1,1,0),(36457,1,1,0),(36529,1,1,0),(36599,1,1,0),(36671,1,1,0),(36739,1,1,0),
     (36809,1,1,0),(36877,1,1,0),(36947,1,1,0),(37019,1,1,0),(37087,1,1,0),(37159,1,1,0),
     (37223,1,1,0),(37277,1,1,0),(37339,1,1,0),(37409,1,1,0),(37483,1,1,0),(37549,1,1,0),
     (37619,1,1,0),(37693,1,1,0),(37747,1,1,0),(37813,1,1,0),(37879,1,1,0),(37951,1,1,0),
     (38011,1,1,0),(38083,1,1,0),(38153,1,1,0),(38219,1,1,0),(38287,1,1,0),(38351,1,1,0),
     (38393,1,1,0),(38461,1,1,0),(38501,1,1,0),(38569,1,1,0),(38639,1,1,0),(38713,1,1,0),
     (38783,1,1,0),(38851,1,1,0),(38923,1,1,0),(38993,1,1,0),(39047,1,1,0),(39119,1,1,0),
     (39191,1,1,0),(39251,1,1,0),(39323,1,1,0),(39397,1,1,0),(39461,1,1,0),(39521,1,1,0),
     (39581,1,1,0),(39659,1,1,0),(39733,1,1,0),(39799,1,1,0),(39877,1,1,0),(39953,1,1,0),
     (40031,1,1,0),(40111,1,1,0),(40189,1,1,0),(40253,1,1,0),(40289,1,1,0),(40361,1,1,0),
     (40433,1,1,0),(40507,1,1,0),(40583,1,1,0),(40639,1,1,0),(40709,1,1,0),(40787,1,1,0),
     (40867,1,1,0),(40939,1,1,0),(41017,1,1,0),(41081,1,1,0),(41161,1,1,0),(41243,1,1,0),
     (41299,1,1,0),(41381,1,1,0),(41453,1,1,0),(41521,1,1,0),(41603,1,1,0),(41681,1,1,0),
     (41761,1,1,0),(41843,1,1,0),(41911,1,1,0),(41983,1,1,0),(42061,1,1,0),(42139,1,1,0),
     (42223,1,1,0),(42307,1,1,0),(42391,1,1,0),(42473,1,1,0),(42557,1,1,0),(42641,1,1,0),
     (42719,1,1,0),(42797,1,1,0),(42863,1,1,0),(42943,1,1,0),(43019,1,1,0),(43103,1,1,0),
     (43189,1,1,0),(43271,1,1,0),(43331,1,1,0),(43411,1,1,0),(43487,1,1,0),(43573,1,1,0),
     (43651,1,1,0),(43721,1,1,0),(43801,1,1,0),(43867,1,1,0),(43951,1,1,0),(44029,1,1,0),
     (44111,1,1,0),(44189,1,1,0),(44273,1,1,0),(44357,1,1,0),(44417,1,1,0),(44501,1,1,0),
     (44587,1,1,0),(44657,1,1,0),(44741,1,1,0),(44819,1,1,0),(44893,1,1,0),(44971,1,1,0),
     (45053,1,1,0),(45139,1,1,0),(45197,1,1,0),(45281,1,1,0),(45361,1,1,0),(45439,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover45439 (m k : ℕ) (hk : 8 ≤ k) (ha : 45439 ≤ m) (hb : m < 74873)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 74873 hk hb hm 45439
    [(45523,1,1,0),(45613,1,1,0),(45697,1,1,0),(45779,1,1,0),(45869,1,1,0),(45959,1,1,0),
     (46049,1,1,0),(46141,1,1,0),(46229,1,1,0),(46309,1,1,0),(46399,1,1,0),(46489,1,1,0),
     (46573,1,1,0),(46663,1,1,0),(46751,1,1,0),(46831,1,1,0),(46919,1,1,0),(46997,1,1,0),
     (47087,1,1,0),(47161,1,1,0),(47251,1,1,0),(47339,1,1,0),(47431,1,1,0),(47521,1,1,0),
     (47609,1,1,0),(47701,1,1,0),(47791,1,1,0),(47881,1,1,0),(47969,1,1,0),(48049,1,1,0),
     (48131,1,1,0),(48221,1,1,0),(48313,1,1,0),(48409,1,1,0),(48497,1,1,0),(48593,1,1,0),
     (48679,1,1,0),(48767,1,1,0),(48859,1,1,0),(48953,1,1,0),(49043,1,1,0),(49139,1,1,0),
     (49223,1,1,0),(49307,1,1,0),(49393,1,1,0),(49481,1,1,0),(49559,1,1,0),(49639,1,1,0),
     (49727,1,1,0),(49823,1,1,0),(49921,1,1,0),(49999,1,1,0),(50093,1,1,0),(50177,1,1,0),
     (50273,1,1,0),(50363,1,1,0),(50461,1,1,0),(50551,1,1,0),(50651,1,1,0),(50741,1,1,0),
     (50839,1,1,0),(50929,1,1,0),(51001,1,1,0),(51071,1,1,0),(51169,1,1,0),(51263,1,1,0),
     (51361,1,1,0),(51461,1,1,0),(51563,1,1,0),(51659,1,1,0),(51749,1,1,0),(51839,1,1,0),
     (51941,1,1,0),(52027,1,1,0),(52127,1,1,0),(52223,1,1,0),(52321,1,1,0),(52391,1,1,0),
     (52489,1,1,0),(52583,1,1,0),(52673,1,1,0),(52769,1,1,0),(52861,1,1,0),(52963,1,1,0),
     (53051,1,1,0),(53149,1,1,0),(53239,1,1,0),(53327,1,1,0),(53419,1,1,0),(53507,1,1,0),
     (53611,1,1,0),(53717,1,1,0),(53819,1,1,0),(53923,1,1,0),(54013,1,1,0),(54121,1,1,0),
     (54217,1,1,0),(54323,1,1,0),(54421,1,1,0),(54521,1,1,0),(54629,1,1,0),(54727,1,1,0),
     (54833,1,1,0),(54941,1,1,0),(55049,1,1,0),(55147,1,1,0),(55249,1,1,0),(55351,1,1,0),
     (55457,1,1,0),(55547,1,1,0),(55639,1,1,0),(55733,1,1,0),(55843,1,1,0),(55949,1,1,0),
     (56053,1,1,0),(56149,1,1,0),(56249,1,1,0),(56359,1,1,0),(56467,1,1,0),(56569,1,1,0),
     (56681,1,1,0),(56783,1,1,0),(56893,1,1,0),(56999,1,1,0),(57107,1,1,0),(57221,1,1,0),
     (57331,1,1,0),(57427,1,1,0),(57529,1,1,0),(57641,1,1,0),(57751,1,1,0),(57859,1,1,0),
     (57973,1,1,0),(58073,1,1,0),(58189,1,1,0),(58271,1,1,0),(58379,1,1,0),(58481,1,1,0),
     (58579,1,1,0),(58693,1,1,0),(58789,1,1,0),(58901,1,1,0),(59011,1,1,0),(59123,1,1,0),
     (59239,1,1,0),(59357,1,1,0),(59473,1,1,0),(59581,1,1,0),(59699,1,1,0),(59809,1,1,0),
     (59921,1,1,0),(60037,1,1,0),(60149,1,1,0),(60259,1,1,0),(60373,1,1,0),(60493,1,1,0),
     (60611,1,1,0),(60727,1,1,0),(60821,1,1,0),(60937,1,1,0),(61057,1,1,0),(61169,1,1,0),
     (61291,1,1,0),(61409,1,1,0),(61519,1,1,0),(61637,1,1,0),(61757,1,1,0),(61879,1,1,0),
     (61991,1,1,0),(62099,1,1,0),(62219,1,1,0),(62327,1,1,0),(62423,1,1,0),(62539,1,1,0),
     (62659,1,1,0),(62773,1,1,0),(62897,1,1,0),(62989,1,1,0),(63113,1,1,0),(63211,1,1,0),
     (63337,1,1,0),(63463,1,1,0),(63589,1,1,0),(63709,1,1,0),(63823,1,1,0),(63949,1,1,0),
     (64067,1,1,0),(64189,1,1,0),(64303,1,1,0),(64403,1,1,0),(64513,1,1,0),(64633,1,1,0),
     (64747,1,1,0),(64871,1,1,0),(64997,1,1,0),(65123,1,1,0),(65239,1,1,0),(65357,1,1,0),
     (65479,1,1,0),(65609,1,1,0),(65731,1,1,0),(65851,1,1,0),(65981,1,1,0),(66109,1,1,0),
     (66239,1,1,0),(66361,1,1,0),(66491,1,1,0),(66617,1,1,0),(66749,1,1,0),(66877,1,1,0),
     (67003,1,1,0),(67129,1,1,0),(67261,1,1,0),(67391,1,1,0),(67523,1,1,0),(67651,1,1,0),
     (67783,1,1,0),(67901,1,1,0),(68023,1,1,0),(68147,1,1,0),(68281,1,1,0),(68399,1,1,0),
     (68531,1,1,0),(68659,1,1,0),(68791,1,1,0),(68927,1,1,0),(69061,1,1,0),(69197,1,1,0),
     (69317,1,1,0),(69439,1,1,0),(69557,1,1,0),(69691,1,1,0),(69829,1,1,0),(69959,1,1,0),
     (70079,1,1,0),(70207,1,1,0),(70327,1,1,0),(70459,1,1,0),(70589,1,1,0),(70729,1,1,0),
     (70867,1,1,0),(70999,1,1,0),(71129,1,1,0),(71263,1,1,0),(71399,1,1,0),(71537,1,1,0),
     (71671,1,1,0),(71809,1,1,0),(71947,1,1,0),(72089,1,1,0),(72229,1,1,0),(72367,1,1,0),
     (72503,1,1,0),(72647,1,1,0),(72767,1,1,0),(72911,1,1,0),(73043,1,1,0),(73189,1,1,0),
     (73331,1,1,0),(73477,1,1,0),(73613,1,1,0),(73757,1,1,0),(73897,1,1,0),(74027,1,1,0),
     (74167,1,1,0),(74311,1,1,0),(74453,1,1,0),(74597,1,1,0),(74731,1,1,0),(74873,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover74873 (m k : ℕ) (hk : 8 ≤ k) (ha : 74873 ≤ m) (hb : m < 125197)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 125197 hk hb hm 74873
    [(75017,1,1,0),(75167,1,1,0),(75307,1,1,0),(75437,1,1,0),(75583,1,1,0),(75731,1,1,0),
     (75869,1,1,0),(76003,1,1,0),(76147,1,1,0),(76289,1,1,0),(76441,1,1,0),(76579,1,1,0),
     (76717,1,1,0),(76847,1,1,0),(76991,1,1,0),(77141,1,1,0),(77291,1,1,0),(77431,1,1,0),
     (77573,1,1,0),(77723,1,1,0),(77867,1,1,0),(78017,1,1,0),(78173,1,1,0),(78317,1,1,0),
     (78467,1,1,0),(78623,1,1,0),(78779,1,1,0),(78929,1,1,0),(79063,1,1,0),(79201,1,1,0),
     (79357,1,1,0),(79493,1,1,0),(79633,1,1,0),(79777,1,1,0),(79907,1,1,0),(80051,1,1,0),
     (80209,1,1,0),(80369,1,1,0),(80527,1,1,0),(80687,1,1,0),(80833,1,1,0),(80989,1,1,0),
     (81131,1,1,0),(81293,1,1,0),(81439,1,1,0),(81569,1,1,0),(81727,1,1,0),(81883,1,1,0),
     (82039,1,1,0),(82193,1,1,0),(82351,1,1,0),(82507,1,1,0),(82657,1,1,0),(82813,1,1,0),
     (82963,1,1,0),(83117,1,1,0),(83273,1,1,0),(83437,1,1,0),(83597,1,1,0),(83761,1,1,0),
     (83921,1,1,0),(84067,1,1,0),(84229,1,1,0),(84391,1,1,0),(84559,1,1,0),(84719,1,1,0),
     (84871,1,1,0),(85037,1,1,0),(85201,1,1,0),(85369,1,1,0),(85531,1,1,0),(85691,1,1,0),
     (85853,1,1,0),(86017,1,1,0),(86183,1,1,0),(86353,1,1,0),(86509,1,1,0),(86677,1,1,0),
     (86843,1,1,0),(87013,1,1,0),(87187,1,1,0),(87359,1,1,0),(87523,1,1,0),(87697,1,1,0),
     (87869,1,1,0),(88037,1,1,0),(88211,1,1,0),(88379,1,1,0),(88547,1,1,0),(88721,1,1,0),
     (88897,1,1,0),(89071,1,1,0),(89237,1,1,0),(89413,1,1,0),(89591,1,1,0),(89767,1,1,0),
     (89939,1,1,0),(90107,1,1,0),(90281,1,1,0),(90439,1,1,0),(90619,1,1,0),(90793,1,1,0),
     (90971,1,1,0),(91151,1,1,0),(91331,1,1,0),(91513,1,1,0),(91691,1,1,0),(91873,1,1,0),
     (92051,1,1,0),(92233,1,1,0),(92413,1,1,0),(92593,1,1,0),(92767,1,1,0),(92951,1,1,0),
     (93133,1,1,0),(93319,1,1,0),(93503,1,1,0),(93683,1,1,0),(93851,1,1,0),(94033,1,1,0),
     (94219,1,1,0),(94399,1,1,0),(94583,1,1,0),(94771,1,1,0),(94951,1,1,0),(95131,1,1,0),
     (95317,1,1,0),(95507,1,1,0),(95651,1,1,0),(95819,1,1,0),(96001,1,1,0),(96181,1,1,0),
     (96353,1,1,0),(96527,1,1,0),(96703,1,1,0),(96893,1,1,0),(97081,1,1,0),(97259,1,1,0),
     (97453,1,1,0),(97613,1,1,0),(97789,1,1,0),(97973,1,1,0),(98143,1,1,0),(98327,1,1,0),
     (98519,1,1,0),(98713,1,1,0),(98909,1,1,0),(99103,1,1,0),(99289,1,1,0),(99487,1,1,0),
     (99679,1,1,0),(99877,1,1,0),(100069,1,1,0),(100267,1,1,0),(100459,1,1,0),(100649,1,1,0),
     (100847,1,1,0),(101027,1,1,0),(101221,1,1,0),(101419,1,1,0),(101611,1,1,0),(101807,1,1,0),
     (102001,1,1,0),(102203,1,1,0),(102407,1,1,0),(102611,1,1,0),(102811,1,1,0),(103007,1,1,0),
     (103183,1,1,0),(103387,1,1,0),(103591,1,1,0),(103787,1,1,0),(103993,1,1,0),(104183,1,1,0),
     (104383,1,1,0),(104579,1,1,0),(104779,1,1,0),(104987,1,1,0),(105173,1,1,0),(105379,1,1,0),
     (105563,1,1,0),(105769,1,1,0),(105977,1,1,0),(106187,1,1,0),(106397,1,1,0),(106591,1,1,0),
     (106801,1,1,0),(106993,1,1,0),(107201,1,1,0),(107377,1,1,0),(107581,1,1,0),(107791,1,1,0),
     (107999,1,1,0),(108211,1,1,0),(108421,1,1,0),(108637,1,1,0),(108827,1,1,0),(109037,1,1,0),
     (109253,1,1,0),(109471,1,1,0),(109673,1,1,0),(109891,1,1,0),(110083,1,1,0),(110291,1,1,0),
     (110503,1,1,0),(110711,1,1,0),(110927,1,1,0),(111143,1,1,0),(111347,1,1,0),(111539,1,1,0),
     (111751,1,1,0),(111973,1,1,0),(112181,1,1,0),(112403,1,1,0),(112621,1,1,0),(112843,1,1,0),
     (113063,1,1,0),(113287,1,1,0),(113513,1,1,0),(113731,1,1,0),(113957,1,1,0),(114167,1,1,0),
     (114377,1,1,0),(114601,1,1,0),(114827,1,1,0),(115021,1,1,0),(115249,1,1,0),(115471,1,1,0),
     (115693,1,1,0),(115903,1,1,0),(116131,1,1,0),(116359,1,1,0),(116579,1,1,0),(116803,1,1,0),
     (117023,1,1,0),(117251,1,1,0),(117443,1,1,0),(117673,1,1,0),(117899,1,1,0),(118127,1,1,0),
     (118361,1,1,0),(118589,1,1,0),(118819,1,1,0),(119047,1,1,0),(119267,1,1,0),(119503,1,1,0),
     (119737,1,1,0),(119971,1,1,0),(120209,1,1,0),(120431,1,1,0),(120671,1,1,0),(120907,1,1,0),
     (121139,1,1,0),(121379,1,1,0),(121621,1,1,0),(121853,1,1,0),(122081,1,1,0),(122323,1,1,0),
     (122561,1,1,0),(122789,1,1,0),(123031,1,1,0),(123269,1,1,0),(123503,1,1,0),(123737,1,1,0),
     (123983,1,1,0),(124213,1,1,0),(124459,1,1,0),(124703,1,1,0),(124951,1,1,0),(125197,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover125197 (m k : ℕ) (hk : 8 ≤ k) (ha : 125197 ≤ m) (hb : m < 211349)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 211349 hk hb hm 125197
    [(125441,1,1,0),(125687,1,1,0),(125933,1,1,0),(126173,1,1,0),(126421,1,1,0),(126653,1,1,0),
     (126859,1,1,0),(127103,1,1,0),(127343,1,1,0),(127597,1,1,0),(127849,1,1,0),(128099,1,1,0),
     (128351,1,1,0),(128603,1,1,0),(128857,1,1,0),(129113,1,1,0),(129361,1,1,0),(129607,1,1,0),
     (129853,1,1,0),(130099,1,1,0),(130349,1,1,0),(130589,1,1,0),(130843,1,1,0),(131101,1,1,0),
     (131363,1,1,0),(131617,1,1,0),(131861,1,1,0),(132113,1,1,0),(132371,1,1,0),(132631,1,1,0),
     (132893,1,1,0),(133157,1,1,0),(133417,1,1,0),(133673,1,1,0),(133919,1,1,0),(134177,1,1,0),
     (134443,1,1,0),(134707,1,1,0),(134951,1,1,0),(135211,1,1,0),(135479,1,1,0),(135743,1,1,0),
     (136013,1,1,0),(136277,1,1,0),(136547,1,1,0),(136813,1,1,0),(137077,1,1,0),(137341,1,1,0),
     (137597,1,1,0),(137869,1,1,0),(138143,1,1,0),(138407,1,1,0),(138683,1,1,0),(138959,1,1,0),
     (139201,1,1,0),(139459,1,1,0),(139729,1,1,0),(139999,1,1,0),(140269,1,1,0),(140549,1,1,0),
     (140827,1,1,0),(141107,1,1,0),(141371,1,1,0),(141653,1,1,0),(141931,1,1,0),(142211,1,1,0),
     (142469,1,1,0),(142733,1,1,0),(142993,1,1,0),(143263,1,1,0),(143537,1,1,0),(143821,1,1,0),
     (144103,1,1,0),(144383,1,1,0),(144671,1,1,0),(144941,1,1,0),(145219,1,1,0),(145501,1,1,0),
     (145777,1,1,0),(146063,1,1,0),(146347,1,1,0),(146639,1,1,0),(146921,1,1,0),(147211,1,1,0),
     (147503,1,1,0),(147793,1,1,0),(148079,1,1,0),(148367,1,1,0),(148663,1,1,0),(148957,1,1,0),
     (149251,1,1,0),(149543,1,1,0),(149839,1,1,0),(150131,1,1,0),(150431,1,1,0),(150721,1,1,0),
     (151013,1,1,0),(151303,1,1,0),(151603,1,1,0),(151903,1,1,0),(152203,1,1,0),(152501,1,1,0),
     (152791,1,1,0),(153089,1,1,0),(153379,1,1,0),(153649,1,1,0),(153953,1,1,0),(154247,1,1,0),
     (154543,1,1,0),(154849,1,1,0),(155153,1,1,0),(155461,1,1,0),(155747,1,1,0),(156041,1,1,0),
     (156353,1,1,0),(156659,1,1,0),(156971,1,1,0),(157279,1,1,0),(157579,1,1,0),(157889,1,1,0),
     (158201,1,1,0),(158507,1,1,0),(158803,1,1,0),(159119,1,1,0),(159437,1,1,0),(159739,1,1,0),
     (160049,1,1,0),(160367,1,1,0),(160687,1,1,0),(160997,1,1,0),(161309,1,1,0),(161627,1,1,0),
     (161947,1,1,0),(162269,1,1,0),(162593,1,1,0),(162917,1,1,0),(163223,1,1,0),(163543,1,1,0),
     (163861,1,1,0),(164183,1,1,0),(164503,1,1,0),(164831,1,1,0),(165133,1,1,0),(165463,1,1,0),
     (165779,1,1,0),(166099,1,1,0),(166429,1,1,0),(166741,1,1,0),(167071,1,1,0),(167393,1,1,0),
     (167711,1,1,0),(168043,1,1,0),(168353,1,1,0),(168677,1,1,0),(169009,1,1,0),(169343,1,1,0),
     (169681,1,1,0),(170003,1,1,0),(170341,1,1,0),(170669,1,1,0),(171007,1,1,0),(171341,1,1,0),
     (171679,1,1,0),(172021,1,1,0),(172357,1,1,0),(172687,1,1,0),(173023,1,1,0),(173359,1,1,0),
     (173699,1,1,0),(174019,1,1,0),(174367,1,1,0),(174703,1,1,0),(175039,1,1,0),(175361,1,1,0),
     (175709,1,1,0),(176053,1,1,0),(176401,1,1,0),(176753,1,1,0),(177101,1,1,0),(177433,1,1,0),
     (177787,1,1,0),(178141,1,1,0),(178489,1,1,0),(178831,1,1,0),(179173,1,1,0),(179527,1,1,0),
     (179849,1,1,0),(180181,1,1,0),(180541,1,1,0),(180883,1,1,0),(181243,1,1,0),(181603,1,1,0),
     (181957,1,1,0),(182309,1,1,0),(182659,1,1,0),(183023,1,1,0),(183389,1,1,0),(183713,1,1,0),
     (184073,1,1,0),(184441,1,1,0),(184777,1,1,0),(185137,1,1,0),(185491,1,1,0),(185849,1,1,0),
     (186211,1,1,0),(186583,1,1,0),(186947,1,1,0),(187303,1,1,0),(187669,1,1,0),(188029,1,1,0),
     (188401,1,1,0),(188767,1,1,0),(189139,1,1,0),(189517,1,1,0),(189887,1,1,0),(190261,1,1,0),
     (190639,1,1,0),(190997,1,1,0),(191353,1,1,0),(191717,1,1,0),(192097,1,1,0),(192463,1,1,0),
     (192847,1,1,0),(193201,1,1,0),(193577,1,1,0),(193957,1,1,0),(194323,1,1,0),(194707,1,1,0),
     (195089,1,1,0),(195479,1,1,0),(195869,1,1,0),(196247,1,1,0),(196613,1,1,0),(197003,1,1,0),
     (197389,1,1,0),(197779,1,1,0),(198173,1,1,0),(198553,1,1,0),(198943,1,1,0),(199337,1,1,0),
     (199729,1,1,0),(200117,1,1,0),(200513,1,1,0),(200909,1,1,0),(201307,1,1,0),(201709,1,1,0),
     (202109,1,1,0),(202493,1,1,0),(202889,1,1,0),(203293,1,1,0),(203669,1,1,0),(204067,1,1,0),
     (204461,1,1,0),(204859,1,1,0),(205267,1,1,0),(205663,1,1,0),(206069,1,1,0),(206477,1,1,0),
     (206887,1,1,0),(207293,1,1,0),(207679,1,1,0),(208073,1,1,0),(208489,1,1,0),(208891,1,1,0),
     (209299,1,1,0),(209717,1,1,0),(210131,1,1,0),(210533,1,1,0),(210943,1,1,0),(211349,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover211349 (m k : ℕ) (hk : 8 ≤ k) (ha : 211349 ≤ m) (hb : m < 358931)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 358931 hk hb hm 211349
    [(211747,1,1,0),(212167,1,1,0),(212587,1,1,0),(212999,1,1,0),(213407,1,1,0),(213833,1,1,0),
     (214259,1,1,0),(214673,1,1,0),(215087,1,1,0),(215507,1,1,0),(215927,1,1,0),(216347,1,1,0),
     (216779,1,1,0),(217207,1,1,0),(217619,1,1,0),(218047,1,1,0),(218479,1,1,0),(218887,1,1,0),
     (219313,1,1,0),(219749,1,1,0),(220177,1,1,0),(220613,1,1,0),(221047,1,1,0),(221489,1,1,0),
     (221909,1,1,0),(222349,1,1,0),(222793,1,1,0),(223229,1,1,0),(223667,1,1,0),(224113,1,1,0),
     (224527,1,1,0),(224969,1,1,0),(225383,1,1,0),(225829,1,1,0),(226267,1,1,0),(226697,1,1,0),
     (227147,1,1,0),(227597,1,1,0),(228049,1,1,0),(228479,1,1,0),(228929,1,1,0),(229373,1,1,0),
     (229819,1,1,0),(230273,1,1,0),(230729,1,1,0),(231169,1,1,0),(231631,1,1,0),(232091,1,1,0),
     (232549,1,1,0),(232987,1,1,0),(233437,1,1,0),(233881,1,1,0),(234343,1,1,0),(234811,1,1,0),
     (235273,1,1,0),(235723,1,1,0),(236167,1,1,0),(236627,1,1,0),(237091,1,1,0),(237563,1,1,0),
     (238037,1,1,0),(238499,1,1,0),(238967,1,1,0),(239441,1,1,0),(239893,1,1,0),(240371,1,1,0),
     (240841,1,1,0),(241321,1,1,0),(241793,1,1,0),(242273,1,1,0),(242747,1,1,0),(243227,1,1,0),
     (243709,1,1,0),(244177,1,1,0),(244639,1,1,0),(245107,1,1,0),(245593,1,1,0),(246073,1,1,0),
     (246557,1,1,0),(247031,1,1,0),(247519,1,1,0),(247999,1,1,0),(248483,1,1,0),(248971,1,1,0),
     (249463,1,1,0),(249947,1,1,0),(250441,1,1,0),(250919,1,1,0),(251417,1,1,0),(251917,1,1,0),
     (252419,1,1,0),(252919,1,1,0),(253423,1,1,0),(253919,1,1,0),(254413,1,1,0),(254911,1,1,0),
     (255419,1,1,0),(255923,1,1,0),(256423,1,1,0),(256931,1,1,0),(257443,1,1,0),(257953,1,1,0),
     (258449,1,1,0),(258959,1,1,0),(259459,1,1,0),(259967,1,1,0),(260483,1,1,0),(260999,1,1,0),
     (261509,1,1,0),(262027,1,1,0),(262543,1,1,0),(263063,1,1,0),(263573,1,1,0),(264091,1,1,0),
     (264619,1,1,0),(265141,1,1,0),(265621,1,1,0),(266137,1,1,0),(266663,1,1,0),(267193,1,1,0),
     (267727,1,1,0),(268253,1,1,0),(268789,1,1,0),(269317,1,1,0),(269851,1,1,0),(270379,1,1,0),
     (270913,1,1,0),(271451,1,1,0),(271981,1,1,0),(272507,1,1,0),(273047,1,1,0),(273569,1,1,0),
     (274103,1,1,0),(274627,1,1,0),(275167,1,1,0),(275711,1,1,0),(276257,1,1,0),(276781,1,1,0),
     (277331,1,1,0),(277883,1,1,0),(278437,1,1,0),(278981,1,1,0),(279523,1,1,0),(280069,1,1,0),
     (280627,1,1,0),(281167,1,1,0),(281719,1,1,0),(282281,1,1,0),(282833,1,1,0),(283397,1,1,0),
     (283961,1,1,0),(284527,1,1,0),(285091,1,1,0),(285661,1,1,0),(286199,1,1,0),(286771,1,1,0),
     (287341,1,1,0),(287887,1,1,0),(288461,1,1,0),(289033,1,1,0),(289607,1,1,0),(290183,1,1,0),
     (290761,1,1,0),(291337,1,1,0),(291901,1,1,0),(292483,1,1,0),(293021,1,1,0),(293603,1,1,0),
     (294181,1,1,0),(294761,1,1,0),(295333,1,1,0),(295909,1,1,0),(296489,1,1,0),(297079,1,1,0),
     (297659,1,1,0),(298247,1,1,0),(298841,1,1,0),(299419,1,1,0),(300017,1,1,0),(300593,1,1,0),
     (301183,1,1,0),(301759,1,1,0),(302329,1,1,0),(302927,1,1,0),(303529,1,1,0),(304127,1,1,0),
     (304729,1,1,0),(305329,1,1,0),(305933,1,1,0),(306541,1,1,0),(307147,1,1,0),(307759,1,1,0),
     (308359,1,1,0),(308951,1,1,0),(309559,1,1,0),(310169,1,1,0),(310789,1,1,0),(311407,1,1,0),
     (312029,1,1,0),(312643,1,1,0),(313267,1,1,0),(313889,1,1,0),(314513,1,1,0),(315127,1,1,0),
     (315751,1,1,0),(316373,1,1,0),(317003,1,1,0),(317621,1,1,0),(318247,1,1,0),(318883,1,1,0),
     (319519,1,1,0),(320153,1,1,0),(320791,1,1,0),(321427,1,1,0),(322067,1,1,0),(322709,1,1,0),
     (323341,1,1,0),(323987,1,1,0),(324619,1,1,0),(325249,1,1,0),(325891,1,1,0),(326539,1,1,0),
     (327179,1,1,0),(327829,1,1,0),(328481,1,1,0),(329123,1,1,0),(329779,1,1,0),(330433,1,1,0),
     (331081,1,1,0),(331739,1,1,0),(332399,1,1,0),(333049,1,1,0),(333713,1,1,0),(334379,1,1,0),
     (335047,1,1,0),(335693,1,1,0),(336361,1,1,0),(337031,1,1,0),(337697,1,1,0),(338369,1,1,0),
     (339023,1,1,0),(339679,1,1,0),(340339,1,1,0),(341017,1,1,0),(341687,1,1,0),(342359,1,1,0),
     (343037,1,1,0),(343709,1,1,0),(344371,1,1,0),(345047,1,1,0),(345733,1,1,0),(346421,1,1,0),
     (347099,1,1,0),(347779,1,1,0),(348463,1,1,0),(349133,1,1,0),(349831,1,1,0),(350521,1,1,0),
     (351217,1,1,0),(351919,1,1,0),(352619,1,1,0),(353321,1,1,0),(354023,1,1,0),(354727,1,1,0),
     (355427,1,1,0),(356137,1,1,0),(356831,1,1,0),(357517,1,1,0),(358229,1,1,0),(358931,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover358931 (m k : ℕ) (hk : 8 ≤ k) (ha : 358931 ≤ m) (hb : m < 611603)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 611603 hk hb hm 358931
    [(359641,1,1,0),(360337,1,1,0),(361033,1,1,0),(361747,1,1,0),(362459,1,1,0),(363179,1,1,0),
     (363901,1,1,0),(364627,1,1,0),(365333,1,1,0),(366053,1,1,0),(366733,1,1,0),(367457,1,1,0),
     (368189,1,1,0),(368911,1,1,0),(369647,1,1,0),(370373,1,1,0),(371099,1,1,0),(371837,1,1,0),
     (372539,1,1,0),(373273,1,1,0),(374009,1,1,0),(374753,1,1,0),(375481,1,1,0),(376231,1,1,0),
     (376969,1,1,0),(377717,1,1,0),(378467,1,1,0),(379207,1,1,0),(379963,1,1,0),(380713,1,1,0),
     (381467,1,1,0),(382229,1,1,0),(382979,1,1,0),(383729,1,1,0),(384487,1,1,0),(385249,1,1,0),
     (386017,1,1,0),(386777,1,1,0),(387529,1,1,0),(388301,1,1,0),(389057,1,1,0),(389819,1,1,0),
     (390581,1,1,0),(391351,1,1,0),(392131,1,1,0),(392911,1,1,0),(393683,1,1,0),(394453,1,1,0),
     (395231,1,1,0),(396001,1,1,0),(396733,1,1,0),(397519,1,1,0),(398311,1,1,0),(399107,1,1,0),
     (399899,1,1,0),(400681,1,1,0),(401477,1,1,0),(402277,1,1,0),(403079,1,1,0),(403877,1,1,0),
     (404671,1,1,0),(405473,1,1,0),(406271,1,1,0),(407083,1,1,0),(407893,1,1,0),(408703,1,1,0),
     (409517,1,1,0),(410323,1,1,0),(411143,1,1,0),(411947,1,1,0),(412739,1,1,0),(413557,1,1,0),
     (414383,1,1,0),(415201,1,1,0),(416023,1,1,0),(416851,1,1,0),(417671,1,1,0),(418493,1,1,0),
     (419329,1,1,0),(420163,1,1,0),(420997,1,1,0),(421831,1,1,0),(422657,1,1,0),(423497,1,1,0),
     (424343,1,1,0),(425189,1,1,0),(426011,1,1,0),(426863,1,1,0),(427711,1,1,0),(428563,1,1,0),
     (429413,1,1,0),(430267,1,1,0),(431107,1,1,0),(431947,1,1,0),(432799,1,1,0),(433663,1,1,0),
     (434521,1,1,0),(435371,1,1,0),(436231,1,1,0),(437093,1,1,0),(437959,1,1,0),(438833,1,1,0),
     (439709,1,1,0),(440581,1,1,0),(441461,1,1,0),(442333,1,1,0),(443203,1,1,0),(444089,1,1,0),
     (444971,1,1,0),(445853,1,1,0),(446731,1,1,0),(447617,1,1,0),(448451,1,1,0),(449347,1,1,0),
     (450239,1,1,0),(451109,1,1,0),(452009,1,1,0),(452873,1,1,0),(453757,1,1,0),(454637,1,1,0),
     (455537,1,1,0),(456439,1,1,0),(457339,1,1,0),(458239,1,1,0),(459127,1,1,0),(460039,1,1,0),
     (460951,1,1,0),(461861,1,1,0),(462773,1,1,0),(463693,1,1,0),(464617,1,1,0),(465541,1,1,0),
     (466451,1,1,0),(467371,1,1,0),(468289,1,1,0),(469219,1,1,0),(470153,1,1,0),(471091,1,1,0),
     (472027,1,1,0),(472963,1,1,0),(473899,1,1,0),(474839,1,1,0),(475777,1,1,0),(476719,1,1,0),
     (477671,1,1,0),(478603,1,1,0),(479543,1,1,0),(480499,1,1,0),(481447,1,1,0),(482407,1,1,0),
     (483367,1,1,0),(484327,1,1,0),(485263,1,1,0),(486223,1,1,0),(487187,1,1,0),(488161,1,1,0),
     (489133,1,1,0),(490111,1,1,0),(491083,1,1,0),(492061,1,1,0),(493043,1,1,0),(494029,1,1,0),
     (495017,1,1,0),(496007,1,1,0),(496999,1,1,0),(497989,1,1,0),(498977,1,1,0),(499973,1,1,0),
     (500957,1,1,0),(501953,1,1,0),(502937,1,1,0),(503939,1,1,0),(504943,1,1,0),(505949,1,1,0),
     (506941,1,1,0),(507953,1,1,0),(508961,1,1,0),(509963,1,1,0),(510943,1,1,0),(511963,1,1,0),
     (512977,1,1,0),(514001,1,1,0),(514967,1,1,0),(515993,1,1,0),(517003,1,1,0),(518017,1,1,0),
     (519037,1,1,0),(520073,1,1,0),(521107,1,1,0),(522127,1,1,0),(523169,1,1,0),(524203,1,1,0),
     (525247,1,1,0),(526297,1,1,0),(527347,1,1,0),(528401,1,1,0),(529423,1,1,0),(530447,1,1,0),
     (531497,1,1,0),(532547,1,1,0),(533593,1,1,0),(534659,1,1,0),(535727,1,1,0),(536791,1,1,0),
     (537853,1,1,0),(538927,1,1,0),(539993,1,1,0),(541061,1,1,0),(542141,1,1,0),(543223,1,1,0),
     (544279,1,1,0),(545329,1,1,0),(546391,1,1,0),(547483,1,1,0),(548567,1,1,0),(549649,1,1,0),
     (550733,1,1,0),(551813,1,1,0),(552913,1,1,0),(554017,1,1,0),(555119,1,1,0),(556229,1,1,0),
     (557339,1,1,0),(558431,1,1,0),(559547,1,1,0),(560653,1,1,0),(561767,1,1,0),(562871,1,1,0),
     (563987,1,1,0),(565111,1,1,0),(566233,1,1,0),(567323,1,1,0),(568453,1,1,0),(569581,1,1,0),
     (570719,1,1,0),(571853,1,1,0),(572993,1,1,0),(574127,1,1,0),(575261,1,1,0),(576391,1,1,0),
     (577537,1,1,0),(578689,1,1,0),(579829,1,1,0),(580981,1,1,0),(582139,1,1,0),(583301,1,1,0),
     (584447,1,1,0),(585601,1,1,0),(586769,1,1,0),(587933,1,1,0),(589063,1,1,0),(590207,1,1,0),
     (591377,1,1,0),(592547,1,1,0),(593711,1,1,0),(594889,1,1,0),(596069,1,1,0),(597253,1,1,0),
     (598447,1,1,0),(599629,1,1,0),(600827,1,1,0),(601981,1,1,0),(603173,1,1,0),(604379,1,1,0),
     (605573,1,1,0),(606757,1,1,0),(607967,1,1,0),(609179,1,1,0),(610391,1,1,0),(611603,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover611603 (m k : ℕ) (hk : 8 ≤ k) (ha : 611603 ≤ m) (hb : m < 1044781)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 1044781 hk hb hm 611603
    [(612823,1,1,0),(614041,1,1,0),(615269,1,1,0),(616489,1,1,0),(617719,1,1,0),(618941,1,1,0),
     (620171,1,1,0),(621389,1,1,0),(622621,1,1,0),(623851,1,1,0),(625087,1,1,0),(626333,1,1,0),
     (627559,1,1,0),(628811,1,1,0),(630067,1,1,0),(631307,1,1,0),(632561,1,1,0),(633823,1,1,0),
     (635087,1,1,0),(636353,1,1,0),(637607,1,1,0),(638861,1,1,0),(640127,1,1,0),(641387,1,1,0),
     (642623,1,1,0),(643889,1,1,0),(645149,1,1,0),(646433,1,1,0),(647723,1,1,0),(649007,1,1,0),
     (650291,1,1,0),(651587,1,1,0),(652871,1,1,0),(654169,1,1,0),(655471,1,1,0),(656771,1,1,0),
     (658079,1,1,0),(659371,1,1,0),(660683,1,1,0),(662003,1,1,0),(663319,1,1,0),(664633,1,1,0),
     (665953,1,1,0),(667283,1,1,0),(668617,1,1,0),(669947,1,1,0),(671269,1,1,0),(672593,1,1,0),
     (673921,1,1,0),(675263,1,1,0),(676601,1,1,0),(677953,1,1,0),(679297,1,1,0),(680651,1,1,0),
     (682009,1,1,0),(683357,1,1,0),(684713,1,1,0),(686057,1,1,0),(687413,1,1,0),(688783,1,1,0),
     (690143,1,1,0),(691499,1,1,0),(692863,1,1,0),(694223,1,1,0),(695603,1,1,0),(696991,1,1,0),
     (698371,1,1,0),(699767,1,1,0),(701159,1,1,0),(702557,1,1,0),(703957,1,1,0),(705317,1,1,0),
     (706709,1,1,0),(708119,1,1,0),(709531,1,1,0),(710933,1,1,0),(712339,1,1,0),(713753,1,1,0),
     (715171,1,1,0),(716591,1,1,0),(718007,1,1,0),(719441,1,1,0),(720877,1,1,0),(722317,1,1,0),
     (723761,1,1,0),(725201,1,1,0),(726647,1,1,0),(728087,1,1,0),(729527,1,1,0),(730973,1,1,0),
     (732373,1,1,0),(733829,1,1,0),(735283,1,1,0),(736741,1,1,0),(738211,1,1,0),(739649,1,1,0),
     (741127,1,1,0),(742607,1,1,0),(744083,1,1,0),(745567,1,1,0),(747053,1,1,0),(748541,1,1,0),
     (750037,1,1,0),(751529,1,1,0),(753031,1,1,0),(754531,1,1,0),(756023,1,1,0),(757517,1,1,0),
     (759029,1,1,0),(760537,1,1,0),(762053,1,1,0),(763573,1,1,0),(765097,1,1,0),(766609,1,1,0),
     (768139,1,1,0),(769673,1,1,0),(771209,1,1,0),(772721,1,1,0),(774239,1,1,0),(775787,1,1,0),
     (777317,1,1,0),(778871,1,1,0),(780421,1,1,0),(781973,1,1,0),(783533,1,1,0),(785093,1,1,0),
     (786661,1,1,0),(788231,1,1,0),(789793,1,1,0),(791363,1,1,0),(792941,1,1,0),(794509,1,1,0),
     (796091,1,1,0),(797681,1,1,0),(799259,1,1,0),(800801,1,1,0),(802387,1,1,0),(803989,1,1,0),
     (805589,1,1,0),(807197,1,1,0),(808793,1,1,0),(810409,1,1,0),(812011,1,1,0),(813623,1,1,0),
     (815231,1,1,0),(816859,1,1,0),(818473,1,1,0),(820109,1,1,0),(821747,1,1,0),(823373,1,1,0),
     (825017,1,1,0),(826667,1,1,0),(828277,1,1,0),(829883,1,1,0),(831541,1,1,0),(833201,1,1,0),
     (834859,1,1,0),(836509,1,1,0),(838171,1,1,0),(839837,1,1,0),(841459,1,1,0),(843137,1,1,0),
     (844777,1,1,0),(846457,1,1,0),(848149,1,1,0),(849839,1,1,0),(851537,1,1,0),(853217,1,1,0),
     (854923,1,1,0),(856627,1,1,0),(858317,1,1,0),(860029,1,1,0),(861743,1,1,0),(863393,1,1,0),
     (865103,1,1,0),(866819,1,1,0),(868537,1,1,0),(870271,1,1,0),(871993,1,1,0),(873727,1,1,0),
     (875447,1,1,0),(877187,1,1,0),(878939,1,1,0),(880687,1,1,0),(882439,1,1,0),(884201,1,1,0),
     (885967,1,1,0),(887717,1,1,0),(889489,1,1,0),(891251,1,1,0),(893033,1,1,0),(894811,1,1,0),
     (896587,1,1,0),(898369,1,1,0),(900161,1,1,0),(901937,1,1,0),(903709,1,1,0),(905507,1,1,0),
     (907301,1,1,0),(909113,1,1,0),(910909,1,1,0),(912727,1,1,0),(914533,1,1,0),(916361,1,1,0),
     (918193,1,1,0),(920021,1,1,0),(921841,1,1,0),(923653,1,1,0),(925499,1,1,0),(927323,1,1,0),
     (929171,1,1,0),(931013,1,1,0),(932863,1,1,0),(934723,1,1,0),(936587,1,1,0),(938459,1,1,0),
     (940327,1,1,0),(942199,1,1,0),(944077,1,1,0),(945961,1,1,0),(947851,1,1,0),(949733,1,1,0),
     (951623,1,1,0),(953521,1,1,0),(955391,1,1,0),(957289,1,1,0),(959183,1,1,0),(961099,1,1,0),
     (963019,1,1,0),(964939,1,1,0),(966863,1,1,0),(968761,1,1,0),(970687,1,1,0),(972623,1,1,0),
     (974563,1,1,0),(976501,1,1,0),(978449,1,1,0),(980401,1,1,0),(982351,1,1,0),(984307,1,1,0),
     (986267,1,1,0),(988237,1,1,0),(990211,1,1,0),(992183,1,1,0),(994163,1,1,0),(996143,1,1,0),
     (998117,1,1,0),(1000099,1,1,0),(1002091,1,1,0),(1004089,1,1,0),(1006091,1,1,0),(1008101,1,1,0),
     (1010083,1,1,0),(1012103,1,1,0),(1014127,1,1,0),(1016153,1,1,0),(1018177,1,1,0),(1020163,1,1,0),
     (1022201,1,1,0),(1024207,1,1,0),(1026253,1,1,0),(1028303,1,1,0),(1030357,1,1,0),(1032407,1,1,0),
     (1034461,1,1,0),(1036513,1,1,0),(1038563,1,1,0),(1040629,1,1,0),(1042709,1,1,0),(1044781,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover1044781 (m k : ℕ) (hk : 8 ≤ k) (ha : 1044781 ≤ m) (hb : m < 1787293)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 1787293 hk hb hm 1044781
    [(1046867,1,1,0),(1048919,1,1,0),(1051009,1,1,0),(1053103,1,1,0),(1055191,1,1,0),(1057291,1,1,0),
     (1059349,1,1,0),(1061453,1,1,0),(1063561,1,1,0),(1065683,1,1,0),(1067797,1,1,0),(1069931,1,1,0),
     (1072039,1,1,0),(1074167,1,1,0),(1076303,1,1,0),(1078417,1,1,0),(1080559,1,1,0),(1082717,1,1,0),
     (1084871,1,1,0),(1087027,1,1,0),(1089197,1,1,0),(1091371,1,1,0),(1093553,1,1,0),(1095739,1,1,0),
     (1097923,1,1,0),(1100101,1,1,0),(1102301,1,1,0),(1104491,1,1,0),(1106689,1,1,0),(1108867,1,1,0),
     (1111081,1,1,0),(1113257,1,1,0),(1115467,1,1,0),(1117681,1,1,0),(1119913,1,1,0),(1122139,1,1,0),
     (1124377,1,1,0),(1126597,1,1,0),(1128823,1,1,0),(1131079,1,1,0),(1133333,1,1,0),(1135597,1,1,0),
     (1137863,1,1,0),(1140137,1,1,0),(1142389,1,1,0),(1144667,1,1,0),(1146953,1,1,0),(1149233,1,1,0),
     (1151519,1,1,0),(1153811,1,1,0),(1156109,1,1,0),(1158419,1,1,0),(1160717,1,1,0),(1163033,1,1,0),
     (1165357,1,1,0),(1167667,1,1,0),(1169939,1,1,0),(1172273,1,1,0),(1174603,1,1,0),(1176949,1,1,0),
     (1179293,1,1,0),(1181647,1,1,0),(1184003,1,1,0),(1186351,1,1,0),(1188721,1,1,0),(1191097,1,1,0),
     (1193473,1,1,0),(1195849,1,1,0),(1198229,1,1,0),(1200611,1,1,0),(1202987,1,1,0),(1205387,1,1,0),
     (1207769,1,1,0),(1210177,1,1,0),(1212569,1,1,0),(1214981,1,1,0),(1217407,1,1,0),(1219837,1,1,0),
     (1222271,1,1,0),(1224709,1,1,0),(1227157,1,1,0),(1229597,1,1,0),(1232003,1,1,0),(1234463,1,1,0),
     (1236901,1,1,0),(1239367,1,1,0),(1241827,1,1,0),(1244293,1,1,0),(1246781,1,1,0),(1249273,1,1,0),
     (1251743,1,1,0),(1254241,1,1,0),(1256747,1,1,0),(1259249,1,1,0),(1261763,1,1,0),(1264271,1,1,0),
     (1266799,1,1,0),(1269311,1,1,0),(1271849,1,1,0),(1274389,1,1,0),(1276927,1,1,0),(1279459,1,1,0),
     (1282009,1,1,0),(1284559,1,1,0),(1287109,1,1,0),(1289677,1,1,0),(1292251,1,1,0),(1294823,1,1,0),
     (1297411,1,1,0),(1299989,1,1,0),(1302577,1,1,0),(1305169,1,1,0),(1307771,1,1,0),(1310383,1,1,0),
     (1312967,1,1,0),(1315591,1,1,0),(1318211,1,1,0),(1320811,1,1,0),(1323437,1,1,0),(1326071,1,1,0),
     (1328711,1,1,0),(1331347,1,1,0),(1333999,1,1,0),(1336663,1,1,0),(1339333,1,1,0),(1342007,1,1,0),
     (1344671,1,1,0),(1347341,1,1,0),(1350029,1,1,0),(1352669,1,1,0),(1355371,1,1,0),(1358059,1,1,0),
     (1360769,1,1,0),(1363489,1,1,0),(1366213,1,1,0),(1368943,1,1,0),(1371661,1,1,0),(1374379,1,1,0),
     (1377127,1,1,0),(1379879,1,1,0),(1382629,1,1,0),(1385393,1,1,0),(1388161,1,1,0),(1390937,1,1,0),
     (1393697,1,1,0),(1396469,1,1,0),(1399261,1,1,0),(1402031,1,1,0),(1404833,1,1,0),(1407629,1,1,0),
     (1410421,1,1,0),(1413233,1,1,0),(1416053,1,1,0),(1418881,1,1,0),(1421711,1,1,0),(1424539,1,1,0),
     (1427383,1,1,0),(1430237,1,1,0),(1433071,1,1,0),(1435937,1,1,0),(1438793,1,1,0),(1441669,1,1,0),
     (1444543,1,1,0),(1447429,1,1,0),(1450307,1,1,0),(1453201,1,1,0),(1456099,1,1,0),(1458997,1,1,0),
     (1461913,1,1,0),(1464829,1,1,0),(1467751,1,1,0),(1470683,1,1,0),(1473613,1,1,0),(1476551,1,1,0),
     (1479497,1,1,0),(1482449,1,1,0),(1485413,1,1,0),(1488379,1,1,0),(1491299,1,1,0),(1494263,1,1,0),
     (1497233,1,1,0),(1500181,1,1,0),(1503181,1,1,0),(1506179,1,1,0),(1509187,1,1,0),(1512197,1,1,0),
     (1515197,1,1,0),(1518203,1,1,0),(1521229,1,1,0),(1524253,1,1,0),(1527299,1,1,0),(1530349,1,1,0),
     (1533407,1,1,0),(1536467,1,1,0),(1539521,1,1,0),(1542599,1,1,0),(1545667,1,1,0),(1548739,1,1,0),
     (1551793,1,1,0),(1554881,1,1,0),(1557973,1,1,0),(1561069,1,1,0),(1564183,1,1,0),(1567303,1,1,0),
     (1570433,1,1,0),(1573553,1,1,0),(1576693,1,1,0),(1579819,1,1,0),(1582967,1,1,0),(1586113,1,1,0),
     (1589281,1,1,0),(1592431,1,1,0),(1595611,1,1,0),(1598801,1,1,0),(1601969,1,1,0),(1605169,1,1,0),
     (1608379,1,1,0),(1611593,1,1,0),(1614803,1,1,0),(1618007,1,1,0),(1621241,1,1,0),(1624471,1,1,0),
     (1627693,1,1,0),(1630943,1,1,0),(1634203,1,1,0),(1637459,1,1,0),(1640729,1,1,0),(1644001,1,1,0),
     (1647253,1,1,0),(1650529,1,1,0),(1653791,1,1,0),(1657093,1,1,0),(1660387,1,1,0),(1663703,1,1,0),
     (1666999,1,1,0),(1670327,1,1,0),(1673663,1,1,0),(1677001,1,1,0),(1680323,1,1,0),(1683679,1,1,0),
     (1687039,1,1,0),(1690393,1,1,0),(1693763,1,1,0),(1697149,1,1,0),(1700533,1,1,0),(1703903,1,1,0),
     (1707301,1,1,0),(1710701,1,1,0),(1714117,1,1,0),(1717517,1,1,0),(1720951,1,1,0),(1724389,1,1,0),
     (1727827,1,1,0),(1731253,1,1,0),(1734713,1,1,0),(1738171,1,1,0),(1741613,1,1,0),(1745087,1,1,0),
     (1748563,1,1,0),(1752031,1,1,0),(1755527,1,1,0),(1759003,1,1,0),(1762517,1,1,0),(1766041,1,1,0),
     (1769563,1,1,0),(1773071,1,1,0),(1776617,1,1,0),(1780169,1,1,0),(1783729,1,1,0),(1787293,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover1787293 (m k : ℕ) (hk : 8 ≤ k) (ha : 1787293 ≤ m) (hb : m < 3061321)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 3061321 hk hb hm 1787293
    [(1790863,1,1,0),(1794439,1,1,0),(1798021,1,1,0),(1801601,1,1,0),(1805203,1,1,0),(1808813,1,1,0),
     (1812409,1,1,0),(1816027,1,1,0),(1819651,1,1,0),(1823287,1,1,0),(1826933,1,1,0),(1830583,1,1,0),
     (1834243,1,1,0),(1837903,1,1,0),(1841557,1,1,0),(1845229,1,1,0),(1848919,1,1,0),(1852601,1,1,0),
     (1856303,1,1,0),(1860013,1,1,0),(1863731,1,1,0),(1867429,1,1,0),(1871153,1,1,0),(1874893,1,1,0),
     (1878641,1,1,0),(1882369,1,1,0),(1886119,1,1,0),(1889831,1,1,0),(1893607,1,1,0),(1897367,1,1,0),
     (1901147,1,1,0),(1904941,1,1,0),(1908749,1,1,0),(1912553,1,1,0),(1916371,1,1,0),(1920203,1,1,0),
     (1924033,1,1,0),(1927879,1,1,0),(1931729,1,1,0),(1935589,1,1,0),(1939447,1,1,0),(1943323,1,1,0),
     (1947193,1,1,0),(1951051,1,1,0),(1954951,1,1,0),(1958837,1,1,0),(1962743,1,1,0),(1966667,1,1,0),
     (1970599,1,1,0),(1974503,1,1,0),(1978441,1,1,0),(1982381,1,1,0),(1986337,1,1,0),(1990279,1,1,0),
     (1994227,1,1,0),(1998209,1,1,0),(2002199,1,1,0),(2006201,1,1,0),(2010191,1,1,0),(2014193,1,1,0),
     (2018183,1,1,0),(2022217,1,1,0),(2026249,1,1,0),(2030299,1,1,0),(2034359,1,1,0),(2038427,1,1,0),
     (2042489,1,1,0),(2046553,1,1,0),(2050639,1,1,0),(2054729,1,1,0),(2058829,1,1,0),(2062943,1,1,0),
     (2067061,1,1,0),(2071193,1,1,0),(2075323,1,1,0),(2079463,1,1,0),(2083591,1,1,0),(2087741,1,1,0),
     (2091913,1,1,0),(2096089,1,1,0),(2100277,1,1,0),(2104441,1,1,0),(2108647,1,1,0),(2112863,1,1,0),
     (2117077,1,1,0),(2121289,1,1,0),(2125531,1,1,0),(2129779,1,1,0),(2134021,1,1,0),(2138263,1,1,0),
     (2142533,1,1,0),(2146817,1,1,0),(2151101,1,1,0),(2155397,1,1,0),(2159701,1,1,0),(2164013,1,1,0),
     (2168339,1,1,0),(2172673,1,1,0),(2177011,1,1,0),(2181359,1,1,0),(2185709,1,1,0),(2190079,1,1,0),
     (2194457,1,1,0),(2198843,1,1,0),(2203211,1,1,0),(2207617,1,1,0),(2212009,1,1,0),(2216413,1,1,0),
     (2220839,1,1,0),(2225269,1,1,0),(2229713,1,1,0),(2234161,1,1,0),(2238619,1,1,0),(2243089,1,1,0),
     (2247569,1,1,0),(2252017,1,1,0),(2256479,1,1,0),(2260967,1,1,0),(2265469,1,1,0),(2269991,1,1,0),
     (2274523,1,1,0),(2279063,1,1,0),(2283583,1,1,0),(2288123,1,1,0),(2292691,1,1,0),(2297257,1,1,0),
     (2301847,1,1,0),(2306449,1,1,0),(2311061,1,1,0),(2315683,1,1,0),(2320301,1,1,0),(2324941,1,1,0),
     (2329583,1,1,0),(2334229,1,1,0),(2338883,1,1,0),(2343553,1,1,0),(2348239,1,1,0),(2352913,1,1,0),
     (2357617,1,1,0),(2362331,1,1,0),(2367049,1,1,0),(2371771,1,1,0),(2376469,1,1,0),(2381221,1,1,0),
     (2385983,1,1,0),(2390753,1,1,0),(2395529,1,1,0),(2400311,1,1,0),(2405107,1,1,0),(2409907,1,1,0),
     (2414717,1,1,0),(2419523,1,1,0),(2424349,1,1,0),(2429183,1,1,0),(2434037,1,1,0),(2438903,1,1,0),
     (2443757,1,1,0),(2448637,1,1,0),(2453531,1,1,0),(2458433,1,1,0),(2463319,1,1,0),(2468239,1,1,0),
     (2473169,1,1,0),(2478101,1,1,0),(2483027,1,1,0),(2487983,1,1,0),(2492957,1,1,0),(2497939,1,1,0),
     (2502931,1,1,0),(2507927,1,1,0),(2512919,1,1,0),(2517941,1,1,0),(2522963,1,1,0),(2528003,1,1,0),
     (2533049,1,1,0),(2538113,1,1,0),(2543171,1,1,0),(2548243,1,1,0),(2553337,1,1,0),(2558429,1,1,0),
     (2563543,1,1,0),(2568659,1,1,0),(2573777,1,1,0),(2578907,1,1,0),(2584061,1,1,0),(2589229,1,1,0),
     (2594399,1,1,0),(2599577,1,1,0),(2604769,1,1,0),(2609963,1,1,0),(2615177,1,1,0),(2620403,1,1,0),
     (2625643,1,1,0),(2630891,1,1,0),(2636149,1,1,0),(2641421,1,1,0),(2646671,1,1,0),(2651959,1,1,0),
     (2657257,1,1,0),(2662567,1,1,0),(2667887,1,1,0),(2673217,1,1,0),(2678551,1,1,0),(2683903,1,1,0),
     (2689261,1,1,0),(2694631,1,1,0),(2699999,1,1,0),(2705383,1,1,0),(2710781,1,1,0),(2716201,1,1,0),
     (2721619,1,1,0),(2727059,1,1,0),(2732507,1,1,0),(2737961,1,1,0),(2743423,1,1,0),(2748859,1,1,0),
     (2754329,1,1,0),(2759821,1,1,0),(2765333,1,1,0),(2770849,1,1,0),(2776357,1,1,0),(2781901,1,1,0),
     (2787461,1,1,0),(2793023,1,1,0),(2798603,1,1,0),(2804189,1,1,0),(2809787,1,1,0),(2815403,1,1,0),
     (2821009,1,1,0),(2826643,1,1,0),(2832287,1,1,0),(2837951,1,1,0),(2843611,1,1,0),(2849291,1,1,0),
     (2854939,1,1,0),(2860643,1,1,0),(2866363,1,1,0),(2872081,1,1,0),(2877817,1,1,0),(2883563,1,1,0),
     (2889319,1,1,0),(2895091,1,1,0),(2900869,1,1,0),(2906663,1,1,0),(2912473,1,1,0),(2918297,1,1,0),
     (2924111,1,1,0),(2929951,1,1,0),(2935799,1,1,0),(2941669,1,1,0),(2947547,1,1,0),(2953439,1,1,0),
     (2959321,1,1,0),(2965223,1,1,0),(2971139,1,1,0),(2977069,1,1,0),(2983021,1,1,0),(2988961,1,1,0),
     (2994923,1,1,0),(3000887,1,1,0),(3006881,1,1,0),(3012883,1,1,0),(3018881,1,1,0),(3024907,1,1,0),
     (3030953,1,1,0),(3037009,1,1,0),(3043081,1,1,0),(3049157,1,1,0),(3055249,1,1,0),(3061321,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover3061321 (m k : ℕ) (hk : 8 ≤ k) (ha : 3061321 ≤ m) (hb : m < 5245831)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 5245831 hk hb hm 3061321
    [(3067439,1,1,0),(3073547,1,1,0),(3079649,1,1,0),(3085793,1,1,0),(3091961,1,1,0),(3098119,1,1,0),
     (3104293,1,1,0),(3110489,1,1,0),(3116699,1,1,0),(3122927,1,1,0),(3129169,1,1,0),(3135413,1,1,0),
     (3141673,1,1,0),(3147953,1,1,0),(3154241,1,1,0),(3160541,1,1,0),(3166859,1,1,0),(3173189,1,1,0),
     (3179489,1,1,0),(3185837,1,1,0),(3192187,1,1,0),(3198557,1,1,0),(3204953,1,1,0),(3211357,1,1,0),
     (3217771,1,1,0),(3224197,1,1,0),(3230599,1,1,0),(3237053,1,1,0),(3243523,1,1,0),(3249997,1,1,0),
     (3256483,1,1,0),(3262981,1,1,0),(3269503,1,1,0),(3276029,1,1,0),(3282571,1,1,0),(3289123,1,1,0),
     (3295679,1,1,0),(3302269,1,1,0),(3308867,1,1,0),(3315469,1,1,0),(3322091,1,1,0),(3328729,1,1,0),
     (3335369,1,1,0),(3342037,1,1,0),(3348707,1,1,0),(3355403,1,1,0),(3362113,1,1,0),(3368837,1,1,0),
     (3375569,1,1,0),(3382319,1,1,0),(3389081,1,1,0),(3395831,1,1,0),(3402613,1,1,0),(3409409,1,1,0),
     (3416227,1,1,0),(3423047,1,1,0),(3429893,1,1,0),(3436723,1,1,0),(3443591,1,1,0),(3450467,1,1,0),
     (3457361,1,1,0),(3464249,1,1,0),(3471133,1,1,0),(3478073,1,1,0),(3485011,1,1,0),(3491981,1,1,0),
     (3498959,1,1,0),(3505949,1,1,0),(3512923,1,1,0),(3519917,1,1,0),(3526949,1,1,0),(3533993,1,1,0),
     (3541051,1,1,0),(3548107,1,1,0),(3555191,1,1,0),(3562301,1,1,0),(3569411,1,1,0),(3576509,1,1,0),
     (3583661,1,1,0),(3590779,1,1,0),(3597949,1,1,0),(3605143,1,1,0),(3612341,1,1,0),(3619549,1,1,0),
     (3626773,1,1,0),(3634021,1,1,0),(3641263,1,1,0),(3648539,1,1,0),(3655831,1,1,0),(3663137,1,1,0),
     (3670463,1,1,0),(3677803,1,1,0),(3685153,1,1,0),(3692477,1,1,0),(3699853,1,1,0),(3707239,1,1,0),
     (3714647,1,1,0),(3722053,1,1,0),(3729493,1,1,0),(3736951,1,1,0),(3744409,1,1,0),(3751871,1,1,0),
     (3759367,1,1,0),(3766853,1,1,0),(3774373,1,1,0),(3781909,1,1,0),(3789463,1,1,0),(3797041,1,1,0),
     (3804629,1,1,0),(3812219,1,1,0),(3819833,1,1,0),(3827441,1,1,0),(3835079,1,1,0),(3842749,1,1,0),
     (3850421,1,1,0),(3858103,1,1,0),(3865819,1,1,0),(3873517,1,1,0),(3881249,1,1,0),(3889009,1,1,0),
     (3896777,1,1,0),(3904547,1,1,0),(3912319,1,1,0),(3920141,1,1,0),(3927971,1,1,0),(3935821,1,1,0),
     (3943691,1,1,0),(3951559,1,1,0),(3959441,1,1,0),(3967357,1,1,0),(3975289,1,1,0),(3983227,1,1,0),
     (3991189,1,1,0),(3999161,1,1,0),(4007149,1,1,0),(4015159,1,1,0),(4023181,1,1,0),(4031221,1,1,0),
     (4039271,1,1,0),(4047349,1,1,0),(4055431,1,1,0),(4063537,1,1,0),(4071659,1,1,0),(4079783,1,1,0),
     (4087931,1,1,0),(4096073,1,1,0),(4104251,1,1,0),(4112447,1,1,0),(4120661,1,1,0),(4128899,1,1,0),
     (4137149,1,1,0),(4145423,1,1,0),(4153711,1,1,0),(4162009,1,1,0),(4170301,1,1,0),(4178641,1,1,0),
     (4186997,1,1,0),(4195357,1,1,0),(4203707,1,1,0),(4212113,1,1,0),(4220537,1,1,0),(4228951,1,1,0),
     (4237397,1,1,0),(4245851,1,1,0),(4254319,1,1,0),(4262813,1,1,0),(4271327,1,1,0),(4279853,1,1,0),
     (4288397,1,1,0),(4296973,1,1,0),(4305527,1,1,0),(4314119,1,1,0),(4322741,1,1,0),(4331381,1,1,0),
     (4340009,1,1,0),(4348681,1,1,0),(4357369,1,1,0),(4366079,1,1,0),(4374809,1,1,0),(4383551,1,1,0),
     (4392317,1,1,0),(4401083,1,1,0),(4409849,1,1,0),(4418633,1,1,0),(4427443,1,1,0),(4436297,1,1,0),
     (4445167,1,1,0),(4454041,1,1,0),(4462949,1,1,0),(4471853,1,1,0),(4480793,1,1,0),(4489747,1,1,0),
     (4498717,1,1,0),(4507691,1,1,0),(4516693,1,1,0),(4525693,1,1,0),(4534741,1,1,0),(4543801,1,1,0),
     (4552879,1,1,0),(4561979,1,1,0),(4571101,1,1,0),(4580227,1,1,0),(4589359,1,1,0),(4598533,1,1,0),
     (4607719,1,1,0),(4616933,1,1,0),(4626157,1,1,0),(4635403,1,1,0),(4644671,1,1,0),(4653953,1,1,0),
     (4663259,1,1,0),(4672579,1,1,0),(4681921,1,1,0),(4691237,1,1,0),(4700603,1,1,0),(4709987,1,1,0),
     (4719401,1,1,0),(4728799,1,1,0),(4738249,1,1,0),(4747703,1,1,0),(4757197,1,1,0),(4766711,1,1,0),
     (4776223,1,1,0),(4785773,1,1,0),(4795337,1,1,0),(4804889,1,1,0),(4814489,1,1,0),(4824109,1,1,0),
     (4833743,1,1,0),(4843403,1,1,0),(4853089,1,1,0),(4862791,1,1,0),(4872509,1,1,0),(4882217,1,1,0),
     (4891979,1,1,0),(4901749,1,1,0),(4911551,1,1,0),(4921373,1,1,0),(4931209,1,1,0),(4941071,1,1,0),
     (4950941,1,1,0),(4960831,1,1,0),(4970743,1,1,0),(4980683,1,1,0),(4990637,1,1,0),(5000581,1,1,0),
     (5010581,1,1,0),(5020591,1,1,0),(5030621,1,1,0),(5040667,1,1,0),(5050723,1,1,0),(5060813,1,1,0),
     (5070899,1,1,0),(5081033,1,1,0),(5091193,1,1,0),(5101373,1,1,0),(5111567,1,1,0),(5121763,1,1,0),
     (5131993,1,1,0),(5142229,1,1,0),(5152507,1,1,0),(5162803,1,1,0),(5173097,1,1,0),(5183411,1,1,0),
     (5193767,1,1,0),(5204131,1,1,0),(5214527,1,1,0),(5224939,1,1,0),(5235383,1,1,0),(5245831,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover5245831 (m k : ℕ) (hk : 8 ≤ k) (ha : 5245831 ≤ m) (hb : m < 8992553)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 8992553 hk hb hm 5245831
    [(5256319,1,1,0),(5266831,1,1,0),(5277343,1,1,0),(5287897,1,1,0),(5298467,1,1,0),(5309053,1,1,0),
     (5319661,1,1,0),(5330293,1,1,0),(5340949,1,1,0),(5351611,1,1,0),(5362309,1,1,0),(5373031,1,1,0),
     (5383757,1,1,0),(5394503,1,1,0),(5405287,1,1,0),(5416087,1,1,0),(5426917,1,1,0),(5437753,1,1,0),
     (5448617,1,1,0),(5459513,1,1,0),(5470427,1,1,0),(5481353,1,1,0),(5492299,1,1,0),(5503273,1,1,0),
     (5514253,1,1,0),(5525279,1,1,0),(5536319,1,1,0),(5547391,1,1,0),(5558467,1,1,0),(5569583,1,1,0),
     (5580721,1,1,0),(5591881,1,1,0),(5603063,1,1,0),(5614247,1,1,0),(5625461,1,1,0),(5636693,1,1,0),
     (5647963,1,1,0),(5659237,1,1,0),(5670547,1,1,0),(5681869,1,1,0),(5693231,1,1,0),(5704613,1,1,0),
     (5716021,1,1,0),(5727443,1,1,0),(5738867,1,1,0),(5750333,1,1,0),(5761813,1,1,0),(5773331,1,1,0),
     (5784871,1,1,0),(5796431,1,1,0),(5808017,1,1,0),(5819563,1,1,0),(5831197,1,1,0),(5842841,1,1,0),
     (5854523,1,1,0),(5866213,1,1,0),(5877929,1,1,0),(5889683,1,1,0),(5901437,1,1,0),(5913233,1,1,0),
     (5925043,1,1,0),(5936891,1,1,0),(5948753,1,1,0),(5960639,1,1,0),(5972557,1,1,0),(5984501,1,1,0),
     (5996437,1,1,0),(6008399,1,1,0),(6020401,1,1,0),(6032437,1,1,0),(6044497,1,1,0),(6056581,1,1,0),
     (6068693,1,1,0),(6080797,1,1,0),(6092951,1,1,0),(6105101,1,1,0),(6117311,1,1,0),(6129511,1,1,0),
     (6141763,1,1,0),(6154033,1,1,0),(6166339,1,1,0),(6178663,1,1,0),(6190999,1,1,0),(6203377,1,1,0),
     (6215771,1,1,0),(6228139,1,1,0),(6240589,1,1,0),(6253069,1,1,0),(6265561,1,1,0),(6278087,1,1,0),
     (6290633,1,1,0),(6303211,1,1,0),(6315791,1,1,0),(6328411,1,1,0),(6341063,1,1,0),(6353741,1,1,0),
     (6366433,1,1,0),(6379151,1,1,0),(6391901,1,1,0),(6404683,1,1,0),(6417487,1,1,0),(6430321,1,1,0),
     (6443167,1,1,0),(6456041,1,1,0),(6468907,1,1,0),(6481843,1,1,0),(6494783,1,1,0),(6507763,1,1,0),
     (6520777,1,1,0),(6533809,1,1,0),(6546857,1,1,0),(6559939,1,1,0),(6573041,1,1,0),(6586187,1,1,0),
     (6599347,1,1,0),(6612539,1,1,0),(6625747,1,1,0),(6638977,1,1,0),(6652249,1,1,0),(6665539,1,1,0),
     (6678853,1,1,0),(6692209,1,1,0),(6705593,1,1,0),(6719003,1,1,0),(6732373,1,1,0),(6745829,1,1,0),
     (6759317,1,1,0),(6772819,1,1,0),(6786359,1,1,0),(6799921,1,1,0),(6813511,1,1,0),(6827131,1,1,0),
     (6840761,1,1,0),(6854429,1,1,0),(6868133,1,1,0),(6881869,1,1,0),(6895619,1,1,0),(6909391,1,1,0),
     (6923209,1,1,0),(6937039,1,1,0),(6950893,1,1,0),(6964787,1,1,0),(6978709,1,1,0),(6992653,1,1,0),
     (7006633,1,1,0),(7020641,1,1,0),(7034681,1,1,0),(7048747,1,1,0),(7062827,1,1,0),(7076941,1,1,0),
     (7091083,1,1,0),(7105253,1,1,0),(7119449,1,1,0),(7133663,1,1,0),(7147927,1,1,0),(7162171,1,1,0),
     (7176479,1,1,0),(7190803,1,1,0),(7205183,1,1,0),(7219561,1,1,0),(7233991,1,1,0),(7248457,1,1,0),
     (7262953,1,1,0),(7277471,1,1,0),(7292023,1,1,0),(7306589,1,1,0),(7321201,1,1,0),(7335833,1,1,0),
     (7350493,1,1,0),(7365181,1,1,0),(7379873,1,1,0),(7394627,1,1,0),(7409407,1,1,0),(7424201,1,1,0),
     (7439023,1,1,0),(7453891,1,1,0),(7468793,1,1,0),(7483691,1,1,0),(7498643,1,1,0),(7513637,1,1,0),
     (7528663,1,1,0),(7543717,1,1,0),(7558769,1,1,0),(7573883,1,1,0),(7589009,1,1,0),(7604173,1,1,0),
     (7619377,1,1,0),(7634603,1,1,0),(7649867,1,1,0),(7665149,1,1,0),(7680479,1,1,0),(7695833,1,1,0),
     (7711211,1,1,0),(7726633,1,1,0),(7742069,1,1,0),(7757551,1,1,0),(7773053,1,1,0),(7788593,1,1,0),
     (7804163,1,1,0),(7819753,1,1,0),(7835383,1,1,0),(7851043,1,1,0),(7866739,1,1,0),(7882471,1,1,0),
     (7898221,1,1,0),(7913989,1,1,0),(7929799,1,1,0),(7945633,1,1,0),(7961521,1,1,0),(7977443,1,1,0),
     (7993367,1,1,0),(8009347,1,1,0),(8025361,1,1,0),(8041403,1,1,0),(8057471,1,1,0),(8073577,1,1,0),
     (8089693,1,1,0),(8105869,1,1,0),(8122067,1,1,0),(8138279,1,1,0),(8154529,1,1,0),(8170831,1,1,0),
     (8187163,1,1,0),(8203511,1,1,0),(8219917,1,1,0),(8236343,1,1,0),(8252809,1,1,0),(8269309,1,1,0),
     (8285839,1,1,0),(8302403,1,1,0),(8318993,1,1,0),(8335609,1,1,0),(8352257,1,1,0),(8368957,1,1,0),
     (8385691,1,1,0),(8402453,1,1,0),(8419249,1,1,0),(8436083,1,1,0),(8452943,1,1,0),(8469847,1,1,0),
     (8486783,1,1,0),(8503751,1,1,0),(8520749,1,1,0),(8537759,1,1,0),(8554829,1,1,0),(8571929,1,1,0),
     (8589041,1,1,0),(8606219,1,1,0),(8623429,1,1,0),(8640601,1,1,0),(8657881,1,1,0),(8675189,1,1,0),
     (8692499,1,1,0),(8709871,1,1,0),(8727287,1,1,0),(8744737,1,1,0),(8762219,1,1,0),(8779723,1,1,0),
     (8797207,1,1,0),(8814797,1,1,0),(8832407,1,1,0),(8850031,1,1,0),(8867731,1,1,0),(8885449,1,1,0),
     (8903207,1,1,0),(8920999,1,1,0),(8938823,1,1,0),(8956699,1,1,0),(8974607,1,1,0),(8992553,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover8992553 (m k : ℕ) (hk : 8 ≤ k) (ha : 8992553 ≤ m) (hb : m < 15418369)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 15418369 hk hb hm 8992553
    [(9010531,1,1,0),(9028543,1,1,0),(9046589,1,1,0),(9064673,1,1,0),(9082793,1,1,0),(9100951,1,1,0),
     (9119147,1,1,0),(9137353,1,1,0),(9155623,1,1,0),(9173917,1,1,0),(9192247,1,1,0),(9210613,1,1,0),
     (9229027,1,1,0),(9247477,1,1,0),(9265967,1,1,0),(9284477,1,1,0),(9303031,1,1,0),(9321629,1,1,0),
     (9340213,1,1,0),(9358883,1,1,0),(9377567,1,1,0),(9396311,1,1,0),(9415033,1,1,0),(9433859,1,1,0),
     (9452719,1,1,0),(9471619,1,1,0),(9490553,1,1,0),(9509531,1,1,0),(9528527,1,1,0),(9547561,1,1,0),
     (9566651,1,1,0),(9585769,1,1,0),(9604939,1,1,0),(9624103,1,1,0),(9643351,1,1,0),(9662633,1,1,0),
     (9681941,1,1,0),(9701291,1,1,0),(9720673,1,1,0),(9740113,1,1,0),(9759593,1,1,0),(9779101,1,1,0),
     (9798643,1,1,0),(9818219,1,1,0),(9837851,1,1,0),(9857513,1,1,0),(9877223,1,1,0),(9896951,1,1,0),
     (9916741,1,1,0),(9936571,1,1,0),(9956423,1,1,0),(9976333,1,1,0),(9996263,1,1,0),(10016243,1,1,0),
     (10036261,1,1,0),(10056329,1,1,0),(10076431,1,1,0),(10096579,1,1,0),(10116767,1,1,0),(10136993,1,1,0),
     (10157239,1,1,0),(10177549,1,1,0),(10197899,1,1,0),(10218283,1,1,0),(10238717,1,1,0),(10259191,1,1,0),
     (10279697,1,1,0),(10300253,1,1,0),(10320847,1,1,0),(10341481,1,1,0),(10362161,1,1,0),(10382857,1,1,0),
     (10403597,1,1,0),(10424399,1,1,0),(10445219,1,1,0),(10466107,1,1,0),(10487039,1,1,0),(10508009,1,1,0),
     (10529003,1,1,0),(10550027,1,1,0),(10571123,1,1,0),(10592201,1,1,0),(10613363,1,1,0),(10634587,1,1,0),
     (10655851,1,1,0),(10677143,1,1,0),(10698497,1,1,0),(10719889,1,1,0),(10741319,1,1,0),(10762793,1,1,0),
     (10784303,1,1,0),(10805849,1,1,0),(10827449,1,1,0),(10849087,1,1,0),(10870757,1,1,0),(10892449,1,1,0),
     (10914229,1,1,0),(10936033,1,1,0),(10957901,1,1,0),(10979803,1,1,0),(11001761,1,1,0),(11023757,1,1,0),
     (11045761,1,1,0),(11067817,1,1,0),(11089951,1,1,0),(11112113,1,1,0),(11134327,1,1,0),(11156549,1,1,0),
     (11178857,1,1,0),(11201189,1,1,0),(11223577,1,1,0),(11246009,1,1,0),(11268497,1,1,0),(11291029,1,1,0),
     (11313611,1,1,0),(11336233,1,1,0),(11358887,1,1,0),(11381597,1,1,0),(11404357,1,1,0),(11427161,1,1,0),
     (11450011,1,1,0),(11472889,1,1,0),(11495833,1,1,0),(11518817,1,1,0),(11541853,1,1,0),(11564921,1,1,0),
     (11588041,1,1,0),(11611217,1,1,0),(11634433,1,1,0),(11657693,1,1,0),(11680969,1,1,0),(11704283,1,1,0),
     (11727689,1,1,0),(11751143,1,1,0),(11774627,1,1,0),(11798167,1,1,0),(11821753,1,1,0),(11845367,1,1,0),
     (11869057,1,1,0),(11892791,1,1,0),(11916563,1,1,0),(11940377,1,1,0),(11964193,1,1,0),(11988121,1,1,0),
     (12012089,1,1,0),(12036113,1,1,0),(12060163,1,1,0),(12084277,1,1,0),(12108401,1,1,0),(12132613,1,1,0),
     (12156847,1,1,0),(12181157,1,1,0),(12205511,1,1,0),(12229913,1,1,0),(12254371,1,1,0),(12278869,1,1,0),
     (12303419,1,1,0),(12328007,1,1,0),(12352649,1,1,0),(12377347,1,1,0),(12402097,1,1,0),(12426901,1,1,0),
     (12451727,1,1,0),(12476591,1,1,0),(12501527,1,1,0),(12526517,1,1,0),(12551569,1,1,0),(12576671,1,1,0),
     (12601819,1,1,0),(12627011,1,1,0),(12652253,1,1,0),(12677557,1,1,0),(12702883,1,1,0),(12728281,1,1,0),
     (12753737,1,1,0),(12779233,1,1,0),(12804787,1,1,0),(12830369,1,1,0),(12856021,1,1,0),(12881719,1,1,0),
     (12907457,1,1,0),(12933269,1,1,0),(12959131,1,1,0),(12985043,1,1,0),(13011007,1,1,0),(13037027,1,1,0),
     (13063097,1,1,0),(13089221,1,1,0),(13115371,1,1,0),(13141591,1,1,0),(13167871,1,1,0),(13194199,1,1,0),
     (13220587,1,1,0),(13247023,1,1,0),(13273511,1,1,0),(13300051,1,1,0),(13326613,1,1,0),(13353259,1,1,0),
     (13379963,1,1,0),(13406711,1,1,0),(13433507,1,1,0),(13460353,1,1,0),(13487267,1,1,0),(13514227,1,1,0),
     (13541249,1,1,0),(13568323,1,1,0),(13595459,1,1,0),(13622633,1,1,0),(13649863,1,1,0),(13677151,1,1,0),
     (13704497,1,1,0),(13731901,1,1,0),(13759357,1,1,0),(13786873,1,1,0),(13814443,1,1,0),(13842071,1,1,0),
     (13869749,1,1,0),(13897487,1,1,0),(13925279,1,1,0),(13953103,1,1,0),(13980991,1,1,0),(14008933,1,1,0),
     (14036947,1,1,0),(14065013,1,1,0),(14093129,1,1,0),(14121307,1,1,0),(14149543,1,1,0),(14177837,1,1,0),
     (14206183,1,1,0),(14234569,1,1,0),(14263037,1,1,0),(14291561,1,1,0),(14320133,1,1,0),(14348773,1,1,0),
     (14377453,1,1,0),(14406193,1,1,0),(14434997,1,1,0),(14463853,1,1,0),(14492771,1,1,0),(14521751,1,1,0),
     (14550791,1,1,0),(14579869,1,1,0),(14609027,1,1,0),(14638237,1,1,0),(14667469,1,1,0),(14696753,1,1,0),
     (14726137,1,1,0),(14755583,1,1,0),(14785079,1,1,0),(14814649,1,1,0),(14844251,1,1,0),(14873927,1,1,0),
     (14903659,1,1,0),(14933453,1,1,0),(14963309,1,1,0),(14993233,1,1,0),(15023219,1,1,0),(15053251,1,1,0),
     (15083303,1,1,0),(15113467,1,1,0),(15143669,1,1,0),(15173947,1,1,0),(15204289,1,1,0),(15234697,1,1,0),
     (15265163,1,1,0),(15295681,1,1,0),(15326261,1,1,0),(15356911,1,1,0),(15387611,1,1,0),(15418369,1,1,0)] ha
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
private lemma cover15418369 (m k : ℕ) (hk : 8 ≤ k) (ha : 15418369 ≤ m) (hb : m < 25000000)
    (hm : m ≤ 500*k) : Escape m k := by
  apply climb m k 25000000 hk hb hm 15418369
    [(15449201,1,1,0),(15480053,1,1,0),(15510977,1,1,0),(15541987,1,1,0),(15573053,1,1,0),(15604177,1,1,0),
     (15635383,1,1,0),(15666631,1,1,0),(15697963,1,1,0),(15729353,1,1,0),(15760807,1,1,0),(15792311,1,1,0),
     (15823891,1,1,0),(15855491,1,1,0),(15887177,1,1,0),(15918911,1,1,0),(15950731,1,1,0),(15982609,1,1,0),
     (16014539,1,1,0),(16046543,1,1,0),(16078627,1,1,0),(16110769,1,1,0),(16142963,1,1,0),(16175227,1,1,0),
     (16207577,1,1,0),(16239991,1,1,0),(16272461,1,1,0),(16305001,1,1,0),(16337599,1,1,0),(16370261,1,1,0),
     (16402949,1,1,0),(16435751,1,1,0),(16468601,1,1,0),(16501531,1,1,0),(16534519,1,1,0),(16567583,1,1,0),
     (16600697,1,1,0),(16633867,1,1,0),(16667117,1,1,0),(16700441,1,1,0),(16733791,1,1,0),(16767251,1,1,0),
     (16800779,1,1,0),(16834379,1,1,0),(16868023,1,1,0),(16901747,1,1,0),(16935547,1,1,0),(16969411,1,1,0),
     (17003341,1,1,0),(17037347,1,1,0),(17071391,1,1,0),(17105531,1,1,0),(17139721,1,1,0),(17173999,1,1,0),
     (17208337,1,1,0),(17242741,1,1,0),(17277217,1,1,0),(17311759,1,1,0),(17346361,1,1,0),(17381051,1,1,0),
     (17415809,1,1,0),(17450633,1,1,0),(17485513,1,1,0),(17520473,1,1,0),(17555491,1,1,0),(17590571,1,1,0),
     (17625737,1,1,0),(17660983,1,1,0),(17696291,1,1,0),(17731669,1,1,0),(17767129,1,1,0),(17802641,1,1,0),
     (17838221,1,1,0),(17873893,1,1,0),(17909621,1,1,0),(17945423,1,1,0),(17981311,1,1,0),(18017269,1,1,0),
     (18053293,1,1,0),(18089371,1,1,0),(18125543,1,1,0),(18161791,1,1,0),(18198091,1,1,0),(18234473,1,1,0),
     (18270893,1,1,0),(18307433,1,1,0),(18344023,1,1,0),(18380707,1,1,0),(18417439,1,1,0),(18454253,1,1,0),
     (18491147,1,1,0),(18528119,1,1,0),(18565171,1,1,0),(18602299,1,1,0),(18639503,1,1,0),(18676769,1,1,0),
     (18714103,1,1,0),(18751441,1,1,0),(18788941,1,1,0),(18826513,1,1,0),(18864137,1,1,0),(18901829,1,1,0),
     (18939629,1,1,0),(18977473,1,1,0),(19015427,1,1,0),(19053451,1,1,0),(19091543,1,1,0),(19129717,1,1,0),
     (19167971,1,1,0),(19206263,1,1,0),(19244669,1,1,0),(19283107,1,1,0),(19321669,1,1,0),(19360301,1,1,0),
     (19399013,1,1,0),(19437809,1,1,0),(19476683,1,1,0),(19515619,1,1,0),(19554649,1,1,0),(19593737,1,1,0),
     (19632923,1,1,0),(19672181,1,1,0),(19711519,1,1,0),(19750921,1,1,0),(19790417,1,1,0),(19829993,1,1,0),
     (19869623,1,1,0),(19909361,1,1,0),(19949173,1,1,0),(19989071,1,1,0),(20029049,1,1,0),(20069107,1,1,0),
     (20109233,1,1,0),(20149447,1,1,0),(20189737,1,1,0),(20230109,1,1,0),(20270563,1,1,0),(20311103,1,1,0),
     (20351713,1,1,0),(20392403,1,1,0),(20433181,1,1,0),(20474023,1,1,0),(20514947,1,1,0),(20555971,1,1,0),
     (20597069,1,1,0),(20638249,1,1,0),(20679509,1,1,0),(20720789,1,1,0),(20762207,1,1,0),(20803729,1,1,0),
     (20845333,1,1,0),(20887021,1,1,0),(20928793,1,1,0),(20970643,1,1,0),(21012583,1,1,0),(21054601,1,1,0),
     (21096683,1,1,0),(21138853,1,1,0),(21181117,1,1,0),(21223453,1,1,0),(21265897,1,1,0),(21308393,1,1,0),
     (21351007,1,1,0),(21393709,1,1,0),(21436453,1,1,0),(21479303,1,1,0),(21522257,1,1,0),(21565289,1,1,0),
     (21608417,1,1,0),(21651607,1,1,0),(21694891,1,1,0),(21738259,1,1,0),(21781723,1,1,0),(21825283,1,1,0),
     (21868933,1,1,0),(21912623,1,1,0),(21956423,1,1,0),(22000327,1,1,0),(22044311,1,1,0),(22088387,1,1,0),
     (22132529,1,1,0),(22176773,1,1,0),(22221109,1,1,0),(22265543,1,1,0),(22310059,1,1,0),(22354669,1,1,0),
     (22399369,1,1,0),(22444153,1,1,0),(22489039,1,1,0),(22534013,1,1,0),(22579079,1,1,0),(22624211,1,1,0),
     (22669459,1,1,0),(22714789,1,1,0),(22760183,1,1,0),(22805701,1,1,0),(22851293,1,1,0),(22896989,1,1,0),
     (22942769,1,1,0),(22988653,1,1,0),(23034629,1,1,0),(23080697,1,1,0),(23126849,1,1,0),(23173093,1,1,0),
     (23219437,1,1,0),(23265871,1,1,0),(23312351,1,1,0),(23358967,1,1,0),(23405677,1,1,0),(23452477,1,1,0),
     (23499361,1,1,0),(23546351,1,1,0),(23593441,1,1,0),(23640613,1,1,0),(23687891,1,1,0),(23735263,1,1,0),
     (23782729,1,1,0),(23830283,1,1,0),(23877941,1,1,0),(23925689,1,1,0),(23973539,1,1,0),(24021469,1,1,0),
     (24069481,1,1,0),(24117601,1,1,0),(24165829,1,1,0),(24214123,1,1,0),(24262549,1,1,0),(24311059,1,1,0),
     (24359669,1,1,0),(24408383,1,1,0),(24457193,1,1,0),(24506101,1,1,0),(24555077,1,1,0),(24604133,1,1,0),
     (24653329,1,1,0),(24702619,1,1,0),(24752009,1,1,0),(24801463,1,1,0),(24851051,1,1,0),(24900727,1,1,0),
     (24950507,1,1,0),(25000373,1,1,0)] ha
  decide +kernel

private lemma small_range (m k : ℕ) (hk : 8 ≤ k) (h : 16 ≤ m)
    (hm : m ≤ 500*k) (hb : k < 50000) : Escape m k := by
  by_cases h1691 : m < 1691
  · exact cover16 m k hk (by omega) h1691 hm
  by_cases h3421 : m < 3421
  · exact cover1691 m k hk (by omega) h3421 hm
  by_cases h5237 : m < 5237
  · exact cover3421 m k hk (by omega) h5237 hm
  by_cases h7841 : m < 7841
  · exact cover5237 m k hk (by omega) h7841 hm
  by_cases h11719 : m < 11719
  · exact cover7841 m k hk (by omega) h11719 hm
  by_cases h17989 : m < 17989
  · exact cover11719 m k hk (by omega) h17989 hm
  by_cases h28229 : m < 28229
  · exact cover17989 m k hk (by omega) h28229 hm
  by_cases h45439 : m < 45439
  · exact cover28229 m k hk (by omega) h45439 hm
  by_cases h74873 : m < 74873
  · exact cover45439 m k hk (by omega) h74873 hm
  by_cases h125197 : m < 125197
  · exact cover74873 m k hk (by omega) h125197 hm
  by_cases h211349 : m < 211349
  · exact cover125197 m k hk (by omega) h211349 hm
  by_cases h358931 : m < 358931
  · exact cover211349 m k hk (by omega) h358931 hm
  by_cases h611603 : m < 611603
  · exact cover358931 m k hk (by omega) h611603 hm
  by_cases h1044781 : m < 1044781
  · exact cover611603 m k hk (by omega) h1044781 hm
  by_cases h1787293 : m < 1787293
  · exact cover1044781 m k hk (by omega) h1787293 hm
  by_cases h3061321 : m < 3061321
  · exact cover1787293 m k hk (by omega) h3061321 hm
  by_cases h5245831 : m < 5245831
  · exact cover3061321 m k hk (by omega) h5245831 hm
  by_cases h8992553 : m < 8992553
  · exact cover5245831 m k hk (by omega) h8992553 hm
  by_cases h15418369 : m < 15418369
  · exact cover8992553 m k hk (by omega) h15418369 hm
  exact cover15418369 m k hk (by omega) (by omega) hm

/-- Variables a,b bound 256 m/k. The separation 256 (m-n)/k lies in
[d,e]. In a gap between consecutive windows we must exclude each possible
difference j of the two multipliers. The smallest possible earlier
multiplier is w. At least one of its necessary upper bounds must fail. -/
private def clearJ (a b d e l h j : ℕ) : Bool :=
  let A := max (l*j) (d-256)
  let B := min (h*j) (e+256)
  let c := a-e
  let T := b+256
  let D := b+256-d
  let w := max (max (c*j/B) (a*j/B-j)) (c*j/(T-c)) + 1
  decide (B ≤ A ∨ T*j ≤ (w+j)*A ∨ D*j ≤ w*A ∨ D*j ≤ (a-D)*w)

private def emptyGap (a b d e l h : ℕ) : Bool :=
  decide (h ≤ l) || (List.range 5).all (fun t => clearJ a b d e l h (t+1))

private lemma compare_mul {x y k t u v : ℕ} (hk : 0 < k)
    (hl : x*k < u*t) (hu : v*t ≤ y*k) (hv : 0 < v) : x*v < y*u := by
  apply lt_of_mul_lt_mul_right _ hk.le
  nlinarith only [Nat.mul_lt_mul_of_pos_right hl hv,Nat.mul_le_mul_right u hu]

private lemma incompatible {a b d e l h k t u j : ℕ}
    (hk : 0 < k) (hu : 0 < u) (hj : 0 < j)
    (hu₁ : (a-e)*k < u*t) (hu₂ : u*t ≤ (b+256-d)*k)
    (hv₁ : a*k < (u+j)*t) (hv₂ : (u+j)*t ≤ (b+256)*k)
    (hj₁ : max (l*j) (d-256)*k < j*t) (hj₂ : j*t ≤ min (h*j) (e+256)*k)
    (test : clearJ a b d e l h j) : False := by
  let A := max (l*j) (d-256)
  let B := min (h*j) (e+256)
  let c := a-e
  let T := b+256
  let D := b+256-d
  let w := max (max (c*j/B) (a*j/B-j)) (c*j/(T-c)) + 1
  have hab : A < B := lt_of_mul_lt_mul_right (hj₁.trans_le hj₂) hk.le
  have hbp := Nat.zero_lt_of_lt hab
  have hc : c*(u+j) < T*u := compare_mul hk hu₁ hv₂ (by omega)
  have ht : c*j < u*(T-c) := by
    rw [Nat.mul_sub,Nat.mul_comm u T,Nat.mul_comm u c,Nat.mul_comm]
    rw [Nat.mul_add,Nat.mul_comm c j] at hc
    omega
  have ht' : 0 < T-c := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ht)
  have t₁ : c*j/B < u :=
    (Nat.div_lt_iff_lt_mul hbp).mpr (by rw [Nat.mul_comm u B]; exact compare_mul hk hu₁ hj₂ hj)
  have t₂ : a*j/B < u+j :=
    (Nat.div_lt_iff_lt_mul hbp).mpr (by rw [Nat.mul_comm (u+j) B]; exact compare_mul hk hv₁ hj₂ hj)
  have t₃ := (Nat.div_lt_iff_lt_mul ht').mpr ht
  have hw : w ≤ u := by unfold w; omega
  have t₄ : (w+j)*A < T*j := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left A (Nat.add_le_add_right hw j)).trans_lt
      (compare_mul hk hj₁ hv₂ (by omega))
  have t₅ : w*A < D*j := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left A hw).trans_lt (compare_mul hk hj₁ hu₂ hu)
  have t₆ : (a-D)*w < D*j := by
    refine (Nat.mul_le_mul_left (a-D) hw).trans_lt ?_
    rw [Nat.sub_mul]
    have t' : a*u < D*(u+j) := compare_mul hk hv₁ hu₂ hu
    rw [Nat.mul_add] at t'
    omega
  rw [clearJ,decide_eq_true_eq] at test
  exact test.elim hab.not_ge fun z =>
    z.elim t₄.not_ge fun r => r.elim t₅.not_ge t₆.not_ge

private structure Box (m n k a b d e : ℕ) : Prop where
  scale : 50000 ≤ k
  ordered : n+k ≤ m
  dist : m ≤ n+5*k
  lower : a*k ≤ 256*m
  upper : 256*m ≤ b*k
  left : 256*n+d*k ≤ 256*m
  right : 256*m ≤ 256*n+e*k
  hits : MatchAll n m k

private lemma gap_clear {m n k a b d e l h : ℕ} (H : Box m n k a b d e)
    (test : emptyGap a b d e l h)
    (q : ℕ) (hp : IsPrimePow q) (hq : k < q) (hl : l*k < 256*q) (hh : 256*q ≤ h*k) :
    (m+k)/q ≤ m/q := by
  by_contra! ht
  obtain ⟨u,v,hu,huv,un,uk,vm,vk⟩ := shared H.hits H.ordered q hp (by omega) ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le huv.le
  have hk := H.scale
  have md := H.dist
  have hj : 0 < j := by omega
  have hj5 : j < 6 := by
    by_contra! hz
    nlinarith [Nat.mul_le_mul_right q hz]
  rw [emptyGap,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at test
  rcases test with bad | test
  · exact (Nat.mul_le_mul_right k bad).not_gt (hl.trans_le hh)
  have hj' := test (j-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hj] at hj'
  apply incompatible (t:=256*q) (k:=k) (u:=u) (by omega) hu hj _ _ _ _ _ _ hj'
  · have hm := H.lower
    have he := H.right
    rw [Nat.sub_mul, Nat.mul_left_comm]
    omega
  · have hm := H.upper
    have he := H.left
    rw [Nat.sub_mul,Nat.add_mul,Nat.mul_left_comm]
    omega
  · nlinarith only [H.lower,vm]
  · nlinarith only [H.upper,vk]
  · rw [max_mul_of_nonneg _ _ (Nat.zero_le k),max_lt_iff]
    constructor
    · nlinarith only [Nat.mul_lt_mul_of_pos_right hl hj]
    rw [Nat.sub_mul,Nat.mul_left_comm]
    rw [Nat.add_mul] at vm
    have hd := H.left
    have hjq := Nat.mul_pos hj (show 0 < q by omega)
    omega
  · rw [min_mul_of_nonneg _ _ (Nat.zero_le k),le_min_iff]
    constructor
    · nlinarith only [Nat.mul_le_mul_right j hh]
    nlinarith only [vk,un,H.right]

private abbrev Windows := List (ℕ × ℕ × ℕ)

private def cost (l h p : ℕ) : ℕ :=
  if p = 0 then h*1039-l*959+10240 else (h-l)*(1000+44*p)+256

private def fee : Windows → ℕ
  | [] => 0
  | (l,h,p) :: xs => cost l h p + fee xs

private def fits (a b d e : ℕ) : ℕ → Windows → Bool
  | r, [] => emptyGap a b d e r 1536
  | r, (l,h,p) :: xs =>
    emptyGap a b d e r l && decide (r ≤ l ∧ l < h ∧ h ≤ 1536) &&
      decide (p = 0 ∨ (h < 2*l ∧ p ≤ 180 ∧ h^16 ≤ (h-l)^16*2^p)) &&
      fits a b d e h xs

private inductive Plan where
  | done (j r : ℕ) (xs : Windows)
  | splitM (t : ℕ) (s t' : Plan)
  | splitD (t : ℕ) (s t' : Plan)
  | beyond

private def planCheck : ℕ → ℕ → ℕ → ℕ → Plan → Bool
  | a,b,d,e,.done j r xs =>
    decide (256 ≤ a ∧ b ≤ 51200 ∧ 256 ≤ r ∧ r ≤ 1536) &&
    decide (2^j*256^256 ≤ (a+256)^256) && fits a b d e r xs &&
    decide (r*1039 + 5120 + fee xs + 512 < j*693 + 256000*a/(a+256))
  | a,b,d,e,.splitM t s z =>
    planCheck a t d e s && planCheck t b d e z
  | a,b,d,e,.splitD t s z =>
    planCheck a b d t s && planCheck a b t e z
  | _,b,d,_,.beyond => decide (b ≤ d + 2816)

private noncomputable def part (m k x : ℕ) :=
  ∑ d ∈ Icc 0 x, (Λ d) * ((↑((m+k)/d) : ℝ) - ↑(m/d) - ↑(k/d))

private lemma part_le (m k x : ℕ) : part m k x ≤ ψ x := by
  rw [part,psi_eq_sum_Icc,Nat.floor_natCast]
  exact sum_le_sum fun d _ => mul_le_of_le_one_right vonMangoldt_nonneg (carry m k d).2

private lemma part_steps {m k x y : ℕ} (hxy : x ≤ y) :
    part m k y ≤ part m k x + (ψ y - ψ x) := by
  rw [part,part,psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast]
  have hi : Icc 0 x = (Icc 0 y).filter (· ≤ x) := by ext; simp; omega
  rw [hi, sum_filter, sum_filter,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  split
  · simp
  simpa using mul_le_of_le_one_right (vonMangoldt_nonneg (n:=d)) (carry m k d).2

private lemma part_move {m k x y : ℕ} (hxy : x ≤ y)
    (ht : ∀ q, IsPrimePow q → x < q → q ≤ y → (m+k)/q ≤ m/q) :
    part m k y = part m k x := by
  symm
  apply sum_subset (fun d hd => mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hd).2.trans hxy⟩)
  intro d hd he
  by_cases hp : IsPrimePow d
  · simp only [mem_Icc,zero_le,true_and] at hd he
    have ht' := ht d hp (by omega) hd
    have hm : (↑((m+k)/d) : ℝ) ≤ ↑(m/d) := by exact_mod_cast ht'
    have hx := (carry m k d).1
    have hzero : (↑((m+k)/d) : ℝ) - ↑(m/d) - ↑(k/d) = 0 := by
      linarith [show (0:ℝ) ≤ ↑(k/d) by positivity]
    rw [hzero,mul_zero]
  rw [vonMangoldt_eq_zero_iff.mpr hp,zero_mul]

private lemma part_full {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m)
    (hd : m ≤ n+5*k) (hm : 6*k ≤ m) : part m k (6*k) = chunks m k := by
  rw [chunks_sum]
  symm
  apply part_move (by omega)
  intro q hp hq _
  by_contra! ht
  exact (short_common h hnm hd q hp (by omega) ht).not_gt hq

private lemma bottom {m n k a b d e j : ℕ} (H : Box m n k a b d e)
    (ha : 256 ≤ a) (hb : b ≤ 51200) (hj : 2^j*256^256 ≤ (a+256)^256) :
    ((j*693 + 256000*a/(a+256) : ℕ) : ℝ)*k ≤ 256000*chunks m k + 512*k := by
  have hk := H.scale
  have ht := H.lower
  have hu := H.upper
  have h0 : k ≤ m := by nlinarith only [ht,Nat.mul_le_mul_right k ha]
  have h1 : m+k ≤ 201*k := by nlinarith only [hu,Nat.mul_le_mul_right k hb]
  have hs := log_cap (x:=m+k) (k:=k) (by omega) h1
  have ha' : (256:ℝ) ≤ a := by exact_mod_cast ha
  have hu' : (a:ℝ)*k ≤ 256*m := by exact_mod_cast ht
  have hk' : (50000:ℝ) ≤ k := by exact_mod_cast hk
  have hl := lower_main m k (by omega) (by omega) (a/256) (by linarith only [ha'])
    (by linarith only [hu'])
  have h : (2:ℝ)^j*256^256 ≤ ((a:ℝ)+256)^256 := by exact_mod_cast hj
  have hm := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow] at hm
  push_cast at hm
  clear h hj
  have he : (a:ℝ)/256 + 1 = (a+256)/256 := by ring
  have hlog : (j:ℝ)*0.693 ≤ 256*Real.log ((a:ℝ)/256+1) := by
    rw [he,Real.log_div (by positivity) (by norm_num)]
    linarith only [hm,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg j),
      (show (0:ℝ) ≤ j from Nat.cast_nonneg _)]
  have hfrac : (↑(256000*a/(a+256) : ℕ) : ℝ) ≤ 256000 * (a/256 / ((a:ℝ)/256+1)) := by
    have hx : ((↑(256000*a/(a+256) : ℕ) : ℝ)) * (a+256:ℝ) ≤ 256000*a := by
      exact_mod_cast Nat.div_mul_le_self (256000*a) (a+256)
    rw [he, ← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hx]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hl,hs,hk',mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg k)]

private lemma band {h k : ℕ} (hk : 50000 ≤ k) (hl : 256 ≤ h) (hu : h ≤ 1536) :
    256000 * ψ (↑(h*k/256) : ℝ) ≤ (1039*(h:ℝ)+5120)*k ∧
    (959*(h:ℝ)-5120)*k ≤ 256000 * ψ (↑(h*k/256) : ℝ) := by
  let x := h*k/256
  have hh := Nat.mul_le_mul_right k hu
  have h0 : k ≤ x := by unfold x; have := Nat.mul_le_mul_right k hl; omega
  have h1 : x ≤ 201*k := by unfold x; omega
  have h2 : (x:ℝ)*256 ≤ (h:ℝ)*k := by exact_mod_cast Nat.div_mul_le_self (h*k) 256
  have h3 : (h:ℝ)*k ≤ ((x:ℝ)+1)*256 := by
    exact_mod_cast (show h*k ≤ (x+1)*256 by unfold x; omega)
  have hk' : (50000:ℝ) ≤ k := by exact_mod_cast hk
  have ht := log_cap (x:=x) (k:=k) (by omega) h1
  have hlow := sharpL x (by omega)
  have hhigh := sharpU x (by omega)
  constructor <;> linarith only [h2,h3,hk',ht,hlow,hhigh]

private lemma upper_chunk (x t : ℕ) (ht : 0 < t) :
    chunks x t ≤ t*(Real.log (x+t:ℕ) - Real.log t + 1) := by
  have hu : F (x+t)-F x ≤ t*Real.log (x+t:ℕ) := by
    clear ht
    induction t with
    | zero => simp
    | succ t ih =>
      have he : F (x+(t+1)) = F (x+t) + Real.log (x+t+1:ℕ) := by
        unfold F
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity),add_comm]
      rw [he,← Nat.add_assoc,Nat.cast_succ t]
      have hle : (t:ℝ)*Real.log (x+t:ℕ) ≤ t*Real.log (x+t+1:ℕ) := by
        by_cases hz : t = 0
        · simp [hz]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (x+t))
      linarith
  have hl := (stirling_nat_bounds t ht).1
  unfold chunks F at *
  linarith

private lemma smooth_upper (x t p : ℕ) (ht : 0 < t) (W : ℝ) (hw : 0 < W)
    (hu : t ≤ W + 1) (hl : Real.log (x+t:ℕ) - Real.log W ≤ p*0.044) :
    chunks x t ≤ W*(1+0.044*p) + p*0.044 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < W / t by positivity)
  rw [Real.log_div (by positivity) (by positivity), le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at h
  linarith only [h,upper_chunk x t ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p)]

private lemma narrow {l h p k : ℕ} (hk : 50000 ≤ k) (_hl : 256 ≤ l) (hu : l < h)
    (hlh : h < 2*l) (hpp : p ≤ 180) (ht : h^16 ≤ (h-l)^16*2^p) :
    256000*(ψ (↑(h*k/256) : ℝ) - ψ (↑(l*k/256) : ℝ)) ≤
      ((↑((h-l)*(1000+44*p)+256:ℕ) : ℝ))*k := by
  let x := l*k/256
  let y := h*k/256
  let t := y-x
  have t₁ := Nat.mul_le_mul_right k (show l+1 ≤ h by omega)
  have t₂ := Nat.mul_le_mul_right k (show h+1 ≤ 2*l by omega)
  rw [Nat.add_mul,one_mul] at t₁
  rw [Nat.add_mul,one_mul,Nat.mul_assoc] at t₂
  have hy : x < y := by unfold x y; omega
  have hxy : x+t = y := Nat.add_sub_of_le hy.le
  have tx : t ≤ x := by unfold x y at *; omega
  have tr : 0 < t := by omega
  have hwp : 0 < h-l := by omega
  let W : ℝ := ↑(h-l : ℕ)* (k:ℝ) / 256
  have wp : 0 < W := by unfold W; positivity
  have tw : (t:ℝ) ≤ W + 1 := by
    have htw : t * 256 ≤ (h-l)*k + 256 := by
      rw [Nat.sub_mul h l k]
      unfold x y at hxy
      omega
    unfold W
    have hr : (t:ℝ)*256 ≤ (↑(h-l:ℕ):ℝ)*k + 256 := by exact_mod_cast htw
    linarith
  have hp : 0 < h := by omega
  have hp' : 0 < y := by omega
  have hw : Real.log (x+t:ℕ) - Real.log W ≤ p*0.044 := by
    have hlim : ((h:ℝ))^16 ≤ ((↑(h-l:ℕ):ℝ))^16*2^p := by exact_mod_cast ht
    have hh := Real.log_le_log (by positivity) hlim
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow] at hh
    push_cast at hh
    have hl' : (y:ℝ) ≤ h*(k:ℝ)/256 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (h*k) 256
    have hu' := Real.log_le_log (by positivity) hl'
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity)] at hu'
    rw [hxy]
    unfold W
    rw [Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [hu',hh,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg p),
      show (0:ℝ) ≤ p from Nat.cast_nonneg _]
  have ht' := smooth_upper x t p tr W wp tw hw
  have hq := psi_gap x t tx
  rw [hxy] at hq
  have hpk : (p:ℝ) ≤ 180 := by exact_mod_cast hpp
  have hk' : (50000:ℝ) ≤ k := by exact_mod_cast hk
  unfold W at ht'
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  linarith only [ht',hq,hpk,hk']

private lemma window_bound {l h p k : ℕ} (hk : 50000 ≤ k) (hl : 256 ≤ l)
    (hu : l < h) (hb : h ≤ 1536)
    (hp : p = 0 ∨ (h < 2*l ∧ p ≤ 180 ∧ h^16 ≤ (h-l)^16*2^p)) :
    256000*(ψ (↑(h*k/256) : ℝ) - ψ (↑(l*k/256) : ℝ)) ≤ (cost l h p : ℝ)*k := by
  unfold cost
  split
  · have he := (band hk (hl.trans hu.le) hb).1
    have hi := (band hk hl (hu.le.trans hb)).2
    rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    linarith only [he,hi]
  next hne =>
    obtain ⟨h1,h2,h3⟩ := hp.resolve_left hne
    exact narrow hk hl hu h1 h2 h3

private lemma move_gap {m n k a b d e l h : ℕ} (H : Box m n k a b d e)
    (hl : 256 ≤ l) (hu : l ≤ h) (hc : emptyGap a b d e l h) :
    part m k (h*k/256) = part m k (l*k/256) := by
  apply part_move (Nat.div_le_div_right (Nat.mul_le_mul_right k hu))
  intro q hp hq hq'
  have hr := Nat.mul_le_mul_right k hl
  exact gap_clear H hc q hp (by omega) (by omega) (by omega)

private lemma windows_bound {m n k a b d e : ℕ} (H : Box m n k a b d e)
    (r : ℕ) (xs : Windows) (hr : 256 ≤ r) (hrr : r ≤ 1536) (hf : fits a b d e r xs) :
    256000*part m k (6*k) ≤ 256000*part m k (r*k/256) + (fee xs : ℝ)*k := by
  induction xs generalizing r with
  | nil =>
    have hh := move_gap H hr hrr (show emptyGap a b d e r 1536 from hf)
    rw [show 1536*k/256 = 6*k by omega] at hh
    simp [hh,fee]
  | cons i xs ih =>
    rcases i with ⟨l,h,p⟩
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hf
    obtain ⟨⟨⟨hc,h1,h2,h3⟩,hp⟩,hf⟩ := hf
    have hl := hr.trans h1
    have hstep := part_steps (m:=m) (k:=k)
      (Nat.div_le_div_right (c:=256) (Nat.mul_le_mul_right k h2.le))
    rw [move_gap H hr h1 hc] at hstep
    have hnext := ih h (hl.trans h2.le) h3 hf
    have hv := window_bound H.scale hl h2 h3 hp
    rw [fee,Nat.cast_add]
    linarith only [hv,hstep,hnext]

private def BadBox (a b d e : ℕ) : Prop :=
  ∀ {m n k : ℕ}, Box m n k a b d e → 11*k < n → False

private lemma divideM {a b d e t : ℕ} (x : BadBox a t d e) (y : BadBox t b d e) :
    BadBox a b d e := by
  intro m n k H hn
  rcases le_total (256*m) (t*k) with hi | hi
  · exact x ⟨H.scale,H.ordered,H.dist,H.lower,hi,H.left,H.right,H.hits⟩ hn
  exact y ⟨H.scale,H.ordered,H.dist,hi,H.upper,H.left,H.right,H.hits⟩ hn

private lemma divideD {a b d e t : ℕ} (x : BadBox a b d t) (y : BadBox a b t e) :
    BadBox a b d e := by
  intro m n k H hn
  rcases le_total (256*m) (256*n+t*k) with hi | hi
  · exact x ⟨H.scale,H.ordered,H.dist,H.lower,H.upper,H.left,hi,H.hits⟩ hn
  exact y ⟨H.scale,H.ordered,H.dist,H.lower,H.upper,hi,H.right,H.hits⟩ hn

private lemma plan_sound (a b d e : ℕ) (z : Plan) :
    planCheck a b d e z = true → BadBox a b d e := by
  induction z generalizing a b d e with
  | splitM t _ _ ih ih' =>
    simp only [planCheck,Bool.and_eq_true]
    exact fun h => divideM (ih _ _ _ _ h.1) (ih' _ _ _ _ h.2)
  | splitD t _ _ ih ih' =>
    simp only [planCheck,Bool.and_eq_true]
    exact fun h => divideD (ih _ _ _ _ h.1) (ih' _ _ _ _ h.2)
  | beyond =>
    simp only [planCheck,decide_eq_true_eq]
    intro ht m n k H hn
    nlinarith only [H.left,H.upper,hn,Nat.mul_le_mul_right k ht]
  | done j r xs =>
    simp only [planCheck, Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨⟨⟨ha,hb,hr,hh⟩,hj⟩,hf⟩,hc⟩ m n k H hn
    have ht := windows_bound H r xs hr hh hf
    have hu := (band H.scale hr hh).1
    have hp := H.ordered
    rw [part_full H.hits H.ordered H.dist (by omega)] at ht
    have hl := bottom H ha hb hj
    have hkr := H.scale
    have hle : (r*1039 + 5120 + (fee xs:ℝ) + 512) <
        ((j*693+256000*a/(a+256):ℕ):ℝ) := by exact_mod_cast hc
    have hpart := part_le m k (r*k/256)
    linarith only [ht,hu,hl,hpart,mul_lt_mul_of_pos_right hle
      (Nat.cast_pos.mpr (show 0 < k by omega))]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s3328_4076_512_896 : BadBox 3328 4076 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 3702 (.splitD 886 (.splitD 699 (.splitM 3515 (.splitD 605 (.done 974 755 [])
    (.splitM 3421 .beyond
    (.done 984 755 [(907,943,0)])))
    (.done 993 792 [(938,955,93)]))
    (.splitM 3515 .beyond
    (.splitD 792 (.splitM 3608 (.splitD 745 (.splitM 3561 (.done 993 520 [(585,624,0),(703,764,0),(923,955,0)])
    (.done 997 528 [(593,633,0),(712,773,0),(938,966,0)]))
    (.splitM 3561 .beyond
    (.done 997 520 [(593,624,0),(712,773,0),(923,966,0)])))
    (.splitD 745 (.splitM 3655 (.done 1002 536 [(601,643,0),(721,783,0),(954,978,0)])
    (.done 1006 544 [(609,652,0),(731,792,0),(970,990,91)]))
    (.splitM 3655 (.done 1002 528 [(601,634,0),(721,783,0),(938,978,0)])
    (.done 1006 536 [(609,643,0),(731,792,0),(954,990,0)]))))
    (.splitM 3608 .beyond
    (.splitD 839 (.done 1002 495 [(601,634,0),(721,792,0),(923,990,0)])
    (.splitM 3655 .beyond
    (.done 1006 495 [(553,624,0),(731,780,0),(923,990,0)]))))))) .beyond)
    (.splitD 704 (.done 1011 867 [])
    (.splitM 3889 (.splitD 800 (.splitM 3795 (.splitD 752 (.splitM 3748 (.done 1011 550 [(617,660,0),(740,801,0),(983,1001,93)])
    (.done 1015 558 [(624,670,0),(749,811,0),(998,1008,107)]))
    (.splitM 3748 (.done 1011 542 [(617,651,0),(740,801,0),(967,1001,0)])
    (.done 1015 550 [(624,660,0),(749,811,0),(982,1013,0)])))
    (.splitD 752 (.done 1019 689 [(760,829,0)])
    (.splitM 3842 (.done 1019 558 [(632,670,0),(759,820,0),(998,1025,0)])
    (.done 1024 566 [(640,679,0),(768,829,0),(1014,1037,88)]))))
    (.splitM 3795 (.splitD 848 (.done 1011 507 [(617,651,0),(740,811,0),(951,1013,0)])
    (.splitM 3748 (.done 1011 501 [(561,572,92),(617,632,87),(740,789,0),(935,1001,0)])
    (.done 1015 507 [(570,576,106),(624,641,0),(749,801,0),(950,1013,0)])))
    (.splitD 848 (.splitM 3842 (.done 1019 513 [(544,550,105),(632,660,0),(759,820,0),(982,1025,0)])
    (.done 1024 558 [(640,669,0),(768,829,0),(998,1037,0)]))
    (.done 1019 519 [(632,660,0),(759,825,0),(966,1037,0)]))))
    (.splitD 800 (.splitM 3982 (.splitD 752 (.done 1028 707 [(784,848,0)])
    (.splitM 3935 (.done 1028 574 [(648,688,0),(777,839,0),(1029,1048,93)])
    (.done 1032 581 [(655,698,0),(787,848,0),(1045,1056,106)])))
    (.done 1036 722 [(796,867,0)]))
    (.splitM 3982 (.splitD 848 (.splitM 3935 (.done 1028 566 [(648,679,0),(777,839,0),(1013,1048,0)])
    (.splitD 824 (.done 1032 573 [(655,688,0),(787,848,0),(1037,1060,89)])
    (.done 1032 530 [(568,569,147),(655,683,0),(787,848,0),(1029,1060,0)])))
    (.done 1028 530 [(648,678,0),(777,848,0),(997,1060,0)]))
    (.splitD 848 (.splitM 4029 (.splitD 824 (.done 1036 581 [(663,697,0),(796,857,0),(1052,1072,92)])
    (.splitM 4005 (.done 1036 474 [(522,533,90),(568,573,110),(663,688,0),(796,853,0),(1044,1066,90)])
    (.done 1038 477 [(526,536,92),(572,577,110),(667,693,0),(801,857,0),(1052,1072,92)])))
    (.splitD 824 (.done 1040 482 [(534,540,104),(575,589,87),(671,707,0),(805,867,0),(1068,1080,104)])
    (.splitM 4052 (.done 1040 479 [(530,539,95),(575,581,106),(671,697,0),(805,862,0),(1060,1077,96)])
    (.done 1042 482 [(534,542,98),(578,585,103),(675,702,0),(810,867,0),(1068,1083,99)]))))
    (.splitM 4029 (.done 1036 536 [(663,688,0),(796,857,0),(1028,1072,0)])
    (.done 1040 542 [(671,697,0),(805,867,0),(1044,1083,0)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s3328_3702_896_1280 : BadBox 3328 3702 896 1280 := by
  apply plan_sound _ _ _ _
    .beyond
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s3702_4076_896_1088 : BadBox 3702 4076 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 3889 (.splitD 1073 (.splitD 984 (.splitM 3795 (.splitD 979 (.done 1011 579 [(740,789,0),(925,1013,0)]) .beyond)
    (.splitD 940 (.splitM 3842 (.done 1019 513 [(571,586,85),(640,641,150),(759,801,0),(951,1025,0)])
    (.done 1024 519 [(580,593,89),(640,650,97),(768,813,0),(967,1037,0)]))
    (.done 1019 593 [(759,802,0),(948,1037,0)])))
    (.splitM 3795 .beyond
    (.done 1019 593 [(759,791,0),(948,1037,0)]))) .beyond)
    (.splitD 992 (.splitM 3982 (.splitD 944 (.splitM 3935 (.done 1028 524 [(589,599,95),(648,659,95),(777,824,0),(981,1048,0)])
    (.done 1032 530 [(598,600,132),(655,669,90),(787,836,0),(997,1060,0)]))
    (.done 1028 606 [(777,824,0),(972,1060,0)]))
    (.splitD 944 (.splitM 4029 (.done 1036 536 [(663,678,88),(796,848,0),(1012,1072,0)])
    (.done 1040 542 [(671,688,0),(805,859,0),(1028,1083,0)]))
    (.done 1036 542 [(598,619,0),(796,847,0),(996,1083,0)])))
    (.splitM 3982 (.done 1028 606 [(777,812,0),(972,1060,0)])
    (.done 1036 619 [(796,835,0),(995,1083,0)]))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s3702_3889_1088_1280 : BadBox 3702 3889 1088 1280 := by
  apply plan_sound _ _ _ _
    .beyond
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s3889_4076_1088_1184 : BadBox 3889 4076 1088 1184 := by
  apply plan_sound _ _ _ _
    (.splitM 3982 (.splitD 1166 (.splitD 1127 (.done 1028 606 [(690,692,135),(972,1050,0),(1381,1383,151)])
    (.splitM 3935 .beyond
    (.splitD 1146 (.done 1032 606 [(697,701,120),(983,1037,0),(1394,1402,120)])
    (.splitM 3958 .beyond
    (.done 1034 606 [(698,707,101),(989,1031,0),(1396,1413,103)]))))) .beyond)
    (.splitD 1136 (.done 1036 619 [(995,1082,0)])
    (.splitM 4029 (.splitD 1160 (.done 1036 613 [(705,708,127),(995,1050,0),(1411,1416,131)])
    (.splitM 4005 (.done 1036 609 [(699,711,95),(995,1034,0),(1399,1421,97)])
    (.done 1038 613 [(705,715,99),(1001,1042,0),(1410,1429,100)])))
    (.done 1040 619 [(711,720,102),(1007,1066,0),(1422,1440,102)]))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s3889_4076_1184_1280 : BadBox 3889 4076 1184 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1260 (.splitM 3982 .beyond
    (.splitD 1222 (.splitM 4029 (.splitD 1213 (.splitM 4005 (.splitD 1189 (.done 1036 513 [(568,609,0),(698,711,93),(995,1026,0),(1396,1421,94)]) .beyond)
    (.splitD 1198 (.splitM 4017 (.done 1038 515 [(572,611,0),(701,713,95),(1001,1030,0),(1403,1425,97)])
    (.done 1039 517 [(573,613,0),(704,715,97),(1004,1034,0),(1409,1429,99)]))
    (.splitD 1205 (.splitM 4017 (.splitD 1201 (.done 1038 513 [(572,611,0),(701,713,95),(1001,1025,0),(1402,1425,96)]) .beyond)
    (.done 1039 515 [(573,613,0),(703,715,95),(1004,1029,0),(1406,1429,96)]))
    (.splitM 4017 .beyond
    (.done 1039 514 [(573,613,0),(701,715,91),(1004,1027,88),(1402,1429,92)]))))) .beyond)
    (.splitD 1203 (.splitM 4052 (.done 1040 616 [(706,718,95),(1007,1042,0),(1413,1436,96)])
    (.done 1042 619 [(712,722,99),(1013,1050,0),(1424,1444,99)]))
    (.splitM 4052 (.splitD 1212 (.splitM 4040 (.done 1040 516 [(575,614,0),(704,716,95),(1007,1031,0),(1408,1432,95)])
    (.done 1041 518 [(577,616,0),(707,718,97),(1010,1035,0),(1414,1436,97)]))
    (.splitM 4040 (.done 1040 514 [(575,614,0),(701,716,90),(1007,1028,90),(1403,1432,91)])
    (.done 1041 516 [(577,616,0),(704,718,91),(1010,1032,89),(1409,1436,92)])))
    (.splitD 1212 (.done 1042 522 [(578,619,0),(710,722,95),(1013,1043,0),(1420,1444,95)])
    (.splitM 4064 (.done 1042 518 [(578,618,0),(707,720,93),(1013,1036,88),(1415,1440,94)])
    (.done 1043 520 [(580,619,0),(710,722,95),(1016,1040,87),(1421,1444,96)]))))))
    (.splitM 4029 .beyond
    (.splitD 1241 (.splitM 4052 (.splitD 1236 (.splitM 4040 (.splitD 1224 (.done 1040 513 [(575,614,0),(701,716,90),(1007,1025,94),(1402,1432,90)]) .beyond)
    (.splitD 1229 (.splitM 4046 (.done 1041 514 [(577,615,0),(702,717,90),(1010,1027,95),(1405,1434,91)])
    (.done 1042 515 [(578,616,0),(704,718,91),(1011,1029,94),(1408,1436,91)]))
    (.splitM 4046 (.splitD 1230 (.done 1041 513 [(577,615,0),(702,717,90),(1010,1025,98),(1405,1434,91)]) .beyond)
    (.done 1042 514 [(578,616,0),(702,718,88),(1011,1027,97),(1405,1436,89)])))) .beyond)
    (.splitD 1231 (.splitM 4064 (.splitD 1226 (.done 1042 517 [(578,618,0),(706,720,91),(1013,1033,92),(1413,1440,92)])
    (.done 1042 516 [(578,618,0),(705,720,90),(1013,1032,93),(1410,1440,90)]))
    (.done 1043 519 [(580,619,0),(708,722,92),(1016,1037,91),(1416,1444,92)]))
    (.splitM 4064 (.splitD 1236 (.done 1042 515 [(578,618,0),(704,720,88),(1013,1030,95),(1408,1440,0)])
    (.done 1042 514 [(578,617,0),(702,720,0),(1013,1028,98),(1405,1440,0)]))
    (.splitD 1236 (.done 1043 517 [(580,619,0),(707,722,90),(1016,1034,94),(1414,1444,90)])
    (.done 1043 516 [(580,619,0),(705,722,87),(1016,1032,97),(1411,1444,0)])))))
    (.splitM 4052 .beyond
    (.splitD 1250 (.splitM 4064 (.splitD 1248 (.done 1042 514 [(578,616,0),(701,720,0),(1013,1027,100),(1402,1440,0)]) .beyond)
    (.splitD 1245 (.done 1043 516 [(580,619,0),(704,722,0),(1016,1031,98),(1409,1444,0)])
    (.done 1043 515 [(580,618,0),(703,722,0),(1016,1029,101),(1407,1444,0)])))
    (.splitM 4064 .beyond
    (.done 1043 514 [(580,617,0),(701,722,0),(1016,1028,103),(1402,1444,0)])))))))) .beyond)
  decide +kernel
private lemma s3889_4076_1088_1280 : BadBox 3889 4076 1088 1280 := divideD s3889_4076_1088_1184 s3889_4076_1184_1280
private lemma s3702_4076_1088_1280 : BadBox 3702 4076 1088 1280 := divideM s3702_3889_1088_1280 s3889_4076_1088_1280
private lemma s3702_4076_896_1280 : BadBox 3702 4076 896 1280 := divideD s3702_4076_896_1088 s3702_4076_1088_1280
private lemma s3328_4076_896_1280 : BadBox 3328 4076 896 1280 := divideM s3328_3702_896_1280 s3702_4076_896_1280
private lemma s3328_4076_512_1280 : BadBox 3328 4076 512 1280 := divideD s3328_4076_512_896 s3328_4076_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4076_4824_512_896 : BadBox 4076 4824 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 4450 (.splitD 704 (.splitM 4263 (.done 1044 754 [(843,904,0)])
    (.done 1060 785 [(889,942,0)]))
    (.splitM 4263 (.splitD 800 (.done 1044 904 [])
    (.splitM 4169 (.splitD 848 (.splitM 4122 (.splitD 824 (.done 1044 487 [(582,597,86),(679,716,0),(815,876,0)])
    (.done 1044 487 [(538,548,93),(582,593,93),(679,711,0),(815,876,0),(1076,1095,94)]))
    (.done 1048 492 [(545,552,101),(588,605,0),(687,725,0),(824,885,0),(1091,1104,103)]))
    (.splitM 4122 (.done 1044 548 [(679,706,0),(815,876,0),(1060,1095,0)])
    (.splitD 872 (.done 1048 492 [(541,554,87),(592,597,111),(687,716,0),(824,885,0),(1083,1107,89)])
    (.done 1048 554 [(687,711,0),(824,885,0),(1075,1107,0)]))))
    (.splitD 848 (.done 1052 503 [(595,620,0),(694,744,0),(833,904,0)])
    (.splitM 4216 (.splitD 872 (.done 1052 497 [(549,559,93),(595,604,98),(694,725,0),(833,895,0),(1099,1118,95)])
    (.done 1052 559 [(694,720,0),(833,895,0),(1091,1118,0)]))
    (.splitD 872 (.done 1056 503 [(557,564,102),(602,612,95),(702,735,0),(843,904,0),(1114,1128,102)])
    (.done 1056 503 [(553,565,89),(702,730,0),(843,904,0),(1106,1130,89)]))))))
    (.splitD 800 (.splitM 4356 (.done 1060 769 [(865,923,0)])
    (.done 1067 785 [(889,942,0)]))
    (.splitM 4356 (.splitD 848 (.done 1060 513 [(544,545,146),(609,636,0),(710,763,0),(853,923,0)])
    (.splitM 4309 (.splitD 872 (.done 1060 508 [(609,620,94),(710,744,0),(852,913,0)])
    (.done 1060 508 [(561,571,94),(710,739,0),(852,913,0),(1122,1142,94)]))
    (.done 1064 513 [(568,576,99),(615,628,90),(718,753,0),(861,923,0),(1137,1152,101)])))
    (.done 1067 558 [(622,651,0),(726,782,0),(871,942,0)])))))
    (.splitD 704 (.splitM 4637 (.done 1075 816 [(936,960,0)])
    (.done 1089 847 []))
    (.splitM 4637 (.splitD 800 (.splitM 4543 (.done 1075 800 [(912,960,0)])
    (.done 1082 816 [(935,979,0)]))
    (.splitM 4543 (.done 1075 572 [(635,667,0),(741,800,0),(890,960,0)])
    (.splitD 848 (.done 1082 585 [(649,683,0),(757,816,0),(923,979,0)])
    (.done 1082 544 [(649,675,0),(757,809,0),(911,979,0)]))))
    (.splitD 800 (.splitM 4730 (.done 1089 831 [(959,998,0)])
    (.splitD 752 (.done 1096 847 [(994,1008,99)])
    (.splitM 4777 (.done 1096 612 [(675,714,0),(788,839,0),(982,1007,0)])
    (.done 1100 541 [(597,619,0),(682,722,0),(796,847,0),(994,1016,89)]))))
    (.splitM 4730 (.splitD 848 (.splitM 4683 (.done 1089 592 [(662,690,0),(772,824,0),(947,988,0)])
    (.done 1093 499 [(547,552,109),(585,598,89),(669,698,0),(780,831,0),(958,998,0)]))
    (.done 1089 554 [(662,690,0),(772,828,0),(935,998,0)]))
    (.splitD 848 (.done 1096 508 [(591,612,0),(675,714,0),(788,847,0),(970,1016,0)])
    (.splitM 4777 (.done 1096 560 [(592,598,107),(675,698,0),(788,837,0),(958,1007,0)])
    (.done 1100 508 [(554,565,91),(597,605,100),(682,706,0),(796,847,0),(970,1016,0)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4076_4450_896_1088 : BadBox 4076 4450 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 4263 (.splitD 992 (.splitM 4169 (.splitD 944 (.splitM 4122 (.done 1044 548 [(679,697,0),(815,871,0),(1044,1095,0)])
    (.done 1048 554 [(687,706,0),(824,883,0),(1059,1107,0)]))
    (.splitM 4122 (.done 1044 548 [(616,624,101),(815,859,0),(1028,1095,0)])
    (.done 1048 554 [(688,697,101),(824,871,0),(1043,1107,0)])))
    (.splitD 944 (.splitM 4216 (.done 1052 559 [(694,716,0),(833,894,0),(1075,1118,0)])
    (.done 1056 565 [(702,725,0),(843,904,0),(1090,1130,0)]))
    (.splitM 4216 (.done 1052 559 [(694,706,95),(833,882,0),(1059,1118,0)])
    (.done 1056 565 [(702,715,93),(843,894,0),(1074,1130,0)]))))
    (.splitM 4169 (.splitD 1040 (.splitM 4122 (.done 1044 548 [(607,626,0),(815,847,0),(1019,1095,0)])
    (.done 1048 554 [(616,633,0),(824,859,0),(1030,1107,0)]))
    (.done 1044 633 [(815,847,0),(1019,1107,0)]))
    (.splitD 1040 (.splitM 4216 (.done 1052 559 [(625,639,89),(833,870,0),(1043,1118,0)])
    (.done 1056 565 [(635,646,95),(843,882,0),(1058,1130,0)]))
    (.splitM 4216 (.done 1052 639 [(833,858,0),(1042,1118,0)])
    (.done 1056 565 [(625,646,0),(843,870,0),(1054,1130,0)])))))
    (.splitD 992 (.splitM 4356 (.splitD 944 (.splitM 4309 (.done 1060 571 [(710,734,0),(852,913,0),(1106,1142,0)])
    (.done 1064 577 [(718,744,0),(861,923,0),(1121,1153,0)]))
    (.splitM 4309 (.done 1060 571 [(710,725,90),(852,906,0),(1090,1142,0)])
    (.done 1064 577 [(718,734,89),(861,917,0),(1105,1153,0)])))
    (.splitD 944 (.splitM 4403 (.splitD 920 (.done 1067 518 [(572,583,92),(726,753,0),(871,932,0),(1145,1165,94)])
    (.done 1067 583 [(726,748,0),(871,932,0),(1137,1165,0)]))
    (.done 1071 523 [(576,589,89),(733,762,0),(880,942,0),(1153,1177,90)]))
    (.splitM 4403 (.done 1067 583 [(726,743,88),(871,929,0),(1121,1165,0)])
    (.splitD 968 (.splitM 4426 (.done 1071 586 [(733,748,91),(880,935,0),(1145,1171,88)])
    (.done 1073 523 [(576,589,89),(737,753,89),(885,941,0),(1152,1177,89)]))
    (.done 1071 589 [(733,748,91),(880,935,0),(1137,1177,0)])))))
    (.splitM 4356 (.splitD 1040 (.done 1060 577 [(644,648,118),(852,905,0),(1074,1153,0)])
    (.splitM 4309 (.done 1060 571 [(635,653,0),(852,882,0),(1065,1142,0)])
    (.done 1064 577 [(644,659,88),(861,893,0),(1077,1153,0)])))
    (.splitD 1040 (.done 1067 589 [(736,743,108),(871,929,0),(1105,1177,0)])
    (.splitM 4403 (.done 1067 583 [(653,666,91),(871,905,0),(1089,1165,0)])
    (.done 1071 589 [(663,672,100),(880,917,0),(1105,1177,0)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4076_4263_1088_1184 : BadBox 4076 4263 1088 1184 := by
  apply plan_sound _ _ _ _
    (.splitM 4169 (.done 1044 633 [(832,835,130),(1019,1107,0)])
    (.done 1052 646 [(833,858,0),(1042,1130,0)]))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4076_4169_1184_1232 : BadBox 4076 4169 1184 1232 := by
  apply plan_sound _ _ _ _
    (.splitM 4122 (.splitD 1208 (.splitM 4099 (.done 1044 623 [(717,726,102),(1019,1057,0),(1434,1452,102)])
    (.done 1046 626 [(722,730,105),(1024,1065,0),(1445,1460,106)]))
    (.splitM 4099 (.splitD 1220 (.done 1044 525 [(582,623,0),(714,726,95),(1019,1049,0),(1428,1452,95)])
    (.splitM 4087 (.done 1044 521 [(582,621,0),(711,724,93),(1019,1041,90),(1422,1448,93)])
    (.done 1045 523 [(583,623,0),(713,726,93),(1021,1045,0),(1427,1452,94)])))
    (.splitD 1220 (.done 1046 529 [(585,626,0),(719,730,97),(1024,1057,0),(1439,1460,98)])
    (.splitM 4110 (.done 1046 525 [(585,624,0),(716,728,95),(1024,1049,0),(1433,1456,96)])
    (.done 1047 527 [(587,626,0),(719,730,97),(1027,1053,0),(1439,1460,98)])))))
    (.splitD 1208 (.done 1048 443 [(485,488,118),(515,633,0),(728,732,121),(1030,1081,0),(1457,1464,124)])
    (.splitM 4145 (.done 1048 629 [(722,734,95),(1030,1065,0),(1445,1467,97)])
    (.done 1050 633 [(728,738,100),(1036,1073,0),(1456,1475,101)]))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4076_4122_1232_1280 : BadBox 4076 4122 1232 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1256 (.splitM 4099 (.splitD 1244 (.splitM 4087 (.splitD 1238 (.done 1044 519 [(582,621,0),(709,724,90),(1019,1037,94),(1419,1448,91)])
    (.done 1044 518 [(582,621,0),(708,724,88),(1019,1035,97),(1416,1448,88)]))
    (.splitD 1238 (.done 1045 521 [(583,623,0),(712,726,92),(1021,1041,92),(1424,1452,92)])
    (.splitM 4093 (.done 1045 519 [(583,622,0),(710,725,90),(1021,1037,97),(1421,1450,91)])
    (.done 1046 520 [(584,623,0),(712,726,92),(1023,1039,97),(1424,1452,92)]))))
    (.splitM 4087 (.done 1044 517 [(582,620,0),(705,724,0),(1019,1033,100),(1410,1448,0)])
    (.splitD 1250 (.splitM 4093 (.done 1045 518 [(583,621,0),(709,725,89),(1021,1035,100),(1418,1450,0)])
    (.done 1046 519 [(584,623,0),(710,726,89),(1023,1037,100),(1421,1452,89)]))
    (.done 1045 518 [(583,621,0),(707,726,0),(1021,1035,100),(1415,1452,0)]))))
    (.splitD 1244 (.splitM 4110 (.splitD 1238 (.done 1046 523 [(585,624,0),(715,728,93),(1024,1045,91),(1430,1456,93)])
    (.done 1046 522 [(585,624,0),(713,728,90),(1024,1043,93),(1427,1456,91)]))
    (.splitD 1238 (.done 1047 525 [(587,626,0),(718,730,95),(1027,1049,90),(1436,1460,95)])
    (.done 1047 524 [(587,626,0),(716,730,92),(1027,1047,92),(1433,1460,93)])))
    (.splitM 4110 (.splitD 1250 (.splitM 4104 (.done 1046 520 [(585,623,0),(712,727,90),(1024,1039,98),(1424,1454,90)])
    (.done 1047 521 [(586,624,0),(713,728,90),(1026,1041,98),(1427,1456,91)]))
    (.splitM 4104 (.done 1046 519 [(585,622,0),(710,727,87),(1024,1037,102),(1421,1454,0)])
    (.done 1047 520 [(586,624,0),(712,728,89),(1026,1039,102),(1424,1456,0)])))
    (.splitD 1250 (.done 1047 523 [(587,626,0),(715,730,90),(1027,1045,94),(1430,1460,90)])
    (.splitM 4116 (.done 1047 521 [(587,625,0),(713,729,89),(1027,1041,100),(1427,1458,89)])
    (.done 1048 522 [(588,626,0),(715,730,90),(1029,1043,100),(1430,1460,90)]))))))
    (.splitM 4099 (.splitD 1268 (.splitM 4087 (.done 1044 515 [(582,618,0),(702,724,0),(1019,1029,107),(1404,1448,0)])
    (.done 1045 517 [(583,620,0),(704,726,0),(1021,1033,103),(1409,1452,0)]))
    (.splitM 4087 (.splitD 1271 (.done 1044 483 [(509,513,113),(582,615,0),(701,724,0),(1019,1025,119),(1402,1448,0)]) .beyond)
    (.done 1045 484 [(510,515,107),(583,618,0),(701,726,0),(1021,1029,113),(1403,1452,0)])))
    (.splitD 1268 (.splitM 4110 (.splitD 1262 (.done 1046 519 [(585,622,0),(709,728,0),(1024,1037,102),(1418,1456,0)])
    (.done 1046 518 [(585,621,0),(707,728,0),(1024,1035,105),(1415,1456,0)]))
    (.splitD 1262 (.splitM 4116 (.done 1047 520 [(587,624,0),(712,729,87),(1027,1039,103),(1424,1458,0)])
    (.done 1048 521 [(588,625,0),(713,730,87),(1029,1041,104),(1427,1460,0)]))
    (.done 1047 520 [(587,624,0),(710,730,0),(1027,1039,103),(1421,1460,0)])))
    (.splitM 4110 (.done 1046 486 [(512,517,108),(585,620,0),(704,728,0),(1024,1033,110),(1409,1456,0)])
    (.done 1047 519 [(587,622,0),(707,730,0),(1027,1037,108),(1415,1460,0)])))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4122_4169_1232_1280 : BadBox 4122 4169 1232 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1256 (.splitM 4145 (.splitD 1244 (.splitM 4133 (.done 1048 527 [(588,627,0),(719,732,94),(1030,1053,89),(1439,1463,95)])
    (.done 1049 529 [(590,629,0),(722,734,95),(1033,1057,88),(1444,1467,96)]))
    (.splitM 4133 (.splitD 1250 (.done 1048 525 [(588,627,0),(718,732,92),(1030,1049,93),(1436,1463,93)])
    (.done 1048 524 [(588,627,0),(716,732,89),(1030,1047,96),(1433,1463,90)]))
    (.splitD 1250 (.done 1049 527 [(590,629,0),(720,734,92),(1033,1053,92),(1441,1467,94)])
    (.done 1049 526 [(590,629,0),(719,734,90),(1033,1051,94),(1438,1467,91)]))))
    (.splitD 1244 (.splitM 4157 (.done 1050 531 [(592,631,0),(725,736,98),(1036,1061,0),(1450,1471,99)])
    (.done 1051 533 [(593,633,0),(728,738,100),(1039,1065,0),(1456,1475,101)]))
    (.splitM 4157 (.done 1050 529 [(592,631,0),(722,736,92),(1036,1057,91),(1444,1471,93)])
    (.done 1051 531 [(593,633,0),(725,738,94),(1039,1061,90),(1450,1475,95)]))))
    (.splitM 4145 (.splitD 1268 (.splitM 4133 (.splitD 1262 (.splitM 4127 (.done 1048 522 [(588,626,0),(715,731,89),(1030,1043,102),(1430,1461,89)])
    (.done 1049 523 [(589,627,0),(716,732,89),(1031,1045,100),(1432,1463,89)]))
    (.done 1048 522 [(588,626,0),(713,732,0),(1030,1043,102),(1427,1463,0)]))
    (.splitD 1262 (.splitM 4139 (.done 1049 524 [(590,628,0),(717,733,89),(1033,1047,100),(1435,1465,90)])
    (.done 1050 525 [(591,629,0),(719,734,90),(1034,1049,99),(1438,1467,91)]))
    (.splitM 4139 (.done 1049 523 [(590,627,0),(716,733,87),(1033,1045,104),(1432,1465,0)])
    (.done 1050 524 [(591,628,0),(717,734,87),(1034,1047,102),(1435,1467,89)]))))
    (.splitM 4133 (.done 1048 488 [(515,521,104),(588,625,0),(710,732,0),(1030,1041,106),(1421,1463,0)])
    (.splitD 1274 (.done 1049 523 [(590,627,0),(714,734,0),(1033,1045,104),(1429,1467,0)])
    (.done 1049 489 [(516,522,104),(590,626,0),(713,734,0),(1033,1043,108),(1426,1467,0)]))))
    (.splitD 1268 (.splitM 4157 (.splitD 1262 (.done 1050 527 [(592,631,0),(720,736,89),(1036,1053,96),(1441,1471,90)])
    (.splitM 4151 (.done 1050 525 [(592,629,0),(719,735,89),(1036,1049,102),(1438,1469,90)])
    (.done 1051 526 [(593,631,0),(720,736,89),(1037,1051,100),(1441,1471,90)])))
    (.splitD 1262 (.done 1051 529 [(593,633,0),(723,738,90),(1039,1057,95),(1447,1475,92)])
    (.splitM 4163 (.done 1051 527 [(593,632,0),(722,737,90),(1039,1053,100),(1444,1473,91)])
    (.done 1052 528 [(594,633,0),(723,738,90),(1040,1055,99),(1447,1475,92)]))))
    (.splitM 4157 (.splitD 1274 (.done 1050 525 [(592,629,0),(717,736,0),(1036,1049,102),(1435,1471,0)])
    (.done 1050 491 [(518,524,104),(592,628,0),(716,736,0),(1036,1047,106),(1432,1471,0)]))
    (.splitD 1274 (.splitM 4163 (.done 1051 526 [(593,631,0),(720,737,88),(1039,1051,104),(1441,1473,89)])
    (.done 1052 527 [(594,632,0),(722,738,89),(1040,1053,102),(1444,1475,90)]))
    (.done 1051 526 [(593,631,0),(719,738,0),(1039,1051,104),(1438,1475,0)]))))))
  decide +kernel
private lemma s4076_4169_1232_1280 : BadBox 4076 4169 1232 1280 := divideM s4076_4122_1232_1280 s4122_4169_1232_1280
private lemma s4076_4169_1184_1280 : BadBox 4076 4169 1184 1280 := divideD s4076_4169_1184_1232 s4076_4169_1232_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4169_4263_1184_1280 : BadBox 4169 4263 1184 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1232 (.splitM 4216 (.splitD 1208 (.done 1052 470 [(521,639,0),(1042,1096,0)])
    (.splitM 4192 (.done 1052 636 [(734,742,105),(1042,1080,0),(1468,1483,107)])
    (.done 1054 448 [(493,496,118),(524,639,0),(740,744,121),(1048,1088,0),(1480,1488,121)])))
    (.done 1056 646 [(1054,1112,0)]))
    (.splitM 4216 (.splitD 1256 (.splitM 4192 (.splitD 1244 (.done 1052 536 [(595,636,0),(731,742,98),(1042,1072,0),(1462,1483,99)])
    (.splitM 4180 (.done 1052 532 [(595,634,0),(728,740,96),(1042,1064,90),(1456,1479,97)])
    (.done 1053 534 [(597,636,0),(731,742,98),(1045,1068,89),(1462,1483,99)])))
    (.splitD 1244 (.done 1054 540 [(598,639,0),(737,746,102),(1048,1080,0),(1474,1491,104)])
    (.splitM 4204 (.done 1054 536 [(598,638,0),(734,744,100),(1048,1072,88),(1468,1487,101)])
    (.done 1055 538 [(600,639,0),(737,746,102),(1051,1076,0),(1474,1491,104)]))))
    (.splitM 4192 (.splitD 1268 (.splitM 4180 (.done 1052 530 [(595,634,0),(725,740,90),(1042,1060,95),(1450,1479,91)])
    (.done 1053 532 [(597,636,0),(728,742,92),(1045,1064,93),(1456,1483,93)]))
    (.splitM 4180 (.splitD 1274 (.done 1052 528 [(595,634,0),(723,740,88),(1042,1056,100),(1447,1479,89)])
    (.done 1052 493 [(521,527,104),(595,633,0),(722,740,86),(1042,1054,104),(1444,1479,0)]))
    (.splitD 1274 (.done 1053 530 [(597,636,0),(726,742,89),(1045,1060,99),(1453,1483,91)])
    (.done 1053 529 [(597,635,0),(725,742,88),(1045,1058,102),(1450,1483,0)]))))
    (.splitD 1268 (.splitM 4204 (.done 1054 534 [(598,638,0),(731,744,94),(1048,1068,92),(1462,1487,95)])
    (.done 1055 536 [(600,639,0),(734,746,96),(1051,1072,91),(1468,1491,97)]))
    (.splitM 4204 (.splitD 1274 (.done 1054 532 [(598,638,0),(729,744,91),(1048,1064,97),(1459,1487,92)])
    (.done 1054 531 [(598,638,0),(728,744,89),(1048,1062,100),(1456,1487,90)]))
    (.done 1055 534 [(600,639,0),(731,746,91),(1051,1068,96),(1462,1491,91)])))))
    (.splitD 1256 (.splitM 4239 (.done 1056 544 [(602,643,0),(740,750,100),(1054,1088,0),(1480,1499,101)])
    (.done 1058 548 [(605,646,0),(745,754,103),(1059,1096,0),(1491,1507,105)]))
    (.splitM 4239 (.splitD 1268 (.splitM 4227 (.done 1056 538 [(602,641,0),(737,748,98),(1054,1076,90),(1474,1495,99)])
    (.done 1057 540 [(603,643,0),(739,750,98),(1056,1080,88),(1479,1499,100)]))
    (.splitM 4227 (.done 1056 536 [(602,641,0),(734,748,92),(1054,1072,95),(1468,1495,93)])
    (.done 1057 538 [(603,643,0),(736,750,92),(1056,1076,92),(1473,1499,94)])))
    (.splitD 1268 (.splitM 4251 (.done 1058 542 [(605,644,0),(742,752,100),(1059,1084,0),(1485,1503,103)])
    (.done 1059 544 [(607,646,0),(745,754,103),(1062,1088,0),(1491,1507,105)]))
    (.splitM 4251 (.done 1058 540 [(605,644,0),(739,752,94),(1059,1080,91),(1479,1503,96)])
    (.done 1059 542 [(607,646,0),(742,754,96),(1062,1084,90),(1485,1507,98)])))))))
  decide +kernel
private lemma s4076_4263_1184_1280 : BadBox 4076 4263 1184 1280 := divideM s4076_4169_1184_1280 s4169_4263_1184_1280
private lemma s4076_4263_1088_1280 : BadBox 4076 4263 1088 1280 := divideD s4076_4263_1088_1184 s4076_4263_1184_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4263_4450_1088_1280 : BadBox 4263 4450 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1184 (.splitM 4356 (.splitD 1136 (.splitM 4309 (.done 1060 653 [(852,870,90),(1065,1142,0)])
    (.done 1064 659 [(861,881,88),(1077,1153,0)]))
    (.done 1060 659 [(1065,1153,0)]))
    (.splitD 1136 (.splitM 4403 (.done 1067 583 [(644,666,0),(871,893,0),(1089,1165,0)])
    (.splitD 1112 (.done 1071 589 [(658,673,88),(880,905,0),(1100,1177,0)])
    (.done 1071 589 [(653,673,0),(880,899,90),(1100,1177,0)])))
    (.done 1067 673 [(880,893,98),(1089,1177,0)])))
    (.splitM 4356 (.splitD 1232 (.done 1060 659 [(1065,1143,0)])
    (.splitM 4309 (.splitD 1256 (.done 1060 457 [(501,504,119),(532,653,0),(751,756,116),(1065,1111,0),(1503,1512,119)])
    (.splitM 4286 (.splitD 1268 (.done 1060 548 [(609,649,0),(748,757,103),(1065,1096,0),(1497,1514,104)])
    (.splitM 4274 (.done 1060 544 [(609,648,0),(745,755,100),(1065,1088,90),(1491,1510,101)])
    (.done 1061 455 [(499,505,103),(534,546,89),(610,649,0),(748,757,103),(1068,1092,89),(1497,1514,104)])))
    (.done 1062 552 [(612,653,0),(751,761,100),(1071,1103,0),(1503,1522,102)])))
    (.splitD 1256 (.done 1064 462 [(538,659,0),(1077,1127,0)])
    (.splitM 4332 (.done 1064 556 [(615,656,0),(757,765,106),(1077,1111,0),(1514,1530,106)])
    (.done 1065 462 [(508,512,112),(541,560,0),(618,659,0),(763,768,117),(1083,1119,0),(1526,1536,117)])))))
    (.done 1067 673 [(1089,1174,0)])))
  decide +kernel
private lemma s4076_4450_1088_1280 : BadBox 4076 4450 1088 1280 := divideM s4076_4263_1088_1280 s4263_4450_1088_1280
private lemma s4076_4450_896_1280 : BadBox 4076 4450 896 1280 := divideD s4076_4450_896_1088 s4076_4450_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4450_4637_896_1088 : BadBox 4450 4637 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitD 992 (.splitM 4543 (.splitD 944 (.splitM 4496 (.done 1075 528 [(584,594,95),(640,643,124),(741,772,0),(890,951,0),(1168,1188,95)])
    (.done 1078 534 [(592,600,100),(642,651,99),(749,781,0),(899,960,0),(1184,1200,100)]))
    (.splitM 4496 (.splitD 968 (.splitM 4473 (.done 1075 526 [(580,592,90),(741,757,90),(890,946,0),(1160,1183,91)])
    (.done 1077 528 [(584,594,95),(745,762,88),(894,951,0),(1168,1188,95)]))
    (.done 1075 594 [(741,757,90),(890,946,0),(1152,1188,0)]))
    (.splitD 968 (.done 1078 534 [(588,600,91),(749,771,0),(899,960,0),(1176,1200,91)])
    (.splitM 4519 (.done 1078 531 [(584,597,89),(749,762,94),(899,952,0),(1168,1194,89)])
    (.done 1080 534 [(587,600,89),(753,767,93),(903,958,0),(1175,1200,90)])))))
    (.splitD 944 (.done 1082 544 [(599,600,148),(649,667,0),(757,800,0),(908,979,0),(1199,1200,164)])
    (.splitM 4590 (.splitD 968 (.done 1082 539 [(595,606,93),(757,781,0),(908,970,0),(1191,1212,94)])
    (.splitM 4566 (.done 1082 536 [(591,603,91),(757,771,93),(908,964,0),(1183,1206,92)])
    (.done 1084 539 [(595,606,93),(761,776,92),(913,970,0),(1191,1212,94)])))
    (.splitD 968 (.done 1086 544 [(603,612,98),(765,790,0),(918,979,0),(1207,1224,99)])
    (.splitM 4613 (.done 1086 541 [(599,609,95),(765,781,90),(918,974,0),(1199,1218,97)])
    (.done 1087 544 [(603,612,98),(768,785,89),(922,979,0),(1207,1224,99)]))))))
    (.splitM 4543 (.splitD 1040 (.splitM 4496 (.done 1075 594 [(741,752,98),(890,940,0),(1136,1188,0)])
    (.done 1078 600 [(749,762,94),(899,952,0),(1152,1200,0)]))
    (.done 1075 600 [(890,940,0),(1120,1200,0)]))
    (.splitD 1040 (.splitM 4590 (.splitD 1016 (.done 1082 606 [(757,771,93),(908,964,0),(1175,1212,0)])
    (.done 1082 606 [(760,766,112),(908,958,0),(1167,1212,0)]))
    (.splitD 1016 (.splitM 4613 (.done 1086 541 [(595,609,88),(765,776,99),(918,970,0),(1191,1218,88)])
    (.done 1087 544 [(599,612,89),(768,781,95),(922,976,0),(1199,1224,90)]))
    (.done 1086 612 [(765,776,99),(918,970,0),(1183,1224,0)])))
    (.done 1082 612 [(908,964,0),(1151,1224,0)]))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4637_4824_896_1088 : BadBox 4637 4824 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitD 992 (.splitM 4730 (.splitD 944 (.done 1089 554 [(662,682,0),(772,818,0),(927,998,0)])
    (.splitM 4683 (.done 1089 549 [(607,618,93),(772,799,0),(927,988,0),(1215,1235,96)])
    (.done 1093 554 [(615,624,98),(780,809,0),(936,998,0),(1230,1247,100)])))
    (.done 1096 565 [(623,624,149),(675,698,0),(788,837,0),(946,1016,0),(1246,1248,149)]))
    (.splitM 4730 (.splitD 1040 (.splitM 4683 (.splitD 1016 (.splitM 4660 (.done 1089 547 [(603,615,91),(772,785,95),(927,981,0),(1207,1229,93)])
    (.done 1091 549 [(607,618,93),(776,790,94),(932,987,0),(1214,1235,95)]))
    (.splitM 4660 (.done 1089 615 [(772,780,106),(927,975,0),(1199,1229,0)])
    (.done 1091 618 [(776,785,104),(932,981,0),(1206,1235,0)])))
    (.splitD 1016 (.splitM 4706 (.done 1093 552 [(611,621,96),(780,794,94),(936,993,0),(1222,1241,97)])
    (.done 1094 554 [(615,624,98),(784,799,92),(941,998,0),(1230,1247,100)]))
    (.splitM 4706 (.done 1093 552 [(607,621,88),(780,790,101),(936,987,0),(1214,1241,89)])
    (.done 1094 554 [(611,624,90),(784,794,101),(941,993,0),(1222,1247,91)]))))
    (.splitM 4683 (.done 1089 618 [(927,975,0),(1183,1235,0)])
    (.done 1093 624 [(784,790,113),(936,987,0),(1198,1247,0)])))
    (.splitD 1040 (.splitM 4777 (.splitD 1016 (.done 1096 560 [(619,630,94),(788,809,0),(946,1007,0),(1238,1259,95)])
    (.splitM 4753 (.done 1096 557 [(615,627,92),(788,799,99),(946,999,0),(1230,1253,93)])
    (.done 1098 560 [(618,630,92),(792,804,98),(950,1005,0),(1237,1259,94)])))
    (.splitD 1016 (.done 1100 565 [(626,635,99),(796,818,0),(955,1016,0),(1253,1270,100)])
    (.splitM 4800 (.done 1100 562 [(622,632,96),(796,808,98),(955,1010,0),(1245,1264,97)])
    (.done 1101 565 [(626,635,99),(800,813,96),(960,1016,0),(1253,1270,100)]))))
    (.splitM 4777 (.splitD 1064 (.splitM 4753 (.done 1096 627 [(788,794,113),(946,993,0),(1222,1253,0)])
    (.done 1098 630 [(792,799,110),(950,999,0),(1229,1259,0)]))
    (.done 1096 630 [(946,993,0),(1214,1259,0)]))
    (.splitD 1064 (.splitM 4800 (.done 1100 562 [(618,632,88),(796,804,107),(955,1004,0),(1237,1264,89)])
    (.done 1101 565 [(622,635,90),(800,808,107),(960,1010,0),(1245,1270,91)]))
    (.done 1100 635 [(955,1004,0),(1229,1270,0)]))))))
  decide +kernel
private lemma s4450_4824_896_1088 : BadBox 4450 4824 896 1088 := divideM s4450_4637_896_1088 s4637_4824_896_1088
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4450_4824_1088_1280 : BadBox 4450 4824 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 4637 (.splitD 1184 (.splitM 4543 (.splitD 1136 (.splitM 4496 (.splitD 1112 (.done 1075 594 [(667,679,94),(890,916,0),(1112,1188,0)])
    (.done 1075 594 [(662,679,0),(890,910,89),(1112,1188,0)]))
    (.splitD 1112 (.done 1078 600 [(676,684,103),(899,928,0),(1128,1200,0)])
    (.done 1078 600 [(672,686,90),(899,922,0),(1124,1200,0)])))
    (.splitM 4496 (.done 1075 679 [(890,904,97),(1112,1188,0)])
    (.done 1078 600 [(662,686,0),(899,916,93),(1124,1200,0)])))
    (.splitD 1136 (.splitM 4590 (.splitD 1112 (.done 1082 606 [(908,940,0),(1143,1212,0)])
    (.done 1082 606 [(681,693,94),(908,934,0),(1135,1212,0)]))
    (.done 1086 612 [(690,696,110),(918,952,0),(1151,1224,0)]))
    (.splitM 4590 (.splitD 1160 (.splitM 4566 (.done 1082 603 [(676,689,92),(908,922,97),(1135,1206,0)])
    (.done 1084 606 [(681,693,94),(913,928,96),(1141,1212,0)]))
    (.done 1082 606 [(671,693,0),(908,922,97),(1135,1212,0)]))
    (.splitD 1160 (.splitM 4613 (.done 1086 609 [(686,696,98),(918,934,94),(1147,1218,0)])
    (.done 1087 612 [(690,699,101),(922,940,92),(1153,1224,0)]))
    (.done 1086 612 [(681,699,0),(918,934,94),(1147,1224,0)])))))
    (.done 1075 699 [(1112,1224,0)]))
    (.splitD 1184 (.splitM 4730 (.splitD 1136 (.done 1089 624 [(927,975,0),(1167,1247,0)])
    (.splitM 4683 (.splitD 1160 (.done 1089 618 [(695,706,97),(927,951,0),(1159,1235,0)])
    (.splitM 4660 (.done 1089 615 [(690,703,93),(927,939,101),(1159,1229,0)])
    (.done 1091 618 [(695,706,97),(932,945,99),(1165,1235,0)])))
    (.splitD 1160 (.done 1093 624 [(704,708,120),(936,963,0),(1174,1247,0)])
    (.splitM 4706 (.done 1093 621 [(699,709,99),(936,951,96),(1170,1241,0)])
    (.done 1094 624 [(704,713,101),(941,957,95),(1176,1247,0)])))))
    (.splitD 1136 (.done 1096 635 [(946,998,0),(1198,1270,0)])
    (.splitM 4777 (.splitD 1160 (.done 1096 630 [(946,975,0),(1190,1259,0)])
    (.splitM 4753 (.done 1096 627 [(709,716,107),(946,963,94),(1182,1253,0)])
    (.done 1098 630 [(713,719,111),(950,969,91),(1189,1259,0)])))
    (.done 1100 635 [(718,720,136),(955,986,0),(1197,1270,0)]))))
    (.splitM 4730 (.splitD 1232 (.splitM 4683 (.done 1089 618 [(681,706,0),(928,939,103),(1159,1235,0)])
    (.splitD 1208 (.splitM 4706 (.done 1093 621 [(695,709,91),(936,945,108),(1170,1241,0)])
    (.done 1094 624 [(699,713,91),(941,951,106),(1176,1247,0)]))
    (.done 1093 624 [(690,713,0),(1170,1247,0)])))
    (.done 1089 713 [(1159,1247,0)]))
    (.splitD 1232 (.splitM 4777 (.splitD 1208 (.splitM 4753 (.done 1096 627 [(704,716,95),(946,957,104),(1182,1253,0)])
    (.done 1098 630 [(709,719,99),(950,963,100),(1188,1259,0)]))
    (.done 1096 630 [(699,719,0),(952,957,122),(1182,1259,0)]))
    (.splitD 1208 (.splitM 4800 (.done 1100 632 [(713,723,99),(955,968,100),(1194,1264,0)])
    (.done 1101 635 [(718,726,105),(960,974,98),(1200,1270,0)]))
    (.done 1100 635 [(709,726,87),(955,968,100),(1194,1270,0)])))
    (.done 1096 726 [(1182,1270,0)])))))
  decide +kernel
private lemma s4450_4824_896_1280 : BadBox 4450 4824 896 1280 := divideD s4450_4824_896_1088 s4450_4824_1088_1280
private lemma s4076_4824_896_1280 : BadBox 4076 4824 896 1280 := divideM s4076_4450_896_1280 s4450_4824_896_1280
private lemma s4076_4824_512_1280 : BadBox 4076 4824 512 1280 := divideD s4076_4824_512_896 s4076_4824_896_1280
private lemma s3328_4824_512_1280 : BadBox 3328 4824 512 1280 := divideM s3328_4076_512_1280 s4076_4824_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4824_5572_512_896 : BadBox 4824 5572 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 5198 (.splitD 704 (.done 1103 909 [])
    (.splitM 5011 (.splitD 800 (.splitM 4917 (.splitD 752 (.done 1103 739 [(814,863,0)])
    (.splitM 4870 (.done 1103 625 [(689,729,0),(804,855,0),(1006,1026,91)])
    (.done 1106 737 [(814,863,0),(1017,1035,94)])))
    (.splitD 752 (.done 1110 753 [(833,878,0)])
    (.splitM 4964 (.done 1110 745 [(823,870,0),(1029,1044,98)])
    (.done 1113 753 [(832,878,0),(1041,1054,102)]))))
    (.splitM 4917 (.splitD 848 (.splitM 4870 (.done 1103 513 [(603,618,86),(689,721,0),(804,855,0),(994,1026,0)])
    (.done 1106 518 [(544,547,121),(608,625,0),(695,729,0),(811,863,0),(1005,1035,0)]))
    (.splitM 4870 (.done 1103 513 [(561,570,96),(603,612,98),(689,713,0),(804,855,0),(982,1026,0)])
    (.done 1106 518 [(567,575,99),(608,618,96),(695,721,0),(811,863,0),(993,1035,0)])))
    (.splitD 848 (.splitM 4964 (.done 1110 553 [(614,632,0),(702,737,0),(819,870,0),(1017,1044,0)])
    (.splitD 824 (.done 1113 559 [(620,639,0),(709,745,0),(828,878,0),(1035,1054,93)])
    (.done 1113 527 [(620,635,87),(709,741,0),(827,878,0),(1029,1054,0)])))
    (.splitM 4964 (.done 1110 522 [(574,576,131),(614,625,94),(702,729,0),(819,870,0),(1005,1044,0)])
    (.done 1113 527 [(620,632,92),(709,737,0),(827,878,0),(1017,1054,0)])))))
    (.splitD 800 (.done 1116 909 [(1052,1056,129)])
    (.splitM 5104 (.splitD 848 (.splitM 5057 (.splitD 824 (.done 1116 565 [(626,645,0),(715,753,0),(837,886,0),(1046,1063,96)])
    (.done 1116 532 [(626,642,86),(715,749,0),(835,886,0),(1040,1063,89)]))
    (.done 1120 570 [(632,652,0),(722,760,0),(842,894,0),(1052,1072,92)]))
    (.splitM 5057 (.done 1116 532 [(626,638,92),(715,745,0),(835,886,0),(1028,1063,0)])
    (.done 1120 536 [(632,645,91),(722,752,0),(842,894,0),(1040,1072,0)])))
    (.splitD 848 (.splitM 5151 (.done 1123 576 [(638,659,0),(729,768,0),(851,902,0),(1064,1082,95)])
    (.done 1126 582 [(643,665,0),(735,776,0),(860,909,0),(1075,1091,98)]))
    (.splitM 5151 (.done 1123 541 [(638,652,89),(729,760,0),(850,902,0),(1052,1082,0)])
    (.done 1126 546 [(643,658,88),(735,768,0),(858,909,0),(1063,1091,0)])))))))
    (.splitD 704 (.done 1129 960 [])
    (.splitM 5385 (.splitD 800 (.done 1129 941 [])
    (.splitM 5291 (.splitD 848 (.splitM 5244 (.done 1129 588 [(649,672,0),(742,784,0),(870,917,0),(1087,1100,103)])
    (.done 1132 505 [(549,552,121),(582,594,91),(655,679,0),(749,792,0),(879,925,0),(1099,1104,125)]))
    (.splitM 5244 (.done 1129 550 [(649,665,87),(742,776,0),(866,917,0),(1075,1100,88)])
    (.done 1132 555 [(655,672,0),(749,784,0),(874,925,0),(1087,1110,90)])))
    (.splitD 848 (.done 1135 513 [(587,806,0),(888,941,0)])
    (.splitM 5338 (.splitD 872 (.done 1135 509 [(552,560,99),(592,594,132),(661,678,0),(755,791,0),(883,933,0),(1104,1119,100)])
    (.done 1135 560 [(661,675,90),(755,787,0),(881,933,0),(1098,1119,92)]))
    (.splitD 872 (.done 1139 513 [(558,564,105),(593,600,103),(667,685,0),(762,799,0),(893,941,0),(1116,1128,105)])
    (.done 1139 513 [(555,565,94),(667,682,89),(762,795,0),(889,941,0),(1110,1129,95)]))))))
    (.splitD 800 (.done 1142 833 [(917,972,0)])
    (.splitM 5478 (.splitD 848 (.done 1142 820 [(907,956,0)])
    (.splitM 5431 (.splitD 872 (.done 1142 517 [(598,605,103),(673,692,0),(769,807,0),(902,948,0)])
    (.done 1142 517 [(561,569,99),(673,688,89),(769,803,0),(897,948,0),(1122,1138,99)]))
    (.splitD 872 (.done 1145 522 [(603,611,101),(678,698,0),(775,815,0),(911,956,0)])
    (.done 1145 522 [(566,574,99),(678,695,86),(775,811,0),(907,956,0),(1133,1147,102)]))))
    (.splitD 848 (.done 1148 833 [(926,972,0)])
    (.splitM 5525 (.done 1148 526 [(572,576,115),(608,617,98),(684,705,0),(782,823,0),(916,964,0),(1145,1152,118)])
    (.done 1151 530 [(613,623,96),(690,712,0),(789,830,0),(925,972,0)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4824_5198_896_1088 : BadBox 4824 5198 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 5011 (.splitD 992 (.splitM 4917 (.done 1103 575 [(689,713,0),(804,856,0),(964,1035,0)])
    (.done 1110 586 [(702,729,0),(819,875,0),(983,1054,0)]))
    (.splitM 4917 (.splitD 1040 (.splitM 4870 (.splitD 1016 (.done 1103 570 [(634,636,134),(804,827,0),(964,1026,0),(1269,1272,140)])
    (.done 1103 570 [(630,641,94),(804,822,89),(964,1026,0),(1261,1282,95)]))
    (.done 1106 575 [(638,647,99),(811,837,0),(974,1035,0),(1276,1294,99)]))
    (.splitM 4870 (.splitD 1064 (.splitM 4847 (.done 1103 567 [(626,638,92),(804,813,104),(964,1016,0),(1253,1276,93)])
    (.done 1105 570 [(630,641,94),(807,818,100),(969,1022,0),(1261,1282,95)]))
    (.done 1103 641 [(808,813,118),(964,1016,0),(1245,1282,0)]))
    (.splitD 1064 (.splitM 4893 (.done 1106 573 [(634,644,97),(811,822,100),(974,1028,0),(1268,1288,97)])
    (.done 1108 575 [(638,647,99),(815,827,98),(978,1034,0),(1276,1294,99)]))
    (.splitM 4893 (.done 1106 573 [(630,644,89),(811,817,114),(974,1022,0),(1260,1288,89)])
    (.done 1108 575 [(634,647,91),(815,822,111),(978,1028,0),(1268,1294,91)])))))
    (.splitD 1040 (.done 1110 586 [(646,648,134),(819,855,0),(983,1054,0),(1292,1296,134)])
    (.splitM 4964 (.splitD 1064 (.done 1110 580 [(642,653,95),(819,836,90),(983,1044,0),(1284,1305,96)])
    (.splitM 4940 (.done 1110 578 [(638,650,93),(819,827,108),(983,1033,0),(1276,1299,94)])
    (.done 1111 580 [(642,653,95),(823,832,105),(988,1039,0),(1284,1305,96)])))
    (.splitD 1064 (.done 1113 586 [(650,659,100),(827,846,88),(992,1054,0),(1300,1317,101)])
    (.splitM 4987 (.done 1113 583 [(646,656,97),(827,836,105),(992,1045,0),(1292,1311,98)])
    (.done 1115 586 [(649,659,97),(831,841,103),(997,1051,0),(1299,1317,100)])))))))
    (.splitD 992 (.splitM 5104 (.splitD 944 (.done 1116 596 [(715,744,0),(835,893,0),(1016,1072,0)])
    (.done 1116 596 [(715,736,0),(835,884,0),(1004,1072,0)]))
    (.splitD 944 (.splitM 5151 (.done 1123 541 [(594,600,107),(640,645,113),(729,752,0),(850,902,0),(1040,1082,0)])
    (.done 1126 546 [(643,652,99),(735,760,0),(858,909,0),(1051,1091,0)]))
    (.done 1123 606 [(729,752,0),(850,902,0),(1028,1091,0)])))
    (.splitM 5104 (.splitD 1040 (.done 1116 596 [(835,874,0),(1002,1072,0)])
    (.splitM 5057 (.splitD 1064 (.done 1116 591 [(657,660,125),(835,855,87),(1002,1063,0),(1315,1320,129)])
    (.splitM 5034 (.done 1116 588 [(653,662,100),(835,846,101),(1002,1057,0),(1307,1323,102)])
    (.done 1118 591 [(657,665,103),(839,850,101),(1006,1063,0),(1315,1329,106)])))
    (.splitD 1064 (.done 1120 596 [(842,864,0),(1011,1072,0)])
    (.done 1120 596 [(661,670,100),(842,860,90),(1011,1072,0),(1323,1340,101)]))))
    (.splitD 1040 (.done 1123 606 [(736,744,105),(850,893,0),(1020,1091,0)])
    (.done 1123 606 [(669,672,125),(850,883,0),(1020,1091,0),(1338,1344,125)])))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s4824_5011_1088_1280 : BadBox 4824 5011 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1184 (.splitM 4917 (.splitD 1136 (.done 1103 647 [(964,1022,0),(1229,1294,0)])
    (.done 1103 647 [(964,1010,0),(1213,1294,0)]))
    (.splitD 1136 (.splitM 4964 (.done 1110 653 [(983,1033,0),(1260,1305,0)])
    (.splitD 1112 (.done 1113 659 [(832,836,124),(992,1045,0),(1284,1317,0)])
    (.done 1113 659 [(992,1039,0),(1276,1317,0)])))
    (.splitM 4964 (.done 1110 653 [(983,1021,0),(1244,1305,0)])
    (.done 1113 659 [(992,1033,0),(1260,1317,0)]))))
    (.splitM 4917 (.splitD 1232 (.splitM 4870 (.splitD 1208 (.splitM 4847 (.done 1103 638 [(723,729,111),(964,980,95),(1206,1276,0)])
    (.done 1105 641 [(727,732,116),(969,986,94),(1213,1282,0)]))
    (.splitM 4847 (.done 1103 638 [(718,729,97),(964,974,106),(1206,1276,0)])
    (.done 1105 641 [(723,733,100),(969,980,104),(1211,1282,0)])))
    (.splitD 1208 (.done 1106 647 [(974,998,0),(1220,1294,0)])
    (.splitM 4893 (.done 1106 644 [(727,736,102),(974,986,102),(1217,1288,0)])
    (.done 1108 647 [(732,739,108),(978,992,99),(1223,1294,0)]))))
    (.splitM 4870 (.done 1103 641 [(708,733,0),(1206,1282,0)])
    (.splitD 1256 (.done 1106 647 [(722,739,88),(976,986,106),(1217,1294,0)])
    (.done 1106 471 [(541,647,0),(718,739,0),(1217,1294,0)]))))
    (.splitD 1232 (.splitM 4964 (.splitD 1208 (.done 1110 653 [(983,1009,0),(1236,1305,0)])
    (.done 1110 653 [(737,744,108),(983,1003,91),(1229,1305,0)]))
    (.done 1113 659 [(992,1021,0),(1244,1317,0)]))
    (.splitM 4964 (.splitD 1256 (.splitM 4940 (.done 1110 650 [(732,743,98),(983,991,112),(1229,1299,0)])
    (.done 1111 653 [(736,746,100),(988,997,109),(1235,1305,0)]))
    (.done 1110 475 [(546,653,0),(727,746,0),(1229,1305,0)]))
    (.splitD 1256 (.splitM 4987 (.done 1113 656 [(741,749,105),(992,1003,105),(1241,1311,0)])
    (.done 1115 659 [(746,753,108),(997,1009,103),(1246,1317,0)]))
    (.done 1113 479 [(500,502,128),(551,659,0),(736,753,88),(1000,1003,135),(1241,1317,0)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5011_5198_1088_1280 : BadBox 5011 5198 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1184 (.splitM 5104 (.splitD 1136 (.splitM 5057 (.splitD 1112 (.splitM 5034 (.done 1116 588 [(649,662,91),(835,841,115),(1002,1051,0),(1299,1323,93)])
    (.done 1118 591 [(653,665,93),(839,845,115),(1006,1057,0),(1307,1329,95)]))
    (.done 1116 665 [(1002,1051,0),(1291,1329,0)]))
    (.splitD 1112 (.splitM 5080 (.done 1120 593 [(657,667,97),(842,850,108),(1011,1062,0),(1315,1334,99)])
    (.done 1121 596 [(661,670,100),(846,855,106),(1016,1068,0),(1322,1340,100)]))
    (.done 1120 670 [(1011,1062,0),(1307,1340,0)])))
    (.splitM 5057 (.done 1116 665 [(1002,1045,0),(1275,1329,0)])
    (.done 1120 670 [(1011,1056,0),(1291,1340,0)])))
    (.splitD 1136 (.splitM 5151 (.splitD 1112 (.splitM 5127 (.done 1123 599 [(665,673,103),(850,859,106),(1020,1074,0),(1330,1346,103)])
    (.done 1124 601 [(669,676,106),(854,864,103),(1025,1080,0),(1338,1352,106)]))
    (.done 1123 601 [(661,676,88),(856,859,131),(1020,1074,0),(1322,1352,88)]))
    (.splitD 1112 (.done 1126 606 [(673,682,100),(858,874,93),(1030,1091,0),(1346,1364,100)])
    (.splitM 5174 (.done 1126 604 [(669,679,98),(858,864,115),(1030,1080,0),(1338,1358,98)])
    (.done 1128 606 [(673,682,100),(862,869,112),(1034,1086,0),(1346,1364,100)]))))
    (.splitM 5151 (.done 1123 676 [(1020,1068,0),(1306,1352,0)])
    (.done 1126 682 [(1030,1080,0),(1322,1364,0)]))))
    (.splitM 5104 (.splitD 1232 (.splitM 5057 (.done 1116 665 [(1002,1033,0),(1259,1329,0)])
    (.done 1120 670 [(1011,1044,0),(1275,1340,0)]))
    (.splitM 5057 (.splitD 1256 (.done 1116 665 [(751,756,116),(1002,1021,92),(1252,1329,0)])
    (.splitM 5034 (.done 1116 662 [(746,756,100),(1002,1009,115),(1252,1323,0)])
    (.done 1118 665 [(750,759,103),(1006,1015,110),(1258,1329,0)])))
    (.splitD 1256 (.done 1120 670 [(1011,1032,90),(1267,1340,0)])
    (.splitM 5080 (.done 1120 667 [(755,763,106),(1011,1020,110),(1264,1334,0)])
    (.done 1121 670 [(760,766,112),(1016,1026,107),(1270,1340,0)])))))
    (.splitD 1232 (.splitM 5151 (.done 1123 676 [(1020,1056,0),(1290,1352,0)])
    (.done 1126 682 [(1030,1068,0),(1306,1364,0)]))
    (.splitM 5151 (.splitD 1256 (.done 1123 676 [(1020,1044,0),(1282,1352,0)])
    (.done 1123 676 [(764,768,122),(1020,1038,94),(1276,1352,0)]))
    (.splitD 1256 (.done 1126 682 [(1030,1056,0),(1298,1364,0)])
    (.done 1126 682 [(1030,1050,92),(1290,1364,0)]))))))
  decide +kernel
private lemma s4824_5198_1088_1280 : BadBox 4824 5198 1088 1280 := divideM s4824_5011_1088_1280 s5011_5198_1088_1280
private lemma s4824_5198_896_1280 : BadBox 4824 5198 896 1280 := divideD s4824_5198_896_1088 s4824_5198_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5198_5572_896_1088 : BadBox 5198 5572 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 5385 (.splitD 992 (.splitM 5291 (.splitD 944 (.splitM 5244 (.done 1129 550 [(649,658,100),(742,768,0),(866,917,0),(1063,1100,0)])
    (.done 1132 555 [(655,665,97),(749,776,0),(874,925,0),(1075,1110,0)]))
    (.splitM 5244 (.done 1129 550 [(600,612,91),(742,760,87),(866,912,0),(1051,1100,0)])
    (.done 1132 555 [(607,617,96),(749,768,0),(874,921,0),(1063,1110,0)])))
    (.splitD 944 (.splitM 5338 (.done 1135 560 [(661,672,95),(755,783,0),(881,933,0),(1086,1119,0)])
    (.done 1139 565 [(667,678,96),(762,791,0),(889,941,0),(1098,1129,0)]))
    (.splitM 5338 (.done 1135 560 [(614,622,101),(755,775,0),(881,930,0),(1074,1119,0)])
    (.done 1139 565 [(620,624,117),(762,783,0),(889,940,0),(1086,1129,0)]))))
    (.splitM 5291 (.splitD 1040 (.splitM 5244 (.done 1129 612 [(742,752,100),(866,902,0),(1039,1100,0)])
    (.done 1132 617 [(749,760,98),(874,911,0),(1051,1110,0)]))
    (.done 1129 617 [(866,902,0),(1039,1110,0)]))
    (.splitD 1040 (.splitM 5338 (.done 1135 622 [(755,767,96),(881,921,0),(1062,1119,0)])
    (.done 1139 627 [(762,775,95),(889,930,0),(1074,1129,0)]))
    (.done 1135 627 [(881,921,0),(1058,1129,0)]))))
    (.splitD 992 (.splitM 5478 (.splitD 944 (.splitM 5431 (.done 1142 569 [(673,685,94),(769,799,0),(897,948,0),(1110,1138,0)])
    (.splitD 920 (.done 1145 574 [(678,692,91),(775,807,0),(905,956,0),(1127,1147,94)])
    (.done 1145 574 [(678,688,98),(775,803,0),(905,956,0),(1121,1147,88)])))
    (.done 1142 574 [(769,799,0),(897,956,0),(1098,1147,0)]))
    (.splitD 944 (.splitM 5525 (.splitD 920 (.done 1148 526 [(569,579,94),(684,698,91),(782,815,0),(913,964,0),(1139,1157,97)])
    (.done 1148 579 [(684,695,96),(782,811,0),(913,964,0),(1133,1157,90)]))
    (.done 1151 583 [(690,705,89),(789,822,0),(920,972,0),(1145,1166,93)]))
    (.splitM 5525 (.done 1148 579 [(688,691,126),(782,807,0),(913,964,0),(1121,1157,0)])
    (.done 1151 583 [(690,698,104),(789,814,0),(920,972,0),(1133,1166,0)]))))
    (.splitM 5478 (.splitD 1040 (.splitM 5431 (.done 1142 569 [(620,632,92),(769,783,93),(897,939,0),(1086,1138,0)])
    (.done 1145 574 [(627,638,94),(775,791,91),(905,949,0),(1097,1147,0)]))
    (.done 1142 638 [(897,939,0),(1077,1147,0)]))
    (.splitD 1040 (.splitM 5525 (.done 1148 579 [(634,643,99),(782,799,89),(913,958,0),(1109,1157,0)])
    (.done 1151 583 [(640,648,102),(789,806,90),(920,968,0),(1121,1166,0)]))
    (.splitM 5525 (.done 1148 643 [(784,791,110),(913,949,0),(1097,1157,0)])
    (.done 1151 648 [(789,798,104),(920,958,0),(1109,1166,0)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5198_5385_1088_1280 : BadBox 5198 5385 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1184 (.splitM 5291 (.splitD 1136 (.splitM 5244 (.splitD 1112 (.done 1129 612 [(681,684,126),(866,883,92),(1039,1100,0),(1362,1368,126)])
    (.splitM 5221 (.done 1129 609 [(677,685,103),(866,873,112),(1039,1092,0),(1354,1370,103)])
    (.done 1131 612 [(680,688,103),(870,878,109),(1044,1097,0),(1361,1375,106)])))
    (.splitD 1112 (.done 1132 617 [(874,892,91),(1048,1110,0)])
    (.done 1132 617 [(684,694,98),(874,887,98),(1048,1109,0),(1369,1387,101)])))
    (.splitM 5244 (.done 1129 688 [(1039,1091,0),(1338,1375,0)])
    (.splitD 1160 (.done 1132 617 [(680,694,91),(880,883,132),(1048,1103,0),(1361,1387,92)])
    (.done 1132 694 [(1048,1097,0),(1353,1387,0)]))))
    (.splitD 1136 (.done 1135 627 [(692,696,120),(881,911,0),(1058,1129,0),(1385,1392,123)])
    (.splitM 5338 (.splitD 1160 (.splitM 5314 (.done 1135 619 [(688,697,101),(881,887,116),(1058,1109,0),(1377,1393,104)])
    (.done 1137 622 [(692,700,104),(885,892,112),(1062,1115,0),(1384,1399,105)]))
    (.done 1135 622 [(684,700,88),(1058,1109,0),(1369,1399,89)]))
    (.splitD 1160 (.splitM 5361 (.done 1139 625 [(696,703,107),(889,897,109),(1067,1121,0),(1392,1405,109)])
    (.done 1140 627 [(700,706,111),(893,901,110),(1072,1127,0),(1400,1411,113)]))
    (.done 1139 627 [(692,706,91),(1067,1121,0),(1384,1411,92)])))))
    (.splitM 5291 (.splitD 1232 (.splitM 5244 (.splitD 1208 (.done 1129 688 [(1039,1079,0),(1330,1375,0)])
    (.done 1129 688 [(1039,1073,0),(1322,1375,0)]))
    (.splitD 1208 (.done 1132 694 [(1048,1091,0),(1345,1387,0)])
    (.done 1132 694 [(1048,1085,0),(1337,1387,0)])))
    (.splitM 5244 (.splitD 1256 (.done 1129 688 [(1039,1067,0),(1314,1375,0)])
    (.done 1129 688 [(1039,1061,90),(1306,1375,0)]))
    (.splitD 1256 (.splitM 5267 (.done 1132 691 [(1048,1073,0),(1329,1381,0)])
    (.done 1134 694 [(1053,1079,0),(1337,1387,0)]))
    (.splitM 5267 (.done 1132 691 [(1048,1067,93),(1321,1381,0)])
    (.done 1134 694 [(1053,1073,92),(1329,1387,0)])))))
    (.splitD 1232 (.splitM 5338 (.splitD 1208 (.splitM 5314 (.done 1135 697 [(1058,1097,0),(1361,1393,0)])
    (.done 1137 622 [(684,700,88),(1062,1103,0),(1368,1399,88)]))
    (.splitM 5314 (.done 1135 697 [(1058,1091,0),(1353,1393,0)])
    (.done 1137 700 [(1062,1097,0),(1360,1399,0)])))
    (.splitD 1208 (.splitM 5361 (.done 1139 625 [(688,703,89),(1067,1109,0),(1376,1405,90)])
    (.done 1140 627 [(692,706,91),(1072,1115,0),(1384,1411,92)]))
    (.splitM 5361 (.done 1139 703 [(1067,1103,0),(1368,1405,0)])
    (.done 1140 706 [(1072,1109,0),(1376,1411,0)]))))
    (.splitM 5338 (.splitD 1256 (.done 1135 467 [(529,700,0),(1058,1091,0),(1345,1399,0)])
    (.splitM 5314 (.done 1135 697 [(1058,1079,91),(1337,1393,0)])
    (.done 1137 700 [(1062,1085,89),(1344,1399,0)])))
    (.splitD 1256 (.splitM 5361 (.done 1139 469 [(533,703,0),(1067,1097,0),(1360,1405,0)])
    (.done 1140 471 [(488,490,127),(536,706,0),(1072,1103,0),(1368,1411,0)]))
    (.splitM 5361 (.done 1139 703 [(1067,1091,89),(1352,1405,0)])
    (.done 1140 471 [(510,512,128),(536,706,0),(1072,1097,0),(1360,1411,0)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5385_5572_1088_1184 : BadBox 5385 5572 1088 1184 := by
  apply plan_sound _ _ _ _
    (.splitM 5478 (.splitD 1136 (.done 1142 638 [(897,930,0),(1077,1147,0)])
    (.splitM 5431 (.splitD 1160 (.done 1142 632 [(704,708,120),(897,911,97),(1077,1138,0),(1408,1416,120)])
    (.done 1142 632 [(700,711,97),(904,906,142),(1077,1132,0),(1400,1422,97)]))
    (.splitD 1160 (.done 1145 638 [(905,920,96),(1086,1147,0)])
    (.splitM 5454 (.done 1145 635 [(707,714,107),(905,910,121),(1086,1138,0),(1415,1428,109)])
    (.done 1146 638 [(711,717,111),(909,915,117),(1090,1144,0),(1423,1434,113)])))))
    (.splitD 1136 (.done 1148 648 [(913,948,0),(1095,1166,0)])
    (.splitM 5525 (.done 1148 643 [(715,720,115),(913,929,94),(1095,1157,0),(1431,1440,118)])
    (.done 1151 648 [(920,939,91),(1105,1166,0)]))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5385_5572_1184_1280 : BadBox 5385 5572 1184 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 5478 (.splitD 1232 (.splitM 5431 (.splitD 1208 (.done 1142 632 [(696,711,90),(1077,1126,0),(1392,1422,90)])
    (.splitM 5408 (.done 1142 630 [(692,708,88),(1077,1114,0),(1384,1416,0)])
    (.done 1143 632 [(696,711,90),(1081,1120,0),(1392,1422,90)])))
    (.splitD 1208 (.done 1145 638 [(703,717,91),(1086,1138,0),(1407,1434,92)])
    (.splitM 5454 (.done 1145 635 [(699,714,90),(1086,1126,0),(1399,1428,90)])
    (.done 1146 638 [(703,717,91),(1090,1132,0),(1407,1434,92)]))))
    (.splitM 5431 (.splitD 1256 (.splitM 5408 (.done 1142 708 [(1077,1108,0),(1376,1416,0)])
    (.done 1143 711 [(1081,1114,0),(1384,1422,0)]))
    (.done 1142 474 [(538,711,0),(1077,1108,0),(1368,1422,0)]))
    (.splitD 1256 (.splitM 5454 (.splitD 1244 (.done 1145 714 [(1086,1120,0),(1395,1428,0)])
    (.done 1145 714 [(1086,1117,0),(1391,1428,0)]))
    (.splitD 1244 (.done 1146 638 [(701,717,88),(1090,1126,0),(1403,1434,89)])
    (.splitM 5466 (.done 1146 636 [(699,716,87),(1090,1120,0),(1399,1431,0)])
    (.done 1147 638 [(701,717,88),(1093,1123,0),(1403,1434,89)]))))
    (.splitM 5454 (.done 1145 476 [(543,714,0),(1086,1114,0),(1383,1428,0)])
    (.done 1146 478 [(545,717,0),(1090,1120,0),(1391,1434,0)])))))
    (.splitD 1232 (.splitM 5525 (.splitD 1208 (.done 1148 643 [(711,723,95),(1095,1150,0),(1423,1446,96)])
    (.splitM 5501 (.done 1148 640 [(707,720,93),(1095,1138,0),(1415,1440,94)])
    (.done 1149 643 [(711,723,95),(1100,1144,0),(1423,1446,96)])))
    (.splitD 1208 (.done 1151 648 [(719,729,100),(928,929,158),(1105,1161,0),(1439,1457,102)])
    (.done 1151 648 [(715,729,92),(1105,1155,0),(1431,1457,93)])))
    (.splitM 5525 (.splitD 1256 (.splitM 5501 (.splitD 1244 (.done 1148 640 [(705,720,90),(1095,1132,0),(1411,1440,91)])
    (.splitM 5489 (.done 1148 639 [(703,719,88),(1095,1126,0),(1407,1437,90)])
    (.done 1148 640 [(705,720,90),(1097,1129,0),(1411,1440,91)])))
    (.splitD 1244 (.done 1149 643 [(709,723,92),(1100,1138,0),(1419,1446,92)])
    (.done 1149 643 [(707,723,88),(1100,1135,0),(1415,1446,89)])))
    (.splitM 5501 (.splitD 1268 (.done 1148 480 [(500,501,144),(547,720,0),(1095,1126,0),(1403,1440,0)])
    (.done 1148 480 [(547,720,0),(1095,1123,0),(1399,1440,0)]))
    (.splitD 1268 (.splitM 5513 (.done 1149 481 [(500,502,128),(550,641,0),(705,722,87),(1100,1129,0),(1411,1443,88)])
    (.done 1150 482 [(501,503,128),(551,643,0),(707,723,88),(1102,1132,0),(1415,1446,89)]))
    (.done 1149 482 [(550,723,0),(1100,1129,0),(1407,1446,0)]))))
    (.splitD 1256 (.splitM 5548 (.done 1151 645 [(711,726,90),(1105,1143,0),(1423,1451,92)])
    (.done 1152 648 [(715,729,92),(1109,1149,0),(1430,1457,93)]))
    (.splitM 5548 (.splitD 1268 (.splitM 5536 (.done 1151 483 [(502,504,128),(552,644,0),(709,724,90),(1105,1134,0),(1419,1448,91)])
    (.done 1151 645 [(711,726,90),(1107,1137,0),(1422,1451,91)]))
    (.done 1151 484 [(552,726,0),(1105,1134,0),(1415,1451,0)]))
    (.splitD 1268 (.splitM 5560 (.done 1152 647 [(713,727,92),(1109,1140,0),(1426,1454,92)])
    (.done 1153 648 [(715,729,92),(1112,1143,0),(1430,1457,93)]))
    (.splitM 5560 (.done 1152 485 [(554,647,0),(711,727,89),(1109,1137,0),(1422,1454,0)])
    (.done 1153 486 [(506,507,144),(556,648,0),(713,729,89),(1112,1140,0),(1426,1457,89)]))))))))
  decide +kernel
private lemma s5385_5572_1088_1280 : BadBox 5385 5572 1088 1280 := divideD s5385_5572_1088_1184 s5385_5572_1184_1280
private lemma s5198_5572_1088_1280 : BadBox 5198 5572 1088 1280 := divideM s5198_5385_1088_1280 s5385_5572_1088_1280
private lemma s5198_5572_896_1280 : BadBox 5198 5572 896 1280 := divideD s5198_5572_896_1088 s5198_5572_1088_1280
private lemma s4824_5572_896_1280 : BadBox 4824 5572 896 1280 := divideM s4824_5198_896_1280 s5198_5572_896_1280
private lemma s4824_5572_512_1280 : BadBox 4824 5572 512 1280 := divideD s4824_5572_512_896 s4824_5572_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5572_6320_512_896 : BadBox 5572 6320 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 5946 (.splitD 704 (.done 1154 886 [])
    (.splitM 5759 (.splitD 800 (.done 1154 860 [(954,1003,0)])
    (.splitM 5665 (.done 1154 846 [(935,987,0)])
    (.done 1160 860 [(953,1003,0)])))
    (.splitD 800 (.splitM 5852 (.done 1165 873 [(991,1018,0)])
    (.done 1171 886 [(1010,1034,0)]))
    (.splitM 5852 (.done 1165 873 [(972,1018,0)])
    (.splitD 848 (.done 1171 517 [(585,886,0),(1000,1034,0)])
    (.done 1171 564 [(592,595,123),(650,886,0),(991,1034,0)]))))))
    (.splitD 704 (.done 1177 940 [])
    (.splitM 6133 (.splitD 800 (.splitM 6039 (.done 1177 900 [(1029,1050,91)])
    (.done 1182 913 [(1047,1056,110)]))
    (.splitM 6039 (.splitD 848 (.splitM 5992 (.done 1177 521 [(544,545,146),(594,606,91),(660,893,0),(1019,1042,89)])
    (.done 1179 900 [(1028,1050,90)]))
    (.splitM 5992 (.done 1177 521 [(561,568,102),(594,600,107),(660,675,88),(743,772,0),(849,893,0),(1010,1042,0)])
    (.done 1179 525 [(566,573,102),(599,606,103),(665,681,87),(749,779,0),(856,900,0),(1019,1050,0)])))
    (.splitD 848 (.splitM 6086 (.done 1182 906 [(1038,1057,93)])
    (.done 1185 913 [(1047,1065,95)]))
    (.splitM 6086 (.done 1182 529 [(571,576,110),(603,611,101),(671,687,87),(754,785,0),(862,906,0),(1028,1057,0)])
    (.done 1185 533 [(608,616,101),(676,792,0),(869,913,0),(1038,1065,0)])))))
    (.splitD 800 (.done 1188 940 [])
    (.splitM 6226 (.splitD 848 (.splitM 6179 (.done 1188 920 [(1057,1073,98)])
    (.done 1190 926 [(1066,1081,99)]))
    (.splitM 6179 (.done 1188 537 [(613,621,101),(681,920,0),(1047,1073,0)])
    (.done 1190 541 [(617,626,98),(686,926,0),(1056,1081,0)])))
    (.splitD 848 (.splitM 6273 (.done 1193 817 [(896,933,0),(1075,1089,101)])
    (.done 1196 822 [(904,940,0),(1085,1096,107)]))
    (.splitM 6273 (.done 1193 545 [(622,632,96),(691,933,0),(1066,1089,90)])
    (.done 1196 548 [(627,637,96),(697,940,0),(1075,1096,92)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5572_5946_896_1088 : BadBox 5572 5946 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 5759 (.splitD 992 (.splitM 5665 (.splitD 944 (.splitM 5618 (.done 1154 534 [(578,588,95),(696,712,88),(796,830,0),(928,979,0),(1157,1175,97)])
    (.done 1157 539 [(584,593,97),(702,718,88),(802,838,0),(936,987,0),(1168,1185,98)]))
    (.splitM 5618 (.done 1154 588 [(696,705,101),(796,822,0),(928,979,0),(1145,1175,0)])
    (.done 1157 593 [(702,711,101),(802,830,0),(936,987,0),(1156,1185,0)])))
    (.splitD 944 (.splitM 5712 (.done 1160 543 [(590,597,103),(708,725,87),(809,846,0),(944,995,0),(1180,1194,103)])
    (.done 1163 547 [(596,600,116),(714,732,0),(816,854,0),(953,1003,0),(1192,1200,116)]))
    (.splitM 5712 (.splitD 968 (.done 1160 543 [(587,597,95),(708,718,99),(809,838,0),(944,995,0),(1174,1194,95)])
    (.done 1160 597 [(712,715,127),(809,834,0),(944,995,0),(1168,1194,89)]))
    (.splitD 968 (.done 1163 547 [(593,602,98),(714,725,97),(816,846,0),(952,1003,0),(1186,1203,99)])
    (.done 1163 602 [(714,721,107),(816,842,0),(952,1003,0),(1180,1203,92)])))))
    (.splitM 5665 (.splitD 1040 (.done 1154 593 [(647,648,150),(796,822,0),(928,986,0),(1133,1185,0)])
    (.splitM 5618 (.done 1154 588 [(640,653,91),(796,806,102),(928,967,0),(1121,1175,0)])
    (.done 1157 593 [(647,658,95),(802,814,98),(936,977,0),(1132,1185,0)])))
    (.splitD 1040 (.done 1160 602 [(809,838,0),(944,1003,0),(1156,1203,0)])
    (.splitM 5712 (.done 1160 597 [(653,664,95),(809,822,96),(944,986,0),(1144,1194,0)])
    (.done 1163 602 [(660,669,100),(816,830,95),(952,995,0),(1156,1203,0)])))))
    (.splitD 992 (.splitM 5852 (.splitD 944 (.done 1165 556 [(640,652,93),(719,745,0),(822,869,0),(963,1018,0)])
    (.splitM 5805 (.splitD 968 (.done 1165 551 [(598,607,98),(719,731,95),(822,853,0),(959,1011,0),(1197,1213,100)])
    (.done 1165 607 [(719,728,102),(822,849,0),(959,1011,0),(1191,1213,93)]))
    (.done 1168 556 [(601,611,95),(725,738,94),(829,861,0),(967,1018,0),(1203,1222,97)])))
    (.splitD 944 (.done 1171 564 [(650,664,90),(731,758,0),(836,885,0),(981,1034,0)])
    (.splitM 5899 (.done 1171 560 [(607,616,98),(731,745,92),(836,869,0),(975,1026,0),(1215,1231,101)])
    (.done 1174 564 [(613,621,101),(737,752,91),(842,877,0),(983,1034,0),(1226,1241,102)]))))
    (.splitM 5852 (.splitD 1040 (.done 1165 611 [(822,853,0),(959,1018,0),(1179,1222,0)])
    (.splitM 5805 (.done 1165 607 [(667,672,114),(822,837,93),(959,1005,0),(1167,1213,0)])
    (.done 1168 611 [(829,845,92),(967,1014,0),(1179,1222,0)])))
    (.splitD 1040 (.splitM 5899 (.done 1171 616 [(736,738,137),(836,861,0),(975,1026,0),(1203,1231,0)])
    (.splitD 1016 (.done 1174 564 [(610,621,94),(737,745,105),(842,869,0),(983,1034,0),(1220,1241,95)])
    (.done 1174 621 [(842,865,0),(983,1034,0),(1214,1241,89)])))
    (.splitM 5899 (.done 1171 616 [(836,853,91),(975,1023,0),(1191,1231,0)])
    (.done 1174 621 [(842,861,89),(983,1033,0),(1202,1241,0)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5572_5946_1088_1280 : BadBox 5572 5946 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 5759 (.splitD 1184 (.done 1154 669 [(928,986,0),(1114,1203,0)])
    (.splitM 5665 (.splitD 1232 (.splitM 5618 (.splitD 1208 (.done 1154 653 [(727,732,116),(928,938,105),(1114,1173,0),(1454,1464,116)])
    (.done 1154 653 [(723,735,95),(1114,1167,0),(1446,1469,96)]))
    (.splitD 1208 (.done 1157 658 [(936,948,101),(1123,1185,0)])
    (.done 1157 658 [(731,741,100),(1123,1179,0),(1462,1481,101)])))
    (.splitM 5618 (.splitD 1256 (.splitM 5595 (.done 1154 651 [(719,732,94),(1114,1155,0),(1438,1463,94)])
    (.done 1155 653 [(723,735,95),(1119,1161,0),(1446,1469,96)]))
    (.splitM 5595 (.splitD 1268 (.done 1154 651 [(717,732,90),(1114,1149,0),(1434,1463,91)])
    (.splitM 5583 (.done 1154 487 [(506,508,128),(557,649,0),(715,730,90),(1114,1143,0),(1430,1460,90)])
    (.done 1154 651 [(717,732,90),(1116,1146,0),(1434,1463,91)])))
    (.splitD 1268 (.done 1155 653 [(721,735,92),(1119,1155,0),(1442,1469,93)])
    (.splitM 5606 (.done 1155 652 [(719,733,92),(1119,1149,0),(1438,1466,92)])
    (.done 1156 653 [(721,735,92),(1121,1152,0),(1442,1469,93)])))))
    (.splitD 1256 (.splitM 5641 (.done 1157 656 [(727,738,98),(1123,1167,0),(1454,1475,99)])
    (.done 1158 658 [(730,741,98),(1128,1173,0),(1461,1481,100)]))
    (.splitM 5641 (.splitD 1268 (.done 1157 656 [(725,738,94),(1123,1161,0),(1450,1475,95)])
    (.done 1157 656 [(723,738,90),(1123,1158,0),(1446,1475,91)]))
    (.done 1158 658 [(726,741,91),(1128,1167,0),(1453,1481,92)])))))
    (.splitD 1232 (.splitM 5712 (.done 1160 664 [(738,744,112),(944,957,100),(1133,1194,0),(1477,1488,114)])
    (.done 1163 669 [(952,967,97),(1142,1203,0)]))
    (.splitM 5712 (.splitD 1256 (.done 1160 664 [(734,746,96),(1133,1184,0),(1469,1492,97)])
    (.splitM 5688 (.done 1160 661 [(730,743,94),(1133,1172,0),(1461,1486,95)])
    (.done 1161 664 [(734,746,96),(1137,1178,0),(1469,1492,97)])))
    (.splitD 1256 (.done 1163 669 [(742,752,100),(1142,1196,0),(1485,1504,101)])
    (.splitM 5735 (.done 1163 666 [(738,749,98),(1142,1184,0),(1477,1498,99)])
    (.done 1164 669 [(742,752,100),(1147,1190,0),(1485,1504,101)])))))))
    (.splitD 1184 (.splitM 5852 (.done 1165 679 [(832,837,119),(959,1004,0),(1151,1222,0)])
    (.splitD 1136 (.splitM 5899 (.done 1171 616 [(673,684,96),(836,845,105),(975,1014,0),(1179,1231,0)])
    (.done 1174 621 [(680,690,98),(842,853,101),(983,1023,0),(1190,1241,0)]))
    (.done 1171 690 [(975,1014,0),(1170,1241,0)])))
    (.splitM 5852 (.splitD 1232 (.done 1165 679 [(959,985,0),(1151,1222,0)])
    (.splitM 5805 (.done 1165 674 [(746,758,96),(1151,1208,0),(1493,1516,97)])
    (.done 1168 679 [(754,764,101),(1161,1219,0),(1508,1527,102)])))
    (.splitD 1232 (.done 1171 690 [(975,1004,0),(1170,1241,0)])
    (.splitM 5899 (.done 1171 684 [(762,768,112),(976,985,109),(1170,1231,0),(1524,1536,112)])
    (.done 1174 690 [(983,994,104),(1179,1241,0)]))))))
  decide +kernel
private lemma s5572_5946_896_1280 : BadBox 5572 5946 896 1280 := divideD s5572_5946_896_1088 s5572_5946_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5946_6320_896_1088 : BadBox 5946 6320 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 6133 (.splitD 992 (.splitM 6039 (.splitD 944 (.done 1177 573 [(660,675,88),(743,772,0),(849,900,0),(1000,1050,0)])
    (.done 1177 573 [(619,624,112),(743,765,0),(849,892,0),(991,1050,0),(1238,1248,112)]))
    (.splitD 944 (.done 1182 581 [(671,687,87),(754,785,0),(862,913,0),(1019,1065,0)])
    (.done 1182 581 [(754,778,0),(862,908,0),(1009,1065,0)])))
    (.splitM 6039 (.splitD 1040 (.splitM 5992 (.splitD 1016 (.done 1177 568 [(616,625,98),(743,751,105),(849,876,0),(991,1042,0),(1232,1250,98)])
    (.done 1177 625 [(849,872,0),(991,1042,0),(1226,1250,92)]))
    (.splitD 1016 (.done 1179 573 [(622,630,101),(749,758,103),(856,884,0),(998,1050,0),(1244,1259,103)])
    (.done 1179 573 [(619,630,94),(856,880,0),(998,1050,0),(1238,1259,95)])))
    (.splitM 5992 (.done 1177 625 [(849,868,89),(991,1042,0),(1214,1250,0)])
    (.done 1179 630 [(856,876,88),(998,1050,0),(1226,1259,0)])))
    (.splitD 1040 (.splitM 6086 (.splitD 1016 (.done 1182 577 [(627,635,101),(754,765,98),(862,892,0),(1006,1057,0),(1255,1269,105)])
    (.done 1182 577 [(624,635,94),(760,761,154),(862,888,0),(1006,1057,0),(1249,1269,96)]))
    (.done 1185 581 [(630,639,99),(760,771,99),(869,900,0),(1014,1065,0),(1261,1278,100)]))
    (.splitM 6086 (.done 1182 635 [(862,884,0),(1006,1057,0),(1237,1269,0)])
    (.done 1185 639 [(869,892,0),(1014,1065,0),(1249,1278,0)])))))
    (.splitD 992 (.splitM 6226 (.splitD 944 (.splitM 6179 (.done 1188 537 [(576,585,97),(681,693,94),(766,792,0),(876,920,0),(1037,1073,0)])
    (.done 1190 541 [(581,590,97),(686,699,92),(772,798,0),(882,926,0),(1047,1081,0)]))
    (.done 1188 590 [(688,693,114),(766,792,0),(876,923,0),(1028,1081,0)]))
    (.splitD 944 (.splitM 6273 (.done 1193 545 [(586,594,100),(691,705,91),(778,805,0),(889,933,0),(1056,1089,0)])
    (.done 1196 548 [(592,598,107),(697,710,93),(784,812,0),(896,940,0),(1065,1096,0)]))
    (.splitM 6273 (.done 1193 594 [(691,699,104),(778,798,0),(889,931,0),(1046,1089,0)])
    (.done 1196 598 [(697,704,107),(784,805,0),(896,939,0),(1056,1096,0)]))))
    (.splitM 6226 (.splitD 1040 (.splitM 6179 (.done 1188 585 [(636,644,102),(766,778,97),(876,908,0),(1022,1073,0),(1273,1287,105)])
    (.done 1190 590 [(642,648,109),(772,785,95),(882,915,0),(1029,1081,0),(1284,1296,109)]))
    (.splitM 6179 (.done 1188 644 [(876,900,0),(1022,1073,0),(1261,1287,91)])
    (.done 1190 649 [(882,907,0),(1029,1081,0),(1272,1297,92)])))
    (.splitD 1040 (.done 1193 598 [(778,798,0),(889,931,0),(1037,1096,0)])
    (.splitM 6273 (.done 1193 594 [(642,653,95),(784,785,154),(889,915,0),(1037,1089,0),(1284,1306,95)])
    (.splitD 1064 (.done 1196 598 [(651,658,105),(784,791,110),(896,923,0),(1045,1096,0),(1302,1316,105)])
    (.done 1196 598 [(648,658,97),(896,919,0),(1045,1096,0),(1296,1316,97)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s5946_6320_1088_1280 : BadBox 5946 6320 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 6133 (.splitD 1184 (.splitM 6039 (.splitD 1136 (.splitM 5992 (.done 1177 625 [(687,695,104),(849,860,101),(991,1032,0),(1202,1250,0)])
    (.done 1179 630 [(693,696,126),(856,868,99),(998,1042,0),(1214,1259,0)]))
    (.done 1177 700 [(991,1032,0),(1190,1259,0)]))
    (.splitD 1136 (.splitM 6086 (.done 1182 635 [(862,876,96),(1006,1051,0),(1225,1269,0)])
    (.done 1185 639 [(869,884,95),(1014,1061,0),(1237,1278,0)]))
    (.done 1182 710 [(1006,1051,0),(1213,1278,0)])))
    (.splitM 6039 (.done 1177 700 [(991,1023,0),(1189,1259,0)])
    (.done 1182 710 [(1006,1041,0),(1207,1278,0)])))
    (.splitD 1184 (.splitM 6226 (.splitD 1136 (.splitM 6179 (.done 1188 644 [(876,892,93),(1022,1070,0),(1249,1287,0)])
    (.done 1190 649 [(882,899,92),(1029,1079,0),(1260,1297,0)]))
    (.splitM 6179 (.done 1188 644 [(707,715,104),(880,884,125),(1022,1060,0),(1237,1287,0)])
    (.done 1190 649 [(713,720,107),(882,891,107),(1029,1070,0),(1248,1297,0)])))
    (.splitD 1136 (.splitM 6273 (.done 1193 653 [(889,907,91),(1037,1089,0),(1272,1306,0)])
    (.splitD 1112 (.done 1196 658 [(896,915,90),(1045,1096,0),(1290,1316,91)])
    (.done 1196 658 [(896,911,95),(1045,1093,0),(1284,1316,0)])))
    (.splitM 6273 (.done 1193 653 [(889,899,104),(1037,1079,0),(1260,1306,0)])
    (.done 1196 658 [(896,907,102),(1045,1088,0),(1272,1316,0)]))))
    (.splitM 6226 (.done 1188 721 [(1022,1060,0),(1226,1297,0)])
    (.splitD 1232 (.splitM 6273 (.done 1193 653 [(713,726,93),(1037,1069,0),(1248,1306,0)])
    (.done 1196 658 [(720,731,97),(1045,1079,0),(1260,1316,0)]))
    (.splitM 6273 (.done 1193 726 [(1037,1060,89),(1245,1306,0)])
    (.done 1196 731 [(1045,1069,88),(1254,1316,0)]))))))
  decide +kernel
private lemma s5946_6320_896_1280 : BadBox 5946 6320 896 1280 := divideD s5946_6320_896_1088 s5946_6320_1088_1280
private lemma s5572_6320_896_1280 : BadBox 5572 6320 896 1280 := divideM s5572_5946_896_1280 s5946_6320_896_1280
private lemma s5572_6320_512_1280 : BadBox 5572 6320 512 1280 := divideD s5572_6320_512_896 s5572_6320_896_1280
private lemma s4824_6320_512_1280 : BadBox 4824 6320 512 1280 := divideM s4824_5572_512_1280 s5572_6320_512_1280
private lemma s3328_6320_512_1280 : BadBox 3328 6320 512 1280 := divideM s3328_4824_512_1280 s4824_6320_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s6320_7068_512_896 : BadBox 6320 7068 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 6694 (.splitD 704 (.done 1198 960 [])
    (.splitM 6507 (.splitD 800 (.done 1198 967 [])
    (.splitM 6413 (.splitD 848 (.done 1198 953 [(1094,1104,109)])
    (.splitM 6366 (.done 1198 552 [(632,642,97),(702,946,0),(1084,1104,93)])
    (.done 1201 556 [(636,647,95),(707,953,0),(1094,1112,96)])))
    (.splitD 848 (.done 1204 521 [(583,967,0)])
    (.splitM 6460 (.done 1204 560 [(641,652,95),(712,960,0),(1103,1120,97)])
    (.done 1206 521 [(556,564,99),(646,658,93),(717,845,0),(927,967,0),(1112,1128,99)])))))
    (.splitD 800 (.done 1209 993 [])
    (.splitM 6600 (.splitD 848 (.done 1209 857 [(943,980,0)])
    (.splitM 6553 (.done 1209 524 [(561,568,102),(592,597,111),(650,663,91),(723,852,0),(935,973,0),(1122,1135,104)])
    (.splitD 872 (.done 1211 528 [(595,601,107),(655,668,91),(728,857,0),(946,980,0)])
    (.done 1211 528 [(565,572,102),(655,665,97),(728,855,0),(942,980,0),(1131,1143,106)]))))
    (.splitD 848 (.done 1214 869 [(958,993,0)])
    (.splitM 6647 (.done 1214 531 [(570,576,106),(600,606,107),(660,673,92),(733,863,0),(950,987,0),(1140,1151,108)])
    (.done 1216 535 [(575,576,147),(604,611,104),(664,678,90),(738,869,0),(958,993,0),(1150,1152,147)])))))))
    (.splitD 704 (.done 1219 916 [])
    (.splitM 6881 (.done 1219 1020 [])
    (.done 1229 1047 []))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s6320_6694_896_1088 : BadBox 6320 6694 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 6507 (.splitD 992 (.splitM 6413 (.splitD 944 (.splitM 6366 (.done 1198 552 [(597,600,123),(702,716,91),(790,818,0),(902,946,0),(1075,1104,0)])
    (.done 1201 556 [(640,642,134),(707,722,90),(795,825,0),(909,953,0),(1084,1112,0)]))
    (.splitM 6366 (.done 1198 602 [(702,710,104),(790,812,0),(902,946,0),(1065,1104,0)])
    (.done 1201 556 [(597,607,95),(707,716,102),(795,818,0),(909,953,0),(1074,1112,0)])))
    (.splitD 944 (.splitM 6460 (.done 1204 560 [(641,647,109),(712,728,89),(801,832,0),(916,960,0),(1093,1120,0)])
    (.done 1206 564 [(646,652,109),(717,734,87),(807,839,0),(922,967,0),(1103,1128,88)]))
    (.splitM 6460 (.done 1204 560 [(602,611,98),(712,722,99),(801,825,0),(916,960,0),(1084,1120,0)])
    (.done 1206 564 [(607,615,101),(717,728,97),(807,832,0),(922,967,0),(1093,1128,0)]))))
    (.splitM 6413 (.splitD 1040 (.done 1198 607 [(790,811,0),(902,947,0),(1056,1112,0)])
    (.splitM 6366 (.splitD 1064 (.done 1198 602 [(657,660,125),(790,798,107),(902,931,0),(1053,1104,0),(1314,1320,125)])
    (.done 1198 602 [(654,663,100),(902,927,0),(1053,1104,0),(1308,1325,101)]))
    (.splitD 1064 (.done 1201 607 [(795,805,102),(909,939,0),(1061,1112,0)])
    (.done 1201 607 [(659,667,103),(909,935,0),(1061,1112,0),(1319,1334,104)]))))
    (.splitD 1040 (.done 1204 615 [(801,825,0),(916,962,0),(1074,1128,0)])
    (.splitM 6460 (.done 1204 611 [(665,672,106),(801,811,102),(916,946,0),(1068,1120,0),(1331,1344,108)])
    (.done 1206 615 [(671,672,151),(807,818,100),(922,954,0),(1076,1128,0),(1343,1344,167)])))))
    (.splitD 992 (.splitM 6600 (.splitD 944 (.splitM 6553 (.done 1209 568 [(650,657,105),(723,740,88),(813,845,0),(929,973,0),(1112,1135,90)])
    (.done 1211 572 [(655,663,102),(728,745,88),(819,852,0),(936,980,0),(1121,1143,92)]))
    (.splitM 6553 (.done 1209 568 [(612,619,104),(723,734,97),(813,838,0),(929,973,0),(1103,1135,0)])
    (.done 1211 572 [(617,624,104),(728,739,98),(819,845,0),(936,980,0),(1112,1143,0)])))
    (.splitD 944 (.splitM 6647 (.done 1214 576 [(660,668,103),(733,751,87),(825,859,0),(942,987,0),(1131,1151,94)])
    (.done 1216 580 [(664,673,100),(738,865,0),(950,993,0),(1140,1159,95)]))
    (.splitM 6647 (.done 1214 576 [(623,624,149),(733,745,96),(825,852,0),(942,987,0),(1121,1151,0)])
    (.done 1216 580 [(738,751,94),(830,858,0),(949,993,0),(1131,1159,0)]))))
    (.splitM 6600 (.done 1209 624 [(813,838,0),(929,978,0),(1084,1143,0)])
    (.splitD 1040 (.splitM 6647 (.done 1214 628 [(736,739,128),(825,845,87),(942,986,0),(1112,1151,0)])
    (.done 1216 580 [(623,632,99),(738,745,108),(830,852,0),(949,993,0),(1121,1159,0)]))
    (.done 1214 632 [(825,845,87),(942,985,0),(1102,1159,0)])))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s6320_6694_1088_1280 : BadBox 6320 6694 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 6507 (.splitD 1184 (.splitM 6413 (.splitD 1136 (.splitM 6366 (.splitD 1112 (.done 1198 602 [(651,663,93),(902,923,88),(1053,1104,0),(1302,1325,94)])
    (.done 1198 663 [(902,919,93),(1053,1102,0),(1296,1325,89)]))
    (.splitD 1112 (.done 1201 607 [(656,667,95),(909,931,0),(1061,1112,0),(1313,1334,96)])
    (.done 1201 667 [(909,927,91),(1061,1112,0),(1307,1334,91)])))
    (.splitM 6366 (.done 1198 663 [(902,915,99),(1053,1098,0),(1284,1325,0)])
    (.done 1201 667 [(909,923,97),(1061,1107,0),(1295,1334,0)])))
    (.splitD 1136 (.splitM 6460 (.splitD 1112 (.done 1204 611 [(662,672,98),(916,938,0),(1068,1120,0),(1325,1344,99)])
    (.done 1204 672 [(916,934,92),(1068,1120,0),(1319,1344,92)]))
    (.done 1206 615 [(665,677,94),(922,946,0),(1076,1128,0),(1331,1353,96)]))
    (.splitM 6460 (.done 1204 672 [(916,930,97),(1068,1116,0),(1307,1344,0)])
    (.splitD 1160 (.done 1206 677 [(922,938,94),(1076,1126,0),(1325,1353,90)])
    (.done 1206 677 [(922,934,101),(1076,1121,0),(1319,1353,0)])))))
    (.splitM 6413 (.splitD 1232 (.splitM 6366 (.done 1198 663 [(726,736,100),(1053,1088,0),(1272,1325,0)])
    (.done 1201 667 [(733,741,105),(1061,1097,0),(1283,1334,0)]))
    (.splitM 6366 (.done 1198 736 [(1053,1078,0),(1264,1325,0)])
    (.done 1201 667 [(726,741,91),(1061,1088,0),(1273,1334,0)])))
    (.splitD 1232 (.done 1204 677 [(740,744,121),(928,930,142),(1068,1116,0),(1295,1353,0)])
    (.splitM 6460 (.done 1204 672 [(733,747,92),(1068,1097,0),(1283,1344,0)])
    (.done 1206 677 [(740,752,96),(1076,1107,0),(1295,1353,0)])))))
    (.splitD 1184 (.splitM 6600 (.splitD 1136 (.splitM 6553 (.done 1209 619 [(671,681,98),(929,954,0),(1084,1135,0),(1342,1362,98)])
    (.done 1211 624 [(677,686,101),(936,962,0),(1092,1143,0),(1354,1372,101)]))
    (.splitM 6553 (.splitD 1160 (.done 1209 681 [(929,946,93),(1084,1135,0),(1336,1362,92)])
    (.done 1209 681 [(929,942,99),(1084,1130,0),(1330,1362,0)]))
    (.splitD 1160 (.done 1211 624 [(674,686,94),(936,954,92),(1092,1143,0),(1348,1372,94)])
    (.splitM 6576 (.done 1211 684 [(936,946,106),(1092,1135,0),(1342,1367,93)])
    (.done 1212 624 [(674,686,94),(939,950,103),(1096,1140,0),(1348,1372,94)])))))
    (.splitD 1136 (.splitM 6647 (.done 1214 628 [(683,691,103),(942,970,0),(1100,1151,0),(1366,1381,105)])
    (.done 1216 632 [(688,695,107),(832,838,115),(949,977,0),(1107,1159,0),(1377,1390,108)]))
    (.splitM 6647 (.splitD 1160 (.done 1214 628 [(680,691,96),(942,962,90),(1100,1151,0),(1360,1381,97)])
    (.splitM 6623 (.done 1214 626 [(677,688,96),(942,954,102),(1100,1144,0),(1354,1376,96)])
    (.done 1215 628 [(679,691,94),(946,958,102),(1103,1149,0),(1359,1381,96)])))
    (.splitD 1160 (.done 1216 632 [(685,695,98),(949,969,90),(1107,1159,0),(1371,1390,100)])
    (.splitM 6670 (.done 1216 630 [(682,693,96),(949,961,102),(1107,1154,0),(1365,1386,97)])
    (.done 1217 632 [(685,695,98),(952,965,100),(1111,1158,0),(1371,1390,100)]))))))
    (.splitM 6600 (.splitD 1232 (.splitM 6553 (.done 1209 681 [(929,938,108),(1084,1125,0),(1318,1362,0)])
    (.done 1211 686 [(936,946,106),(1092,1135,0),(1330,1372,0)]))
    (.splitM 6553 (.done 1209 681 [(746,757,98),(1084,1116,0),(1306,1362,0)])
    (.done 1211 686 [(753,762,103),(1092,1125,0),(1318,1372,0)])))
    (.splitD 1232 (.splitM 6647 (.splitD 1208 (.done 1214 691 [(942,954,102),(1100,1144,0),(1348,1381,0)])
    (.done 1214 691 [(1100,1139,0),(1342,1381,0)]))
    (.splitD 1208 (.splitM 6670 (.done 1216 693 [(949,957,111),(1107,1149,0),(1359,1386,91)])
    (.done 1217 695 [(952,961,108),(1111,1154,0),(1365,1390,93)]))
    (.done 1216 695 [(952,957,122),(1107,1149,0),(1353,1390,0)])))
    (.splitM 6647 (.done 1214 691 [(760,767,109),(1100,1135,0),(1330,1381,0)])
    (.done 1216 695 [(766,768,138),(1107,1144,0),(1341,1390,0)]))))))
  decide +kernel
private lemma s6320_6694_896_1280 : BadBox 6320 6694 896 1280 := divideD s6320_6694_896_1088 s6320_6694_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s6694_7068_896_1088 : BadBox 6694 7068 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 6881 (.splitD 992 (.splitM 6787 (.splitD 944 (.splitM 6740 (.done 1219 539 [(575,583,99),(669,678,100),(743,872,0),(958,1000,0),(1150,1166,99)])
    (.done 1221 542 [(579,587,100),(674,683,100),(748,879,0),(966,1007,0),(1159,1174,101)]))
    (.splitM 6740 (.done 1219 583 [(743,757,93),(836,865,0),(956,1000,0),(1140,1166,88)])
    (.done 1221 587 [(748,763,91),(842,872,0),(962,1007,0),(1149,1174,89)])))
    (.splitD 944 (.splitM 6834 (.done 1224 546 [(584,591,103),(678,689,96),(754,885,0),(973,1013,0),(1168,1182,103)])
    (.done 1226 549 [(589,595,107),(683,694,96),(759,892,0),(981,1020,0),(1178,1190,107)]))
    (.splitM 6834 (.done 1224 591 [(754,769,91),(848,878,0),(969,1013,0),(1159,1182,91)])
    (.done 1226 595 [(688,689,151),(759,775,90),(854,885,0),(976,1020,0),(1168,1190,93)]))))
    (.splitM 6787 (.splitD 1040 (.splitM 6740 (.done 1219 583 [(628,636,102),(743,751,105),(836,858,0),(956,1000,0),(1130,1166,0)])
    (.done 1221 587 [(633,641,102),(748,757,103),(842,865,0),(962,1007,0),(1140,1174,0)]))
    (.done 1219 641 [(836,858,0),(956,1001,0),(1121,1174,0)]))
    (.splitD 1040 (.splitM 6834 (.done 1224 591 [(638,645,105),(754,763,103),(848,872,0),(969,1013,0),(1149,1182,0)])
    (.done 1226 595 [(643,648,113),(759,769,101),(854,878,0),(976,1020,0),(1158,1190,0)]))
    (.done 1224 649 [(848,871,0),(969,1017,0),(1139,1190,0)]))))
    (.splitD 992 (.splitM 6974 (.splitD 944 (.splitM 6927 (.done 1229 553 [(593,599,107),(688,699,96),(764,898,0),(989,1027,0),(1187,1198,109)])
    (.done 1231 557 [(598,600,132),(692,704,94),(769,904,0),(997,1033,0),(1196,1200,132)]))
    (.splitM 6927 (.done 1229 599 [(688,694,110),(764,780,90),(860,892,0),(983,1027,0),(1177,1198,94)])
    (.splitD 968 (.done 1231 557 [(595,603,100),(692,699,107),(769,786,89),(865,898,0),(993,1033,0),(1191,1205,103)])
    (.done 1231 603 [(769,783,93),(865,895,0),(989,1033,0),(1187,1205,98)]))))
    (.splitD 944 (.done 1233 564 [(640,643,124),(697,916,0),(1005,1047,0)])
    (.splitM 7021 (.splitD 968 (.done 1233 560 [(600,607,104),(697,704,107),(774,792,88),(871,905,0),(1001,1040,0),(1201,1213,107)])
    (.done 1233 560 [(598,607,98),(774,789,92),(871,902,0),(997,1040,0),(1196,1213,99)]))
    (.splitD 968 (.done 1236 564 [(605,611,107),(702,709,107),(780,798,88),(877,912,0),(1008,1047,0),(1210,1221,109)])
    (.done 1236 564 [(602,611,98),(780,795,92),(877,908,0),(1004,1047,0),(1205,1221,101)])))))
    (.splitM 6974 (.splitD 1040 (.splitM 6927 (.done 1229 599 [(764,774,101),(860,885,0),(983,1027,0),(1168,1198,0)])
    (.done 1231 603 [(769,780,99),(865,892,0),(989,1033,0),(1177,1205,0)]))
    (.done 1229 658 [(860,885,0),(983,1032,0),(1158,1205,0)]))
    (.splitD 1040 (.splitM 7021 (.done 1233 607 [(774,786,97),(871,898,0),(996,1040,0),(1186,1213,88)])
    (.done 1236 611 [(780,792,97),(877,905,0),(1003,1047,0),(1196,1221,90)]))
    (.splitM 7021 (.done 1233 607 [(654,662,102),(871,891,88),(996,1040,0),(1177,1213,0)])
    (.done 1236 611 [(659,666,106),(784,786,138),(877,898,87),(1003,1047,0),(1186,1221,0)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s6694_6881_1088_1280 : BadBox 6694 6881 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1184 (.splitM 6787 (.splitD 1136 (.done 1219 641 [(694,696,136),(836,851,94),(956,993,0),(1115,1174,0),(1389,1392,142)])
    (.splitM 6740 (.splitD 1160 (.done 1219 636 [(691,700,101),(956,977,89),(1115,1166,0),(1383,1400,102)])
    (.done 1219 636 [(688,700,94),(956,973,94),(1115,1166,0),(1377,1400,95)]))
    (.splitD 1160 (.done 1221 641 [(697,705,104),(962,985,0),(1123,1174,0),(1395,1409,107)])
    (.done 1221 641 [(694,705,97),(962,981,92),(1123,1174,0),(1389,1409,99)]))))
    (.splitD 1136 (.done 1224 649 [(848,865,91),(969,1009,0),(1131,1190,0)])
    (.splitM 6834 (.done 1224 645 [(700,709,101),(969,993,0),(1131,1182,0),(1400,1418,101)])
    (.done 1226 649 [(706,714,104),(976,1001,0),(1139,1190,0),(1412,1428,104)]))))
    (.splitM 6787 (.splitD 1232 (.splitM 6740 (.splitD 1208 (.splitM 6717 (.done 1219 634 [(685,698,92),(956,965,108),(1115,1158,0),(1371,1395,94)])
    (.done 1220 636 [(688,700,94),(959,969,106),(1119,1163,0),(1377,1400,95)]))
    (.done 1219 700 [(956,965,108),(1115,1158,0),(1365,1400,0)]))
    (.splitD 1208 (.splitM 6763 (.done 1221 639 [(691,702,96),(962,973,104),(1123,1167,0),(1383,1404,98)])
    (.done 1222 641 [(694,705,97),(966,977,104),(1127,1172,0),(1388,1409,98)]))
    (.splitM 6763 (.done 1221 702 [(962,969,114),(1123,1163,0),(1377,1404,92)])
    (.done 1222 705 [(966,973,114),(1127,1167,0),(1382,1409,92)]))))
    (.done 1219 705 [(1115,1163,0),(1353,1409,0)]))
    (.splitD 1232 (.splitM 6834 (.splitD 1208 (.splitM 6810 (.done 1224 643 [(697,707,99),(969,981,102),(1131,1177,0),(1394,1414,99)])
    (.done 1225 645 [(700,709,101),(972,985,100),(1135,1182,0),(1400,1418,101)]))
    (.splitM 6810 (.done 1224 643 [(694,707,93),(969,977,111),(1131,1172,0),(1388,1414,93)])
    (.done 1225 645 [(697,709,95),(972,981,109),(1135,1177,0),(1394,1418,95)])))
    (.splitD 1208 (.done 1226 649 [(703,714,97),(976,993,94),(1139,1190,0),(1406,1428,97)])
    (.splitM 6857 (.done 1226 647 [(700,712,95),(976,985,109),(1139,1181,0),(1400,1423,96)])
    (.done 1227 649 [(703,714,97),(979,989,107),(1142,1186,0),(1406,1428,97)]))))
    (.splitM 6834 (.done 1224 709 [(976,977,159),(1131,1172,0),(1376,1418,0)])
    (.splitD 1256 (.splitM 6857 (.done 1226 712 [(976,981,122),(1139,1177,0),(1394,1423,90)])
    (.done 1227 714 [(979,985,118),(1142,1181,0),(1400,1428,91)]))
    (.done 1226 714 [(1139,1177,0),(1388,1428,0)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s6881_7068_1088_1280 : BadBox 6881 7068 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1184 (.splitM 6974 (.splitD 1136 (.done 1229 658 [(860,878,90),(983,1024,0),(1149,1205,0)])
    (.splitM 6927 (.done 1229 653 [(712,719,107),(983,1008,0),(1146,1198,0),(1424,1437,109)])
    (.done 1231 658 [(717,720,127),(989,1016,0),(1154,1205,0),(1435,1440,131)])))
    (.done 1233 666 [(871,891,88),(996,1040,0),(1162,1221,0)]))
    (.splitM 6974 (.splitD 1232 (.splitM 6927 (.splitD 1208 (.done 1229 653 [(709,719,99),(983,1000,95),(1146,1198,0),(1418,1437,100)])
    (.splitM 6904 (.done 1229 651 [(706,716,99),(983,992,109),(1146,1191,0),(1412,1432,99)])
    (.done 1230 653 [(709,719,99),(986,996,107),(1150,1195,0),(1418,1437,100)])))
    (.splitD 1208 (.done 1231 658 [(714,723,102),(989,1008,92),(1154,1205,0),(1429,1446,103)])
    (.splitM 6950 (.done 1231 656 [(711,721,99),(989,1000,105),(1154,1200,0),(1423,1442,100)])
    (.done 1232 658 [(714,723,102),(992,1004,103),(1158,1205,0),(1429,1446,103)]))))
    (.splitM 6927 (.splitD 1256 (.splitM 6904 (.done 1229 651 [(703,716,93),(983,988,123),(1146,1186,0),(1406,1432,93)])
    (.done 1230 653 [(706,719,93),(986,992,118),(1150,1191,0),(1412,1437,94)]))
    (.done 1229 719 [(1146,1186,0),(1400,1437,0)]))
    (.splitD 1256 (.splitM 6950 (.done 1231 656 [(708,721,93),(989,996,115),(1154,1195,0),(1417,1442,94)])
    (.done 1232 658 [(711,723,95),(992,1000,112),(1158,1200,0),(1423,1446,96)]))
    (.done 1231 723 [(1154,1195,0),(1411,1446,0)]))))
    (.splitD 1232 (.splitM 7021 (.splitD 1208 (.done 1233 662 [(720,728,105),(996,1016,91),(1162,1213,0),(1441,1456,106)])
    (.splitM 6997 (.done 1233 660 [(717,726,102),(996,1008,103),(1162,1209,0),(1435,1451,105)])
    (.done 1235 662 [(720,728,105),(999,1012,101),(1166,1213,0),(1441,1456,106)])))
    (.splitD 1208 (.done 1236 666 [(726,732,111),(1003,1024,90),(1170,1221,0),(1453,1464,113)])
    (.done 1236 666 [(723,733,100),(1003,1020,95),(1170,1221,0),(1447,1465,102)])))
    (.splitM 7021 (.splitD 1256 (.splitM 6997 (.done 1233 660 [(714,726,95),(996,1004,112),(1162,1205,0),(1429,1451,97)])
    (.done 1235 662 [(717,728,97),(999,1008,109),(1166,1209,0),(1435,1456,98)]))
    (.done 1233 728 [(1000,1004,128),(1162,1205,0),(1423,1456,0)]))
    (.splitD 1256 (.splitM 7044 (.done 1236 664 [(720,730,100),(1003,1012,110),(1170,1214,0),(1441,1460,101)])
    (.done 1237 666 [(723,733,100),(1006,1016,107),(1174,1219,0),(1447,1465,102)]))
    (.splitM 7044 (.done 1236 664 [(717,730,93),(1003,1008,123),(1170,1209,0),(1435,1460,94)])
    (.done 1237 666 [(720,733,94),(1006,1012,119),(1174,1214,0),(1441,1465,95)])))))))
  decide +kernel
private lemma s6694_7068_1088_1280 : BadBox 6694 7068 1088 1280 := divideM s6694_6881_1088_1280 s6881_7068_1088_1280
private lemma s6694_7068_896_1280 : BadBox 6694 7068 896 1280 := divideD s6694_7068_896_1088 s6694_7068_1088_1280
private lemma s6320_7068_896_1280 : BadBox 6320 7068 896 1280 := divideM s6320_6694_896_1280 s6694_7068_896_1280
private lemma s6320_7068_512_1280 : BadBox 6320 7068 512 1280 := divideD s6320_7068_512_896 s6320_7068_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7068_7816_512_896 : BadBox 7068 7816 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 7442 (.splitD 704 (.done 1238 960 [])
    (.splitM 7255 (.splitD 800 (.done 1238 939 [(1044,1056,104)])
    (.splitM 7161 (.done 1238 928 [(1028,1060,0)])
    (.done 1243 939 [(1044,1073,0)])))
    (.splitD 800 (.done 1247 963 [])
    (.splitM 7348 (.splitD 848 (.done 1247 951 [(1067,1087,93)])
    (.splitM 7301 (.done 1247 540 [(604,610,107),(659,671,93),(725,945,0),(1059,1080,91)])
    (.done 1250 544 [(608,615,104),(663,951,0),(1067,1087,93)])))
    (.splitD 848 (.done 1252 963 [(1083,1100,97)])
    (.splitM 7395 (.done 1252 547 [(612,619,104),(668,957,0),(1075,1093,95)])
    (.done 1254 550 [(616,623,104),(672,963,0),(1083,1100,97)])))))))
    (.splitD 704 (.done 1257 897 [])
    (.splitM 7629 (.splitD 800 (.done 1257 986 [])
    (.splitM 7535 (.splitD 848 (.done 1257 974 [(1099,1104,125)])
    (.splitM 7488 (.done 1257 554 [(620,627,104),(676,968,0),(1091,1107,98)])
    (.done 1259 557 [(624,632,101),(680,974,0),(1098,1113,100)])))
    (.splitD 848 (.done 1261 986 [])
    (.splitM 7582 (.done 1261 560 [(627,636,99),(685,980,0),(1106,1120,102)])
    (.done 1263 526 [(557,564,102),(631,640,99),(689,986,0),(1114,1127,104)])))))
    (.splitD 800 (.done 1265 1009 [])
    (.splitM 7722 (.splitD 848 (.done 1265 998 [])
    (.splitM 7675 (.done 1265 529 [(561,567,105),(635,644,99),(693,992,0),(1122,1133,107)])
    (.done 1268 998 [(1129,1140,108)])))
    (.splitD 848 (.done 1270 1009 [])
    (.splitM 7769 (.done 1270 1004 [(1137,1147,110)])
    (.done 1272 1009 [(1145,1152,118)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7068_7442_896_1088 : BadBox 7068 7442 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 7255 (.splitD 992 (.splitM 7161 (.splitD 944 (.done 1238 571 [(642,653,95),(706,928,0),(1020,1060,0)])
    (.splitM 7114 (.done 1238 567 [(607,615,101),(706,714,104),(785,804,87),(883,918,0),(1012,1053,0),(1215,1229,104)])
    (.splitD 968 (.done 1240 571 [(711,720,102),(790,810,0),(889,925,0),(1024,1060,0)])
    (.done 1240 571 [(612,619,104),(712,717,115),(790,807,90),(889,922,0),(1020,1060,0),(1224,1237,106)]))))
    (.splitD 944 (.done 1243 578 [(651,662,95),(716,939,0),(1036,1073,0)])
    (.splitM 7208 (.done 1243 575 [(616,622,108),(716,725,102),(795,815,0),(895,932,0),(1028,1067,0),(1233,1244,110)])
    (.done 1245 578 [(621,624,124),(720,730,100),(800,821,0),(901,939,0),(1036,1073,0),(1243,1248,128)]))))
    (.splitM 7161 (.splitD 1040 (.splitM 7114 (.done 1238 615 [(785,798,96),(883,912,0),(1009,1053,0),(1205,1229,91)])
    (.done 1240 619 [(790,804,94),(889,918,0),(1016,1060,0),(1214,1237,92)]))
    (.splitM 7114 (.done 1238 615 [(664,670,109),(785,792,110),(883,905,0),(1009,1053,0),(1196,1229,0)])
    (.done 1240 619 [(669,672,125),(790,798,107),(889,911,0),(1016,1060,0),(1205,1237,0)])))
    (.splitD 1040 (.splitM 7208 (.done 1243 622 [(795,809,94),(895,925,0),(1023,1067,0),(1224,1244,96)])
    (.done 1245 626 [(800,815,93),(901,932,0),(1029,1073,0),(1233,1252,97)]))
    (.splitM 7208 (.done 1243 622 [(795,803,107),(895,918,0),(1023,1067,0),(1214,1244,0)])
    (.done 1245 626 [(800,809,104),(901,925,0),(1029,1073,0),(1224,1252,88)])))))
    (.splitD 992 (.splitM 7348 (.splitD 944 (.done 1247 585 [(659,671,93),(725,951,0),(1051,1087,0)])
    (.done 1247 585 [(725,740,90),(806,951,0),(1043,1087,0)]))
    (.splitD 944 (.splitM 7395 (.done 1252 547 [(582,589,103),(668,676,103),(734,957,0),(1067,1093,0)])
    (.done 1254 550 [(586,593,103),(672,681,100),(739,963,0),(1075,1100,88)]))
    (.done 1252 593 [(734,963,0),(1059,1100,0)])))
    (.splitM 7348 (.splitD 1040 (.splitM 7301 (.done 1247 582 [(621,630,99),(806,821,93),(906,938,0),(1036,1080,0),(1243,1260,100)])
    (.done 1250 585 [(626,634,101),(811,827,92),(912,945,0),(1043,1087,0),(1252,1268,101)]))
    (.splitM 7301 (.done 1247 630 [(806,815,105),(906,931,0),(1036,1080,0),(1233,1260,89)])
    (.done 1250 634 [(811,821,102),(912,938,0),(1043,1087,0),(1242,1268,90)])))
    (.splitD 1040 (.splitM 7395 (.done 1252 589 [(630,638,102),(736,740,121),(816,833,90),(918,952,0),(1051,1093,0),(1261,1276,103)])
    (.splitD 1016 (.done 1254 593 [(739,746,108),(821,839,89),(924,958,0),(1063,1100,0)])
    (.done 1254 593 [(635,642,105),(821,836,93),(924,955,0),(1059,1100,0),(1271,1283,108)])))
    (.splitM 7395 (.done 1252 638 [(816,827,100),(918,945,0),(1049,1093,0),(1252,1276,92)])
    (.done 1254 642 [(821,833,98),(924,952,0),(1056,1100,0),(1261,1283,94)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7068_7442_1088_1280 : BadBox 7068 7442 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 7255 (.splitD 1184 (.splitM 7161 (.splitD 1136 (.splitM 7114 (.done 1238 670 [(883,898,95),(1009,1047,0),(1186,1229,0)])
    (.done 1240 619 [(664,675,96),(889,905,94),(1016,1055,0),(1195,1237,0)]))
    (.done 1238 675 [(883,898,95),(1009,1047,0),(1178,1237,0)]))
    (.splitD 1136 (.splitM 7208 (.done 1243 622 [(669,679,98),(895,911,94),(1023,1063,0),(1205,1244,0)])
    (.done 1245 626 [(674,683,100),(901,918,93),(1029,1071,0),(1214,1252,0)]))
    (.done 1243 683 [(895,911,94),(1023,1063,0),(1195,1252,0)])))
    (.splitM 7161 (.splitD 1232 (.splitM 7114 (.done 1238 670 [(729,737,105),(1009,1031,89),(1178,1229,0),(1459,1474,106)])
    (.done 1240 675 [(735,742,108),(1016,1039,88),(1185,1237,0),(1470,1484,108)]))
    (.splitM 7114 (.splitD 1256 (.splitM 7091 (.done 1238 668 [(726,735,102),(1009,1020,105),(1178,1223,0),(1453,1470,103)])
    (.done 1239 670 [(729,737,105),(1013,1023,107),(1181,1228,0),(1458,1474,105)]))
    (.splitM 7091 (.done 1238 668 [(723,735,95),(1009,1016,115),(1178,1219,0),(1447,1470,96)])
    (.done 1239 670 [(726,737,98),(1013,1019,119),(1181,1223,0),(1452,1474,98)])))
    (.splitD 1256 (.splitM 7137 (.done 1240 673 [(732,740,105),(1016,1027,105),(1185,1233,0),(1464,1479,106)])
    (.done 1242 675 [(735,742,108),(1019,1031,103),(1189,1237,0),(1470,1484,108)]))
    (.splitM 7137 (.done 1240 673 [(729,740,98),(1016,1023,116),(1185,1228,0),(1458,1479,99)])
    (.done 1242 675 [(732,742,100),(1019,1027,113),(1189,1233,0),(1464,1484,100)])))))
    (.splitD 1232 (.done 1243 683 [(741,744,128),(1023,1055,0),(1193,1252,0),(1482,1488,128)])
    (.splitM 7208 (.splitD 1256 (.done 1243 679 [(738,747,103),(1023,1039,97),(1193,1244,0),(1476,1493,104)])
    (.splitM 7184 (.done 1243 677 [(735,744,102),(1023,1031,113),(1193,1237,0),(1470,1488,102)])
    (.done 1244 679 [(738,747,103),(1026,1035,110),(1197,1242,0),(1476,1493,104)])))
    (.splitD 1256 (.done 1245 683 [(744,752,105),(1029,1047,94),(1201,1252,0),(1488,1503,107)])
    (.splitM 7231 (.done 1245 681 [(741,749,105),(1029,1039,108),(1201,1247,0),(1482,1498,105)])
    (.done 1246 683 [(743,752,103),(1033,1043,108),(1205,1251,0),(1487,1503,105)])))))))
    (.splitD 1184 (.splitM 7348 (.splitD 1136 (.splitM 7301 (.done 1247 630 [(679,687,103),(906,925,90),(1036,1079,0),(1223,1260,0)])
    (.done 1250 634 [(685,692,107),(912,931,90),(1043,1086,0),(1233,1268,0)]))
    (.splitM 7301 (.done 1247 687 [(906,918,101),(1036,1071,0),(1214,1260,0)])
    (.done 1250 692 [(912,924,101),(1043,1078,0),(1223,1268,0)])))
    (.splitD 1136 (.splitM 7395 (.done 1252 638 [(690,696,110),(918,938,89),(1049,1093,0),(1242,1276,0)])
    (.done 1254 642 [(695,696,152),(924,945,88),(1056,1100,0),(1251,1283,0)]))
    (.splitM 7395 (.done 1252 696 [(918,931,99),(1049,1086,0),(1232,1276,0)])
    (.done 1254 642 [(690,700,99),(924,938,98),(1056,1094,0),(1242,1283,0)]))))
    (.splitM 7348 (.splitD 1232 (.done 1247 692 [(1036,1070,0),(1209,1268,0)])
    (.splitM 7301 (.splitD 1256 (.done 1247 687 [(749,756,109),(1036,1055,93),(1209,1260,0),(1499,1512,110)])
    (.splitM 7278 (.done 1247 685 [(746,754,105),(1036,1047,106),(1209,1256,0),(1493,1507,109)])
    (.done 1249 687 [(749,756,109),(1039,1051,104),(1213,1260,0),(1499,1512,110)])))
    (.splitD 1256 (.done 1250 692 [(755,756,153),(1043,1062,93),(1216,1268,0),(1511,1512,169)])
    (.done 1250 692 [(752,761,103),(1043,1058,99),(1216,1268,0),(1505,1521,106)]))))
    (.splitD 1232 (.done 1252 700 [(928,931,133),(1049,1086,0),(1224,1283,0)])
    (.splitM 7395 (.splitD 1256 (.done 1252 696 [(1049,1070,91),(1224,1276,0)])
    (.done 1252 696 [(758,766,106),(1049,1066,96),(1224,1276,0),(1517,1531,109)]))
    (.done 1254 700 [(764,768,122),(1056,1078,90),(1232,1283,0),(1528,1536,122)]))))))
  decide +kernel
private lemma s7068_7442_896_1280 : BadBox 7068 7442 896 1280 := divideD s7068_7442_896_1088 s7068_7442_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7442_7816_896_1088 : BadBox 7442 7816 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 7629 (.splitD 992 (.splitM 7535 (.splitD 944 (.splitM 7488 (.done 1257 554 [(590,596,107),(676,685,101),(744,968,0),(1083,1107,89)])
    (.done 1259 557 [(594,600,107),(680,690,98),(748,974,0),(1090,1113,90)]))
    (.done 1257 600 [(744,974,0),(1075,1113,0)]))
    (.splitD 944 (.done 1261 564 [(599,600,148),(685,986,0),(1098,1127,0)])
    (.splitM 7582 (.done 1261 603 [(688,690,135),(753,766,95),(837,980,0),(1090,1120,0)])
    (.done 1263 564 [(599,607,100),(689,695,110),(758,772,93),(842,986,0),(1098,1127,0)]))))
    (.splitM 7535 (.splitD 1040 (.splitM 7488 (.done 1257 596 [(640,646,109),(744,751,108),(826,844,89),(930,965,0),(1067,1107,0),(1280,1291,110)])
    (.done 1259 600 [(644,648,118),(748,756,105),(832,850,89),(936,972,0),(1074,1113,0),(1289,1296,121)]))
    (.splitM 7488 (.done 1257 646 [(826,838,99),(930,958,0),(1063,1107,0),(1270,1291,96)])
    (.done 1259 650 [(832,844,99),(936,965,0),(1069,1113,0),(1280,1299,98)])))
    (.splitD 1040 (.done 1261 607 [(753,766,95),(837,985,0),(1082,1127,0)])
    (.splitM 7582 (.done 1261 603 [(644,654,97),(837,850,97),(941,972,0),(1076,1120,0),(1289,1307,99)])
    (.done 1263 607 [(649,658,100),(842,856,95),(947,978,0),(1083,1127,0),(1298,1315,101)])))))
    (.splitD 992 (.splitM 7722 (.splitD 944 (.splitM 7675 (.done 1265 567 [(693,704,96),(762,992,0),(1114,1133,95)])
    (.done 1268 570 [(640,644,118),(697,709,95),(767,998,0),(1121,1140,95)]))
    (.splitM 7675 (.done 1265 567 [(603,611,101),(693,699,110),(762,777,92),(847,992,0),(1106,1133,0)])
    (.done 1268 570 [(607,614,104),(697,704,107),(767,782,92),(852,998,0),(1113,1140,0)])))
    (.splitD 944 (.splitM 7769 (.done 1270 574 [(643,649,109),(702,713,97),(772,1004,0),(1129,1147,96)])
    (.done 1272 577 [(647,653,109),(706,718,95),(776,1009,0),(1137,1154,98)]))
    (.splitM 7769 (.done 1270 574 [(611,618,104),(702,709,107),(772,787,92),(858,1004,0),(1121,1147,88)])
    (.done 1272 577 [(616,621,112),(706,713,107),(776,792,91),(863,1009,0),(1129,1154,89)]))))
    (.splitM 7722 (.splitD 1040 (.done 1265 614 [(762,777,92),(847,998,0),(1098,1140,0)])
    (.splitM 7675 (.done 1265 611 [(654,661,105),(847,862,94),(953,985,0),(1090,1133,0),(1308,1322,105)])
    (.done 1268 614 [(658,665,106),(852,868,93),(959,992,0),(1097,1140,0),(1317,1330,107)])))
    (.splitD 1040 (.done 1270 621 [(772,787,92),(858,1009,0),(1113,1154,0)])
    (.splitM 7769 (.done 1270 618 [(663,669,109),(858,874,93),(965,998,0),(1105,1147,0),(1326,1338,109)])
    (.done 1272 621 [(668,672,119),(863,879,93),(971,1005,0),(1113,1154,0),(1336,1344,119)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7442_7816_1088_1280 : BadBox 7442 7816 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 7629 (.splitD 1184 (.splitM 7535 (.splitD 1136 (.splitM 7488 (.done 1257 646 [(930,951,89),(1063,1107,0),(1261,1291,0)])
    (.done 1259 650 [(832,838,115),(936,958,88),(1069,1113,0),(1270,1299,88)]))
    (.splitM 7488 (.done 1257 646 [(695,704,101),(930,944,98),(1063,1102,0),(1251,1291,0)])
    (.done 1259 650 [(700,709,101),(936,951,96),(1069,1110,0),(1260,1299,0)])))
    (.splitD 1136 (.splitM 7582 (.done 1261 654 [(837,844,111),(941,965,0),(1076,1120,0),(1279,1307,89)])
    (.done 1263 658 [(842,850,108),(947,971,0),(1083,1127,0),(1289,1315,91)]))
    (.splitM 7582 (.done 1261 654 [(705,713,104),(941,958,94),(1076,1117,0),(1270,1307,0)])
    (.done 1263 658 [(710,717,107),(947,965,92),(1083,1125,0),(1279,1315,0)]))))
    (.splitM 7535 (.splitD 1232 (.splitM 7488 (.done 1257 704 [(930,938,110),(1063,1094,0),(1242,1291,0)])
    (.done 1259 709 [(936,944,111),(1069,1102,0),(1251,1299,0)]))
    (.done 1257 709 [(1063,1094,0),(1240,1299,0)]))
    (.splitD 1232 (.splitM 7582 (.done 1261 713 [(941,951,106),(1076,1109,0),(1260,1307,0)])
    (.done 1263 717 [(947,958,104),(1083,1117,0),(1270,1315,0)]))
    (.done 1261 717 [(1076,1109,0),(1255,1315,0)]))))
    (.splitD 1184 (.splitM 7722 (.splitD 1136 (.splitM 7675 (.done 1265 661 [(847,856,106),(953,978,0),(1089,1133,0),(1298,1322,93)])
    (.splitD 1112 (.done 1268 614 [(656,665,100),(852,862,103),(959,985,0),(1096,1140,0),(1312,1330,100)])
    (.done 1268 665 [(856,859,131),(959,981,88),(1096,1140,0),(1307,1330,94)])))
    (.splitM 7675 (.done 1265 661 [(716,720,120),(953,971,93),(1089,1133,0),(1289,1322,0)])
    (.done 1268 665 [(959,978,91),(1096,1140,0),(1298,1330,0)])))
    (.splitD 1136 (.splitM 7769 (.done 1270 669 [(858,868,104),(965,991,0),(1103,1147,0),(1317,1338,96)])
    (.done 1272 621 [(663,673,98),(863,873,104),(971,998,0),(1109,1154,0),(1326,1346,98)]))
    (.done 1270 673 [(965,991,0),(1103,1154,0),(1307,1346,0)])))
    (.splitM 7722 (.splitD 1232 (.splitM 7675 (.done 1265 661 [(710,721,97),(953,964,104),(1089,1125,0),(1279,1322,0)])
    (.done 1268 665 [(715,726,97),(959,971,102),(1096,1133,0),(1288,1330,0)]))
    (.done 1265 726 [(1089,1125,0),(1271,1330,0)]))
    (.splitD 1232 (.splitM 7769 (.done 1270 669 [(721,730,102),(965,978,100),(1103,1141,0),(1298,1338,0)])
    (.done 1272 673 [(726,734,105),(971,984,100),(1109,1148,0),(1307,1346,0)]))
    (.done 1270 734 [(976,978,143),(1103,1140,0),(1288,1346,0)])))))
  decide +kernel
private lemma s7442_7816_896_1280 : BadBox 7442 7816 896 1280 := divideD s7442_7816_896_1088 s7442_7816_1088_1280
private lemma s7068_7816_896_1280 : BadBox 7068 7816 896 1280 := divideM s7068_7442_896_1280 s7442_7816_896_1280
private lemma s7068_7816_512_1280 : BadBox 7068 7816 512 1280 := divideD s7068_7816_512_896 s7068_7816_896_1280
private lemma s6320_7816_512_1280 : BadBox 6320 7816 512 1280 := divideM s6320_7068_512_1280 s7068_7816_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7816_8564_512_896 : BadBox 7816 8564 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 8190 (.done 1274 1056 [])
    (.splitD 704 (.done 1291 960 [])
    (.splitM 8377 (.done 1291 1080 [])
    (.splitD 800 (.done 1299 980 [])
    (.splitM 8470 (.done 1299 970 [(1068,1091,90)])
    (.done 1303 980 [(1082,1103,92)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7816_8190_896_1088 : BadBox 7816 8190 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 8003 (.splitD 992 (.splitM 7909 (.splitD 944 (.splitM 7862 (.done 1274 580 [(651,657,109),(710,723,93),(781,1015,0),(1145,1160,101)])
    (.done 1276 584 [(655,661,109),(714,727,93),(786,1021,0),(1153,1167,103)]))
    (.splitM 7862 (.done 1274 580 [(620,624,117),(710,718,104),(781,1015,0),(1137,1160,91)])
    (.done 1276 584 [(714,723,102),(786,1021,0),(1145,1167,92)])))
    (.splitD 944 (.splitM 7956 (.done 1278 548 [(580,587,103),(659,666,106),(719,732,94),(790,1027,0),(1160,1174,103)])
    (.done 1280 551 [(584,590,106),(663,670,106),(723,1033,0),(1168,1180,106)]))
    (.splitM 7956 (.done 1278 587 [(719,727,105),(790,1027,0),(1152,1174,92)])
    (.done 1280 590 [(723,732,102),(795,1033,0),(1160,1180,95)]))))
    (.splitM 7909 (.done 1274 629 [(781,797,91),(868,1021,0),(1121,1167,0)])
    (.splitD 1040 (.done 1278 636 [(790,1033,0),(1144,1180,0)])
    (.done 1278 636 [(790,803,96),(878,1032,0),(1136,1180,0)]))))
    (.splitD 992 (.splitM 8096 (.splitD 944 (.splitM 8049 (.done 1283 554 [(588,594,107),(666,674,103),(727,1039,0),(1176,1187,109)])
    (.done 1285 557 [(592,597,111),(670,678,103),(731,1044,0),(1184,1194,111)]))
    (.splitM 8049 (.done 1283 594 [(727,737,100),(800,1039,0),(1168,1187,96)])
    (.done 1285 597 [(731,741,100),(804,1044,0),(1176,1194,97)])))
    (.splitD 944 (.done 1287 564 [(596,600,116),(674,1056,0),(1192,1200,116)])
    (.splitM 8143 (.done 1287 600 [(736,746,100),(809,1050,0),(1184,1200,100)])
    (.done 1289 604 [(740,751,98),(814,1056,0),(1191,1207,100)]))))
    (.splitM 8096 (.splitD 1040 (.splitM 8049 (.done 1283 594 [(633,639,108),(800,813,96),(889,1039,0),(1160,1187,0)])
    (.done 1285 597 [(637,643,108),(804,818,94),(894,1044,0),(1168,1194,89)]))
    (.done 1283 643 [(800,813,96),(889,1044,0),(1152,1194,0)]))
    (.splitD 1040 (.splitM 8143 (.done 1287 600 [(641,647,109),(736,741,116),(809,823,95),(899,1050,0),(1176,1200,91)])
    (.done 1289 604 [(645,648,125),(740,746,112),(814,829,93),(904,1056,0),(1183,1207,91)]))
    (.splitM 8143 (.done 1287 647 [(809,818,105),(899,920,88),(1012,1050,0),(1168,1200,0)])
    (.done 1289 650 [(814,823,105),(904,926,0),(1017,1056,0),(1175,1207,0)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s7816_8190_1088_1280 : BadBox 7816 8190 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 8003 (.splitD 1184 (.splitM 7909 (.splitD 1136 (.splitM 7862 (.done 1274 625 [(668,677,100),(868,879,102),(977,1005,0),(1116,1160,0),(1336,1353,102)])
    (.done 1276 629 [(672,681,100),(873,885,100),(982,1011,0),(1123,1167,0),(1345,1361,103)]))
    (.splitM 7862 (.done 1274 677 [(977,998,90),(1116,1160,0),(1326,1353,91)])
    (.done 1276 681 [(982,1005,88),(1123,1167,0),(1335,1361,92)])))
    (.splitD 1136 (.splitM 7956 (.done 1278 632 [(677,685,103),(878,891,98),(988,1018,0),(1129,1174,0),(1354,1369,105)])
    (.done 1280 636 [(682,689,106),(884,897,98),(994,1025,0),(1136,1180,0),(1364,1377,108)]))
    (.splitM 7956 (.done 1278 685 [(880,885,120),(988,1011,88),(1129,1174,0),(1345,1369,94)])
    (.splitD 1160 (.done 1280 636 [(679,689,98),(884,891,112),(994,1018,0),(1136,1180,0),(1359,1377,101)])
    (.done 1280 689 [(994,1015,90),(1136,1180,0),(1354,1377,95)])))))
    (.splitM 7909 (.splitD 1232 (.splitM 7862 (.done 1274 677 [(731,738,108),(977,991,99),(1116,1156,0),(1316,1353,0)])
    (.splitD 1208 (.done 1276 681 [(982,998,96),(1123,1164,0),(1330,1361,0)])
    (.done 1276 681 [(736,743,108),(982,994,102),(1123,1160,0),(1326,1361,0)])))
    (.splitM 7862 (.done 1274 677 [(726,738,96),(977,984,115),(1116,1148,0),(1307,1353,0)])
    (.done 1276 681 [(731,743,96),(982,991,109),(1123,1156,0),(1316,1361,0)])))
    (.splitD 1232 (.splitM 7956 (.done 1278 685 [(741,744,128),(988,1004,96),(1129,1172,0),(1335,1369,0)])
    (.done 1280 689 [(994,1011,95),(1136,1180,0),(1344,1377,0)]))
    (.splitM 7956 (.done 1278 685 [(736,747,98),(988,998,107),(1129,1164,0),(1325,1369,0)])
    (.done 1280 689 [(741,751,100),(994,1004,107),(1136,1172,0),(1335,1377,0)])))))
    (.splitD 1184 (.splitM 8096 (.splitD 1136 (.splitM 8049 (.done 1283 639 [(686,693,107),(889,903,97),(1000,1031,0),(1144,1187,0),(1373,1385,110)])
    (.done 1285 643 [(691,696,114),(894,908,97),(1006,1038,0),(1152,1194,0),(1382,1392,114)]))
    (.splitM 8049 (.splitD 1160 (.done 1283 639 [(684,693,101),(889,897,109),(1000,1025,0),(1143,1187,0),(1368,1385,102)])
    (.done 1283 693 [(1000,1021,90),(1143,1187,0),(1363,1385,96)]))
    (.splitD 1160 (.done 1285 643 [(688,696,104),(894,902,110),(1006,1031,0),(1149,1194,0),(1377,1392,105)])
    (.done 1285 643 [(686,696,98),(1006,1028,89),(1149,1194,0),(1373,1392,100)]))))
    (.splitD 1136 (.done 1287 650 [(899,920,88),(1012,1052,0),(1160,1207,0)])
    (.splitM 8143 (.splitD 1160 (.done 1287 647 [(693,700,107),(899,908,107),(1012,1038,0),(1156,1200,0),(1387,1400,109)])
    (.done 1287 647 [(691,700,101),(904,905,158),(1012,1035,88),(1156,1200,0),(1382,1400,101)]))
    (.splitD 1160 (.done 1289 650 [(698,704,110),(904,914,105),(1017,1045,0),(1163,1207,0),(1396,1408,110)])
    (.done 1289 650 [(695,704,101),(904,911,113),(1017,1041,0),(1163,1207,0),(1391,1408,102)])))))
    (.splitM 8096 (.splitD 1232 (.splitM 8049 (.done 1283 693 [(1000,1018,94),(1143,1187,0),(1354,1385,0)])
    (.done 1285 696 [(1006,1024,94),(1149,1194,0),(1363,1392,90)]))
    (.splitM 8049 (.done 1283 693 [(747,755,105),(1000,1011,105),(1143,1179,0),(1344,1385,0)])
    (.splitD 1256 (.done 1285 696 [(754,756,137),(1006,1018,103),(1149,1187,0),(1358,1392,0)])
    (.done 1285 696 [(752,760,106),(1006,1014,112),(1149,1183,0),(1353,1392,0)]))))
    (.splitD 1232 (.splitM 8143 (.done 1287 700 [(1012,1031,93),(1156,1200,0),(1372,1400,91)])
    (.done 1289 704 [(1017,1038,91),(1163,1207,0),(1382,1408,93)]))
    (.splitM 8143 (.splitD 1256 (.done 1287 700 [(1012,1024,103),(1156,1195,0),(1368,1400,0)])
    (.done 1287 700 [(757,764,109),(1012,1021,110),(1156,1191,0),(1363,1400,0)]))
    (.splitD 1256 (.done 1289 704 [(1017,1031,100),(1163,1203,0),(1377,1408,0)])
    (.done 1289 704 [(762,768,112),(1017,1028,105),(1163,1199,0),(1372,1408,0)])))))))
  decide +kernel
private lemma s7816_8190_896_1280 : BadBox 7816 8190 896 1280 := divideD s7816_8190_896_1088 s7816_8190_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s8190_8564_896_1088 : BadBox 8190 8564 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 8377 (.splitD 992 (.splitM 8283 (.splitD 944 (.done 1291 570 [(682,1068,0)])
    (.splitM 8236 (.done 1291 607 [(744,755,98),(819,1062,0),(1199,1214,102)])
    (.done 1293 570 [(603,610,104),(688,691,126),(748,760,96),(823,1068,0),(1207,1220,105)])))
    (.splitD 944 (.done 1295 576 [(640,645,113),(690,1080,0)])
    (.splitM 8330 (.done 1295 573 [(607,614,104),(690,695,114),(753,765,96),(828,1074,0),(1215,1227,107)])
    (.done 1297 576 [(611,617,107),(694,699,115),(757,769,97),(833,1080,0),(1223,1234,109)]))))
    (.splitM 8283 (.splitD 1040 (.splitM 8236 (.done 1291 607 [(744,750,112),(819,834,93),(910,1062,0),(1191,1214,92)])
    (.done 1293 610 [(748,755,109),(823,839,92),(915,1068,0),(1199,1220,94)]))
    (.splitM 8236 (.done 1291 607 [(645,654,99),(819,828,105),(910,932,0),(1023,1062,0),(1183,1214,0)])
    (.done 1293 610 [(649,657,102),(823,834,100),(915,938,0),(1029,1068,0),(1191,1220,0)])))
    (.splitD 1040 (.splitM 8330 (.done 1295 614 [(753,760,109),(828,844,92),(920,1074,0),(1207,1227,96)])
    (.done 1297 617 [(757,765,106),(833,849,92),(925,1080,0),(1215,1234,97)]))
    (.splitM 8330 (.done 1295 614 [(654,661,105),(828,839,101),(920,944,0),(1035,1074,0),(1199,1227,0)])
    (.done 1297 617 [(658,665,106),(833,844,101),(925,950,0),(1041,1080,0),(1207,1234,89)])))))
    (.splitD 992 (.splitM 8470 (.splitD 944 (.done 1299 582 [(644,653,99),(698,1091,0)])
    (.splitM 8423 (.done 1299 579 [(615,620,112),(698,704,110),(761,774,95),(837,1085,0),(1230,1240,112)])
    (.done 1301 582 [(619,624,112),(701,708,107),(765,779,93),(842,1091,0),(1238,1247,114)])))
    (.splitD 944 (.done 1303 588 [(651,980,0),(1075,1103,0)])
    (.done 1303 588 [(623,624,149),(705,716,97),(770,1103,0),(1246,1248,149)])))
    (.splitM 8470 (.splitD 1040 (.splitM 8423 (.done 1299 620 [(761,769,106),(837,1085,0),(1222,1240,98)])
    (.done 1301 624 [(765,774,103),(842,1091,0),(1230,1247,100)]))
    (.splitM 8423 (.done 1299 620 [(662,668,109),(837,849,99),(930,955,0),(1047,1085,0),(1214,1240,90)])
    (.done 1301 624 [(666,672,109),(842,854,99),(935,961,0),(1052,1091,0),(1222,1247,91)])))
    (.splitD 1040 (.splitM 8517 (.done 1303 627 [(770,779,103),(847,865,90),(941,1097,0),(1238,1254,101)])
    (.done 1305 588 [(623,630,104),(774,783,104),(851,1103,0),(1246,1260,104)]))
    (.done 1303 630 [(671,672,151),(847,865,90),(941,1103,0),(1230,1260,0)])))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s8190_8564_1088_1280 : BadBox 8190 8564 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 8377 (.splitD 1184 (.splitM 8283 (.splitD 1136 (.done 1291 657 [(910,932,0),(1023,1065,0),(1175,1220,0)])
    (.splitM 8236 (.done 1291 654 [(700,708,104),(910,920,105),(1023,1051,0),(1170,1214,0),(1401,1416,105)])
    (.done 1293 657 [(705,712,107),(915,926,103),(1029,1058,0),(1176,1220,0),(1410,1424,107)])))
    (.splitD 1136 (.done 1295 665 [(832,839,111),(920,944,0),(1035,1078,0),(1191,1234,0)])
    (.splitM 8330 (.done 1295 661 [(709,716,107),(920,932,101),(1035,1065,0),(1183,1227,0),(1419,1431,111)])
    (.done 1297 665 [(714,720,111),(925,938,99),(1041,1071,0),(1191,1234,0),(1429,1439,115)]))))
    (.splitM 8283 (.splitD 1232 (.splitM 8236 (.done 1291 708 [(1023,1044,91),(1170,1214,0),(1391,1416,94)])
    (.done 1293 712 [(1029,1051,90),(1176,1220,0),(1400,1424,95)]))
    (.splitM 8236 (.done 1291 708 [(767,768,154),(1023,1038,98),(1170,1210,0),(1382,1416,0)])
    (.done 1293 712 [(1029,1044,98),(1176,1218,0),(1391,1424,0)])))
    (.splitD 1232 (.splitM 8330 (.done 1295 716 [(1035,1058,89),(1183,1227,0),(1410,1431,98)])
    (.splitD 1208 (.done 1297 665 [(712,720,104),(928,932,126),(1041,1065,88),(1190,1234,0),(1424,1439,106)])
    (.done 1297 720 [(1041,1061,92),(1190,1234,0),(1419,1439,99)])))
    (.splitM 8330 (.done 1295 716 [(1035,1051,97),(1183,1226,0),(1400,1431,89)])
    (.done 1297 720 [(1041,1058,96),(1190,1234,0),(1410,1439,91)])))))
    (.splitD 1184 (.splitM 8470 (.splitD 1136 (.splitM 8423 (.done 1299 668 [(837,844,111),(930,949,91),(1047,1085,0),(1206,1240,0)])
    (.done 1301 672 [(842,849,111),(935,955,90),(1052,1091,0),(1214,1247,0)]))
    (.done 1299 672 [(719,720,152),(930,949,91),(1047,1085,0),(1198,1247,0),(1438,1440,152)]))
    (.splitD 1136 (.splitM 8517 (.done 1303 627 [(666,675,100),(847,854,111),(941,961,90),(1058,1097,0),(1222,1254,0)])
    (.done 1305 630 [(671,679,103),(851,860,106),(946,967,89),(1064,1103,0),(1230,1260,0)]))
    (.done 1303 679 [(941,961,90),(1058,1098,0),(1214,1260,0)])))
    (.splitM 8470 (.splitD 1232 (.splitM 8423 (.splitD 1208 (.done 1299 668 [(716,724,104),(930,937,114),(1047,1071,88),(1196,1240,0),(1433,1447,108)])
    (.done 1299 668 [(714,724,99),(1047,1068,91),(1196,1240,0),(1429,1447,102)]))
    (.splitD 1208 (.done 1301 672 [(721,728,108),(935,943,111),(1052,1078,0),(1203,1247,0),(1443,1455,111)])
    (.done 1301 672 [(719,728,102),(1052,1074,90),(1203,1247,0),(1438,1455,103)])))
    (.splitM 8423 (.done 1299 724 [(1047,1064,96),(1196,1240,0),(1419,1447,92)])
    (.done 1301 728 [(1052,1071,94),(1203,1247,0),(1428,1455,93)])))
    (.splitD 1232 (.splitM 8517 (.splitD 1208 (.done 1303 675 [(726,732,111),(941,949,111),(1058,1085,0),(1210,1254,0),(1452,1463,113)])
    (.done 1303 675 [(723,732,102),(1058,1081,89),(1210,1254,0),(1447,1463,105)]))
    (.splitD 1208 (.done 1305 679 [(730,732,137),(946,955,108),(1064,1091,0),(1218,1260,0),(1461,1464,143)])
    (.done 1305 679 [(728,735,108),(1064,1088,89),(1216,1260,0),(1457,1470,110)])))
    (.splitM 8517 (.done 1303 732 [(1058,1078,93),(1210,1254,0),(1438,1463,94)])
    (.done 1305 735 [(1064,1084,93),(1216,1260,0),(1447,1470,96)]))))))
  decide +kernel
private lemma s8190_8564_896_1280 : BadBox 8190 8564 896 1280 := divideD s8190_8564_896_1088 s8190_8564_1088_1280
private lemma s7816_8564_896_1280 : BadBox 7816 8564 896 1280 := divideM s7816_8190_896_1280 s8190_8564_896_1280
private lemma s7816_8564_512_1280 : BadBox 7816 8564 512 1280 := divideD s7816_8564_512_896 s7816_8564_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s8564_9312_512_896 : BadBox 8564 9312 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 8938 (.splitD 704 (.done 1307 920 [])
    (.splitM 8751 (.splitD 800 (.done 1307 1001 [])
    (.splitM 8657 (.done 1307 991 [(1095,1115,93)])
    (.done 1311 1001 [(1108,1126,96)])))
    (.splitD 800 (.done 1315 1022 [])
    (.splitM 8844 (.done 1315 1012 [(1122,1138,99)])
    (.done 1318 1022 [(1135,1150,101)])))))
    (.done 1322 1064 [(1148,1152,131)]))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s8564_8938_896_1088 : BadBox 8564 8938 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 8751 (.splitD 992 (.splitM 8657 (.splitD 944 (.splitM 8610 (.done 1307 555 [(586,592,106),(658,665,106),(713,986,0),(1088,1109,92)])
    (.done 1309 558 [(589,595,107),(662,669,106),(717,991,0),(1095,1115,93)]))
    (.done 1307 595 [(713,1115,0)]))
    (.splitD 944 (.splitM 8704 (.done 1311 560 [(593,598,111),(665,672,106),(721,996,0),(1101,1120,95)])
    (.done 1313 563 [(596,600,116),(669,676,106),(725,1001,0),(1108,1126,96)]))
    (.done 1311 601 [(721,733,95),(787,1126,0)])))
    (.splitM 8657 (.splitD 1040 (.splitM 8610 (.done 1307 592 [(627,634,105),(778,788,101),(856,1109,0),(1254,1267,106)])
    (.done 1309 595 [(630,637,105),(782,793,99),(861,1115,0),(1261,1274,106)]))
    (.splitM 8610 (.done 1307 634 [(856,870,96),(951,1109,0),(1246,1267,95)])
    (.done 1309 637 [(784,788,122),(861,875,96),(956,1115,0),(1253,1274,95)])))
    (.splitD 1040 (.splitM 8704 (.done 1311 598 [(634,640,108),(787,797,102),(865,1120,0),(1269,1280,110)])
    (.done 1313 601 [(638,644,108),(791,802,100),(870,1126,0),(1277,1287,113)]))
    (.splitM 8704 (.done 1311 640 [(787,792,117),(865,880,94),(961,1120,0),(1261,1280,98)])
    (.done 1313 644 [(791,797,113),(870,886,93),(967,1126,0),(1269,1287,99)])))))
    (.splitD 992 (.splitM 8844 (.splitD 944 (.done 1315 569 [(673,1012,0),(1115,1138,91)])
    (.done 1315 607 [(729,1012,0),(1108,1138,0)]))
    (.splitD 944 (.done 1318 575 [(680,1022,0),(1128,1150,92)])
    (.done 1318 613 [(737,1022,0),(1121,1150,0)])))
    (.splitM 8844 (.splitD 1040 (.splitM 8797 (.done 1315 604 [(642,647,113),(795,807,98),(875,1006,0),(1101,1132,0),(1285,1294,115)])
    (.done 1316 607 [(646,648,134),(736,738,137),(799,811,98),(879,1012,0),(1108,1138,0),(1292,1296,134)]))
    (.splitM 8797 (.done 1315 647 [(795,802,110),(875,891,93),(972,1132,0),(1277,1294,101)])
    (.done 1316 607 [(642,650,102),(799,806,110),(879,896,92),(977,1138,0),(1284,1300,102)])))
    (.splitD 1040 (.done 1318 613 [(737,746,102),(804,1150,0)])
    (.splitM 8891 (.done 1318 610 [(646,654,102),(804,811,110),(884,901,92),(982,1144,0),(1292,1307,104)])
    (.done 1320 613 [(650,657,105),(808,816,107),(889,906,92),(987,1150,0),(1300,1314,105)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s8564_8938_1088_1280 : BadBox 8564 8938 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 8751 (.splitD 1184 (.splitM 8657 (.splitD 1136 (.splitM 8610 (.done 1307 634 [(675,682,106),(856,865,106),(951,973,88),(1070,1109,0),(1238,1267,0)])
    (.done 1309 637 [(679,686,106),(861,870,106),(956,979,0),(1076,1115,0),(1245,1274,0)]))
    (.done 1307 686 [(951,973,88),(1070,1111,0),(1230,1274,0)]))
    (.splitD 1136 (.splitM 8704 (.done 1311 640 [(683,690,106),(865,875,104),(961,984,0),(1082,1120,0),(1253,1280,90)])
    (.done 1313 644 [(688,693,114),(870,880,104),(967,990,87),(1088,1126,0),(1261,1287,91)]))
    (.done 1311 693 [(961,984,0),(1082,1125,0),(1245,1287,0)])))
    (.splitM 8657 (.splitD 1232 (.splitM 8610 (.splitD 1208 (.done 1307 682 [(951,961,106),(1070,1098,0),(1226,1267,0)])
    (.done 1307 682 [(733,739,112),(952,958,118),(1070,1094,89),(1223,1267,0),(1466,1478,112)]))
    (.splitD 1208 (.done 1309 686 [(956,967,104),(1076,1105,0),(1233,1274,0)])
    (.done 1309 686 [(737,743,112),(956,964,111),(1076,1101,88),(1230,1274,0),(1475,1486,114)])))
    (.splitM 8610 (.done 1307 682 [(728,739,98),(1070,1091,92),(1223,1267,0),(1456,1478,98)])
    (.done 1309 686 [(733,743,100),(1076,1098,91),(1230,1274,0),(1466,1486,100)])))
    (.splitD 1232 (.done 1311 693 [(742,744,137),(961,978,94),(1082,1118,0),(1237,1287,0),(1485,1488,144)])
    (.splitM 8704 (.done 1311 690 [(737,747,100),(1082,1104,91),(1236,1280,0),(1475,1494,101)])
    (.done 1313 693 [(742,751,103),(1088,1111,90),(1243,1287,0),(1484,1502,103)])))))
    (.splitD 1184 (.splitM 8844 (.splitD 1136 (.splitM 8797 (.done 1315 647 [(692,696,120),(875,885,104),(972,996,0),(1093,1132,0),(1269,1294,92)])
    (.done 1316 650 [(879,891,100),(977,1002,0),(1099,1138,0),(1276,1300,93)]))
    (.splitM 8797 (.done 1315 697 [(972,990,93),(1093,1131,0),(1261,1294,0)])
    (.done 1316 650 [(692,700,104),(880,885,120),(977,996,92),(1099,1138,0),(1268,1300,0)])))
    (.splitD 1136 (.splitM 8891 (.done 1318 654 [(884,896,100),(982,1008,0),(1105,1144,0),(1284,1307,94)])
    (.done 1320 657 [(889,901,100),(987,1014,0),(1111,1150,0),(1292,1314,95)]))
    (.splitM 8891 (.done 1318 654 [(696,704,104),(884,891,112),(982,1002,91),(1105,1144,0),(1276,1307,0)])
    (.done 1320 657 [(700,708,104),(889,896,112),(987,1008,90),(1111,1150,0),(1284,1314,0)]))))
    (.splitM 8844 (.splitD 1232 (.done 1315 700 [(972,990,93),(1093,1131,0),(1253,1300,0)])
    (.splitM 8797 (.done 1315 697 [(747,755,105),(976,978,143),(1093,1118,88),(1250,1294,0),(1494,1509,107)])
    (.splitD 1256 (.done 1316 700 [(754,756,137),(977,984,115),(1099,1124,88),(1256,1300,0),(1508,1512,137)])
    (.done 1316 700 [(751,759,106),(1099,1121,91),(1256,1300,0),(1503,1517,109)]))))
    (.splitD 1232 (.done 1318 708 [(982,1002,91),(1105,1145,0),(1268,1314,0)])
    (.splitM 8891 (.splitD 1256 (.done 1318 704 [(982,990,112),(1105,1131,0),(1264,1307,0)])
    (.done 1318 704 [(756,763,109),(1105,1128,90),(1263,1307,0),(1512,1525,110)]))
    (.splitD 1256 (.done 1320 708 [(987,996,109),(1111,1138,0),(1272,1314,0)])
    (.done 1320 708 [(761,767,112),(1111,1134,90),(1270,1314,0),(1522,1533,114)])))))))
  decide +kernel
private lemma s8564_8938_896_1280 : BadBox 8564 8938 896 1280 := divideD s8564_8938_896_1088 s8564_8938_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s8938_9312_896_1088 : BadBox 8938 9312 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 9125 (.splitD 992 (.splitM 9031 (.splitD 944 (.splitM 8984 (.done 1322 578 [(640,642,134),(687,696,101),(744,1027,0),(1142,1155,104)])
    (.done 1324 581 [(641,646,113),(691,700,101),(748,1032,0),(1148,1161,104)]))
    (.splitM 8984 (.done 1322 578 [(611,616,112),(688,692,119),(744,755,98),(812,1027,0),(1135,1155,94)])
    (.done 1324 581 [(614,620,108),(691,696,114),(748,759,98),(816,1032,0),(1141,1161,94)])))
    (.splitD 944 (.splitM 9078 (.done 1326 584 [(645,650,113),(694,704,99),(752,1038,0),(1155,1167,106)])
    (.done 1328 552 [(581,587,106),(648,653,113),(698,708,99),(756,1043,0),(1162,1173,108)]))
    (.splitM 9078 (.done 1326 584 [(618,623,112),(694,700,110),(752,763,98),(821,1038,0),(1148,1167,96)])
    (.done 1328 587 [(622,624,133),(698,704,110),(756,767,98),(825,1043,0),(1155,1173,97)]))))
    (.splitM 9031 (.splitD 1040 (.done 1322 620 [(744,755,98),(812,1161,0)])
    (.splitM 8984 (.done 1322 616 [(654,660,109),(812,820,107),(893,912,90),(993,1155,0),(1308,1320,109)])
    (.done 1324 620 [(658,664,109),(816,825,105),(898,917,90),(998,1031,0),(1128,1161,0),(1316,1327,111)])))
    (.splitD 1040 (.done 1326 626 [(752,763,98),(821,1043,0),(1141,1173,0)])
    (.splitM 9078 (.done 1326 623 [(661,667,109),(821,830,105),(903,922,90),(1003,1167,0),(1323,1334,111)])
    (.done 1328 626 [(665,671,109),(825,835,103),(907,1043,0),(1141,1173,0),(1331,1341,114)])))))
    (.splitD 992 (.splitM 9218 (.splitD 944 (.splitM 9171 (.done 1330 555 [(584,590,106),(651,657,109),(701,711,99),(760,1048,0),(1168,1179,108)])
    (.done 1331 558 [(587,593,107),(655,660,113),(705,715,99),(764,1053,0),(1175,1185,111)]))
    (.splitM 9171 (.done 1330 590 [(701,707,111),(760,772,97),(829,1048,0),(1161,1179,97)])
    (.done 1331 593 [(705,711,111),(764,776,97),(833,1053,0),(1168,1185,98)])))
    (.splitD 944 (.splitM 9265 (.done 1333 561 [(591,596,111),(658,664,109),(709,719,99),(768,1058,0),(1182,1191,113)])
    (.done 1335 563 [(594,598,116),(661,668,106),(712,1064,0),(1188,1196,116)]))
    (.done 1333 598 [(709,719,99),(768,1064,0),(1175,1196,94)])))
    (.splitM 9218 (.splitD 1040 (.done 1330 632 [(760,772,97),(829,1053,0),(1155,1185,0)])
    (.done 1330 632 [(669,672,125),(829,844,94),(912,1185,0),(1339,1344,130)]))
    (.splitD 1040 (.splitM 9265 (.done 1333 596 [(629,635,108),(768,776,106),(838,853,94),(921,1058,0),(1168,1191,92)])
    (.done 1335 598 [(632,638,108),(772,780,106),(842,1064,0),(1175,1196,94)]))
    (.done 1333 638 [(838,853,94),(921,1196,0)])))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s8938_9312_1088_1280 : BadBox 8938 9312 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 9125 (.splitD 1184 (.splitM 9031 (.splitD 1136 (.splitM 8984 (.done 1322 660 [(893,906,98),(993,1019,0),(1117,1155,0),(1300,1320,97)])
    (.done 1324 664 [(898,911,99),(998,1025,0),(1123,1161,0),(1308,1327,99)]))
    (.splitM 8984 (.done 1322 660 [(704,711,107),(893,901,110),(993,1013,91),(1117,1155,0),(1292,1320,89)])
    (.done 1324 664 [(709,715,111),(898,906,110),(998,1019,90),(1123,1161,0),(1300,1327,90)])))
    (.splitD 1136 (.splitM 9078 (.done 1326 667 [(903,917,97),(1003,1031,0),(1128,1167,0),(1315,1334,99)])
    (.done 1328 671 [(907,922,96),(1008,1173,0),(1323,1341,100)]))
    (.splitM 9078 (.done 1326 667 [(713,718,115),(903,911,110),(1003,1025,89),(1128,1167,0),(1307,1334,91)])
    (.done 1328 671 [(717,720,127),(907,917,105),(1008,1031,88),(1134,1173,0),(1315,1341,92)]))))
    (.splitM 9031 (.splitD 1232 (.done 1322 715 [(993,1013,91),(1117,1158,0),(1284,1327,0)])
    (.splitM 8984 (.done 1322 711 [(765,768,128),(993,1001,112),(1117,1144,0),(1276,1320,0),(1531,1536,133)])
    (.done 1324 715 [(998,1007,109),(1123,1151,0),(1284,1327,0)])))
    (.splitD 1232 (.done 1326 722 [(1003,1025,89),(1128,1171,0),(1299,1341,0)])
    (.done 1326 722 [(1003,1019,96),(1128,1165,0),(1291,1341,0)]))))
    (.splitD 1184 (.splitM 9218 (.splitD 1136 (.splitM 9171 (.done 1330 674 [(832,834,140),(912,927,96),(1013,1043,0),(1141,1179,0),(1331,1347,103)])
    (.done 1331 632 [(669,677,103),(833,839,115),(917,932,96),(1019,1185,0),(1339,1354,104)]))
    (.splitM 9171 (.done 1330 674 [(912,922,105),(1013,1037,87),(1140,1179,0),(1323,1347,93)])
    (.done 1331 677 [(917,927,105),(1019,1043,0),(1146,1185,0),(1331,1354,95)])))
    (.splitD 1136 (.splitM 9265 (.splitD 1112 (.done 1333 635 [(675,681,110),(838,844,115),(921,937,94),(1024,1055,0),(1158,1191,0),(1351,1361,114)])
    (.done 1333 635 [(673,681,103),(921,935,97),(1024,1052,0),(1154,1191,0),(1347,1361,106)]))
    (.done 1335 638 [(677,684,106),(842,848,115),(926,943,93),(1029,1060,0),(1161,1196,0),(1354,1367,108)]))
    (.splitM 9265 (.done 1333 681 [(921,932,103),(1024,1049,0),(1152,1191,0),(1339,1361,96)])
    (.done 1335 684 [(926,937,103),(1029,1054,0),(1158,1196,0),(1346,1367,97)]))))
    (.splitM 9218 (.splitD 1232 (.splitM 9171 (.done 1330 674 [(717,726,102),(1013,1031,94),(1140,1178,0),(1315,1347,0)])
    (.done 1331 677 [(721,729,105),(1019,1037,94),(1146,1185,0),(1323,1354,0)]))
    (.done 1330 729 [(1013,1031,94),(1140,1178,0),(1307,1354,0)]))
    (.splitD 1232 (.splitM 9265 (.done 1333 681 [(726,733,108),(1024,1043,93),(1152,1191,0),(1331,1361,89)])
    (.done 1335 684 [(730,736,112),(928,932,126),(1029,1048,93),(1158,1196,0),(1338,1367,89)]))
    (.done 1333 736 [(1024,1042,94),(1152,1191,0),(1323,1367,0)])))))
  decide +kernel
private lemma s8938_9312_896_1280 : BadBox 8938 9312 896 1280 := divideD s8938_9312_896_1088 s8938_9312_1088_1280
private lemma s8564_9312_896_1280 : BadBox 8564 9312 896 1280 := divideM s8564_8938_896_1280 s8938_9312_896_1280
private lemma s8564_9312_512_1280 : BadBox 8564 9312 512 1280 := divideD s8564_9312_512_896 s8564_9312_896_1280
private lemma s7816_9312_512_1280 : BadBox 7816 9312 512 1280 := divideM s7816_8564_512_1280 s8564_9312_512_1280
private lemma s6320_9312_512_1280 : BadBox 6320 9312 512 1280 := divideM s6320_7816_512_1280 s7816_9312_512_1280
private lemma s3328_9312_512_1280 : BadBox 3328 9312 512 1280 := divideM s3328_6320_512_1280 s6320_9312_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s9312_10060_512_896 : BadBox 9312 10060 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 9686 (.done 1337 1105 [])
    (.splitD 704 (.done 1351 938 [])
    (.splitM 9873 (.done 1351 1126 [])
    (.splitD 800 (.done 1358 1032 [])
    (.splitM 9966 (.done 1358 1023 [(1122,1136,102)])
    (.done 1361 1032 [(1133,1147,102)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s9312_9686_896_1088 : BadBox 9312 9686 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 9499 (.splitD 992 (.splitM 9405 (.splitD 944 (.done 1337 569 [(597,600,123),(665,1074,0),(1195,1200,127)])
    (.splitM 9358 (.done 1337 601 [(716,723,108),(776,1069,0),(1188,1202,103)])
    (.done 1339 604 [(719,727,105),(779,1074,0),(1195,1208,105)])))
    (.splitD 944 (.done 1340 574 [(671,1084,0)])
    (.splitM 9452 (.done 1340 607 [(723,731,105),(783,1079,0),(1201,1214,105)])
    (.done 1342 574 [(604,610,107),(727,735,105),(787,1084,0),(1208,1220,107)]))))
    (.splitM 9405 (.splitD 1040 (.splitM 9358 (.done 1337 601 [(636,641,113),(776,784,106),(846,1069,0),(1181,1202,94)])
    (.done 1339 604 [(639,645,108),(779,789,101),(850,1074,0),(1188,1208,95)]))
    (.done 1337 645 [(846,1208,0)]))
    (.splitD 1040 (.splitM 9452 (.done 1340 607 [(643,648,113),(783,793,101),(855,1079,0),(1195,1214,96)])
    (.done 1342 610 [(647,648,150),(787,797,102),(859,1084,0),(1201,1220,97)]))
    (.splitM 9452 (.done 1340 648 [(784,788,122),(855,867,99),(940,1079,0),(1188,1214,89)])
    (.done 1342 651 [(787,793,113),(859,872,98),(945,1084,0),(1194,1220,89)])))))
    (.splitD 992 (.splitM 9592 (.splitD 944 (.done 1344 580 [(678,1095,0)])
    (.splitM 9545 (.done 1344 577 [(607,613,107),(730,739,102),(791,1089,0),(1215,1226,109)])
    (.done 1346 580 [(610,616,107),(734,742,105),(795,1095,0),(1221,1231,112)])))
    (.splitD 944 (.done 1347 1105 [])
    (.splitM 9639 (.done 1347 583 [(614,619,112),(688,689,151),(737,746,102),(799,1100,0),(1228,1237,114)])
    (.done 1349 585 [(617,622,112),(688,693,114),(741,750,103),(803,1105,0),(1235,1243,117)]))))
    (.splitM 9592 (.splitD 1040 (.done 1344 616 [(736,738,137),(791,1095,0),(1208,1231,92)])
    (.splitM 9545 (.done 1344 613 [(647,654,105),(791,797,113),(863,877,96),(949,1089,0),(1201,1226,90)])
    (.done 1346 616 [(650,657,105),(795,801,113),(867,881,96),(954,1095,0),(1208,1231,92)])))
    (.splitD 1040 (.splitM 9639 (.done 1347 619 [(737,742,116),(799,810,100),(872,1100,0),(1221,1237,101)])
    (.done 1349 622 [(741,746,116),(803,814,100),(876,1105,0),(1228,1243,102)]))
    (.splitM 9639 (.done 1347 619 [(654,660,109),(799,805,114),(872,886,96),(959,1100,0),(1214,1237,92)])
    (.done 1349 622 [(657,663,109),(803,810,110),(876,891,95),(963,1105,0),(1221,1243,94)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s9312_9686_1088_1280 : BadBox 9312 9686 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 9499 (.splitD 1184 (.splitM 9405 (.splitD 1136 (.splitM 9358 (.done 1337 641 [(681,687,110),(846,853,111),(931,948,93),(1034,1066,0),(1168,1202,0),(1362,1374,110)])
    (.splitD 1112 (.done 1339 645 [(850,858,108),(935,953,92),(1039,1072,0),(1178,1208,0)])
    (.done 1339 645 [(685,691,110),(935,950,96),(1039,1069,0),(1174,1208,0),(1370,1381,112)])))
    (.splitM 9358 (.done 1337 687 [(931,942,103),(1034,1060,0),(1164,1202,0),(1354,1374,98)])
    (.done 1339 691 [(935,948,100),(1039,1066,0),(1169,1208,0),(1362,1381,99)])))
    (.splitD 1136 (.splitM 9452 (.done 1340 648 [(689,694,114),(855,862,112),(940,958,92),(1045,1078,0),(1181,1214,0),(1378,1387,117)])
    (.done 1342 651 [(693,696,126),(859,867,109),(945,963,92),(1050,1084,0),(1188,1220,0),(1386,1392,126)]))
    (.splitM 9452 (.done 1340 694 [(940,953,100),(1045,1072,0),(1175,1214,0),(1370,1387,102)])
    (.done 1342 651 [(689,697,104),(945,958,100),(1050,1078,0),(1181,1220,0),(1378,1394,104)]))))
    (.splitM 9405 (.splitD 1232 (.splitM 9358 (.done 1337 687 [(734,740,112),(931,937,117),(1034,1054,92),(1164,1202,0),(1346,1374,90)])
    (.splitD 1208 (.done 1339 691 [(935,942,114),(1039,1060,91),(1169,1208,0),(1358,1381,95)])
    (.done 1339 691 [(738,744,112),(1039,1057,95),(1169,1208,0),(1354,1381,91)])))
    (.splitM 9358 (.done 1337 687 [(730,740,100),(1034,1048,100),(1164,1198,0),(1338,1374,0)])
    (.done 1339 691 [(734,744,100),(1039,1054,99),(1169,1205,0),(1346,1381,0)])))
    (.splitD 1232 (.splitM 9452 (.done 1340 694 [(743,744,153),(940,948,111),(1045,1066,91),(1175,1214,0),(1362,1387,93)])
    (.done 1342 697 [(945,953,111),(1050,1072,90),(1181,1220,0),(1370,1394,94)]))
    (.splitM 9452 (.done 1340 694 [(738,747,103),(1045,1060,99),(1175,1211,0),(1354,1387,0)])
    (.done 1342 697 [(742,751,103),(1050,1066,97),(1181,1218,0),(1362,1394,0)])))))
    (.splitD 1184 (.splitM 9592 (.splitD 1136 (.done 1344 657 [(863,876,98),(949,1231,0)])
    (.splitM 9545 (.done 1344 701 [(949,963,98),(1055,1084,0),(1187,1226,0),(1385,1401,104)])
    (.done 1346 657 [(696,704,104),(954,968,98),(1060,1089,0),(1194,1231,0),(1393,1407,107)])))
    (.splitD 1136 (.done 1347 663 [(872,886,96),(959,1105,0),(1208,1243,0)])
    (.splitM 9639 (.done 1347 660 [(700,707,107),(959,974,97),(1065,1095,0),(1201,1237,0),(1401,1414,109)])
    (.done 1349 663 [(704,711,107),(880,881,157),(963,979,95),(1071,1101,0),(1207,1243,0),(1409,1421,111)]))))
    (.splitM 9592 (.splitD 1232 (.splitM 9545 (.done 1344 701 [(949,958,108),(1055,1078,89),(1187,1226,0),(1377,1401,94)])
    (.done 1346 704 [(954,963,108),(1060,1083,89),(1193,1231,0),(1385,1407,96)]))
    (.splitM 9545 (.done 1344 701 [(747,754,109),(1055,1072,96),(1187,1225,0),(1369,1401,0)])
    (.done 1346 704 [(751,758,109),(1060,1077,96),(1193,1231,0),(1377,1407,89)])))
    (.splitD 1232 (.splitM 9639 (.done 1347 707 [(959,968,108),(1065,1089,89),(1199,1237,0),(1393,1414,98)])
    (.done 1349 711 [(963,974,104),(1071,1095,89),(1204,1243,0),(1401,1421,99)]))
    (.splitM 9639 (.done 1347 707 [(755,762,109),(1065,1083,95),(1199,1237,0),(1385,1414,90)])
    (.done 1349 711 [(759,765,112),(1071,1089,95),(1204,1243,0),(1393,1421,91)]))))))
  decide +kernel
private lemma s9312_9686_896_1280 : BadBox 9312 9686 896 1280 := divideD s9312_9686_896_1088 s9312_9686_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s9686_10060_896_1088 : BadBox 9686 10060 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 9873 (.splitD 992 (.splitM 9779 (.splitD 944 (.done 1351 1004 [(1092,1115,90)])
    (.done 1351 591 [(621,624,124),(691,700,101),(745,1115,0),(1242,1248,124)]))
    (.done 1354 1126 []))
    (.splitM 9779 (.splitD 1040 (.splitM 9732 (.done 1351 625 [(745,750,116),(807,818,100),(880,1110,0),(1235,1249,104)])
    (.done 1353 628 [(748,754,112),(811,823,98),(884,1115,0),(1241,1255,104)]))
    (.splitM 9732 (.done 1351 625 [(661,666,113),(807,814,110),(880,895,95),(968,1110,0),(1228,1249,95)])
    (.done 1353 628 [(664,669,114),(811,818,110),(884,900,94),(973,1115,0),(1234,1255,95)])))
    (.splitD 1040 (.splitM 9826 (.done 1354 631 [(752,758,112),(814,827,96),(889,1121,0),(1248,1261,106)])
    (.done 1356 634 [(755,762,109),(818,831,96),(893,1126,0),(1255,1267,108)]))
    (.splitM 9826 (.done 1354 631 [(668,672,119),(814,822,107),(889,905,94),(977,1121,0),(1241,1261,96)])
    (.done 1356 634 [(818,827,105),(893,909,94),(982,1126,0),(1248,1267,97)])))))
    (.splitD 992 (.splitM 9966 (.done 1358 1136 [])
    (.splitD 944 (.done 1361 574 [(664,1032,0),(1127,1147,94)])
    (.done 1361 607 [(711,1147,0)])))
    (.splitM 9966 (.splitD 1040 (.splitM 9919 (.done 1358 599 [(630,636,108),(759,766,109),(822,835,97),(897,1131,0),(1261,1272,110)])
    (.done 1360 602 [(634,639,112),(763,770,109),(826,1136,0),(1268,1278,112)]))
    (.done 1358 639 [(822,835,97),(897,1136,0),(1255,1278,93)]))
    (.splitD 1040 (.splitM 10013 (.done 1361 605 [(637,642,113),(766,774,106),(830,844,95),(906,1141,0),(1275,1284,115)])
    (.done 1363 607 [(640,645,113),(770,777,109),(834,848,95),(910,1147,0),(1281,1290,115)]))
    (.splitM 10013 (.done 1361 642 [(830,839,105),(906,1141,0),(1268,1284,102)])
    (.done 1363 645 [(834,844,103),(910,1147,0),(1275,1290,103)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s9686_10060_1088_1280 : BadBox 9686 10060 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 9873 (.splitD 1184 (.splitM 9779 (.splitD 1136 (.done 1351 669 [(880,895,95),(968,1115,0),(1221,1255,0)])
    (.splitM 9732 (.splitD 1160 (.done 1351 666 [(880,886,116),(968,984,96),(1076,1107,0),(1218,1249,0)])
    (.done 1351 666 [(708,714,111),(968,981,100),(1076,1104,0),(1214,1249,0),(1417,1427,115)]))
    (.done 1353 669 [(712,717,115),(884,890,116),(973,989,96),(1081,1113,0),(1221,1255,0),(1424,1434,115)])))
    (.splitD 1136 (.done 1354 676 [(889,905,94),(977,1126,0),(1234,1267,0)])
    (.splitM 9826 (.done 1354 673 [(716,720,120),(889,895,116),(977,994,94),(1086,1119,0),(1227,1261,0),(1432,1440,120)])
    (.done 1356 676 [(893,900,113),(982,1000,93),(1091,1125,0),(1234,1267,0)]))))
    (.splitM 9779 (.splitD 1232 (.splitM 9732 (.done 1351 714 [(968,979,104),(1076,1101,88),(1210,1249,0),(1409,1427,101)])
    (.done 1353 669 [(708,717,102),(973,984,104),(1081,1107,0),(1216,1255,0),(1416,1434,102)]))
    (.splitM 9732 (.done 1351 714 [(764,768,122),(1076,1095,94),(1210,1249,0),(1401,1427,93)])
    (.done 1353 717 [(976,979,134),(1081,1101,93),(1216,1255,0),(1408,1434,93)])))
    (.splitD 1232 (.splitM 9826 (.splitD 1208 (.done 1354 673 [(714,721,107),(977,989,102),(1086,1113,0),(1224,1261,0),(1428,1441,109)])
    (.done 1354 673 [(712,721,102),(977,986,109),(1086,1110,89),(1222,1261,0),(1424,1441,103)]))
    (.done 1356 676 [(716,724,104),(982,994,102),(1091,1119,0),(1228,1267,0),(1432,1447,106)]))
    (.splitM 9826 (.done 1354 721 [(977,984,115),(1086,1107,92),(1222,1261,0),(1416,1441,94)])
    (.done 1356 724 [(982,989,115),(1091,1113,91),(1228,1267,0),(1424,1447,96)])))))
    (.splitD 1184 (.splitM 9966 (.splitD 1136 (.done 1358 682 [(897,914,92),(987,1136,0),(1248,1278,0)])
    (.done 1358 682 [(897,909,100),(987,1278,0)]))
    (.splitD 1136 (.splitM 10013 (.done 1361 642 [(679,685,110),(832,835,130),(906,919,99),(996,1141,0),(1261,1284,93)])
    (.done 1363 645 [(682,688,110),(834,839,119),(910,923,99),(1001,1147,0),(1268,1290,94)]))
    (.done 1361 688 [(906,918,101),(996,1147,0),(1254,1290,0)])))
    (.splitM 9966 (.splitD 1232 (.splitM 9919 (.done 1358 679 [(720,727,108),(987,999,103),(1097,1124,0),(1234,1272,0),(1440,1454,108)])
    (.done 1360 682 [(723,731,105),(991,1005,99),(1102,1130,0),(1241,1278,0),(1447,1461,108)]))
    (.splitM 9919 (.done 1358 727 [(987,994,115),(1097,1118,92),(1234,1272,0),(1432,1454,97)])
    (.done 1360 731 [(991,999,112),(1102,1124,91),(1239,1278,0),(1439,1461,97)])))
    (.splitD 1232 (.splitM 10013 (.done 1361 685 [(727,734,108),(996,1010,99),(1107,1136,0),(1247,1284,0),(1455,1467,111)])
    (.done 1363 688 [(731,737,112),(1001,1015,99),(1112,1142,0),(1254,1290,0),(1463,1474,114)]))
    (.splitM 10013 (.splitD 1256 (.done 1361 685 [(725,734,102),(996,1005,109),(1107,1130,90),(1245,1284,0),(1451,1467,105)])
    (.done 1361 734 [(1000,1002,144),(1107,1127,94),(1245,1284,0),(1447,1467,100)]))
    (.splitD 1256 (.done 1363 688 [(729,737,105),(1001,1010,109),(1112,1136,90),(1251,1290,0),(1459,1474,106)])
    (.done 1363 737 [(1001,1007,119),(1112,1133,93),(1251,1290,0),(1455,1474,101)])))))))
  decide +kernel
private lemma s9686_10060_896_1280 : BadBox 9686 10060 896 1280 := divideD s9686_10060_896_1088 s9686_10060_1088_1280
private lemma s9312_10060_896_1280 : BadBox 9312 10060 896 1280 := divideM s9312_9686_896_1280 s9686_10060_896_1280
private lemma s9312_10060_512_1280 : BadBox 9312 10060 512 1280 := divideD s9312_10060_512_896 s9312_10060_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s10060_10808_512_896 : BadBox 10060 10808 512 896 := by
  apply plan_sound _ _ _ _
    (.splitM 10434 (.done 1365 1069 [(1145,1152,118)])
    (.done 1378 1107 []))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s10060_10434_896_1088 : BadBox 10060 10434 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 10247 (.splitD 992 (.splitM 10153 (.splitD 944 (.done 1365 579 [(670,1041,0),(1139,1157,97)])
    (.done 1365 613 [(718,1041,0),(1133,1157,90)]))
    (.splitD 944 (.done 1368 584 [(640,641,150),(676,1051,0),(1151,1167,100)])
    (.done 1368 618 [(725,1051,0),(1145,1167,92)])))
    (.splitM 10153 (.splitD 1040 (.done 1365 613 [(644,648,118),(773,1157,0),(1288,1296,118)])
    (.splitM 10106 (.done 1365 648 [(838,848,103),(914,1152,0),(1281,1296,103)])
    (.done 1366 651 [(842,852,103),(918,1157,0),(1288,1302,105)])))
    (.splitD 1040 (.done 1368 618 [(781,1167,0)])
    (.splitM 10200 (.done 1368 654 [(784,785,154),(846,856,103),(923,1162,0),(1295,1307,109)])
    (.done 1370 618 [(650,657,105),(784,789,117),(850,861,101),(927,1167,0),(1301,1313,109)])))))
    (.splitD 992 (.splitM 10340 (.splitD 944 (.done 1371 1060 [(1162,1178,100)])
    (.done 1371 624 [(688,690,135),(731,1060,0),(1156,1178,92)]))
    (.splitD 944 (.done 1375 1069 [(1174,1188,103)])
    (.done 1375 594 [(623,624,149),(689,697,104),(738,1069,0),(1168,1188,95)])))
    (.splitM 10340 (.splitD 1040 (.done 1371 624 [(736,739,128),(788,1178,0)])
    (.splitM 10293 (.done 1371 621 [(654,660,109),(788,793,117),(853,865,99),(931,1173,0),(1308,1319,111)])
    (.done 1373 624 [(657,663,109),(791,797,113),(857,869,99),(935,1178,0),(1315,1325,113)])))
    (.splitD 1040 (.done 1375 629 [(738,746,105),(795,1188,0)])
    (.splitM 10387 (.done 1375 627 [(660,666,109),(795,801,113),(861,873,99),(940,1183,0),(1321,1331,113)])
    (.done 1376 629 [(664,669,114),(799,805,114),(865,878,98),(944,1188,0),(1328,1337,116)]))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s10060_10434_1088_1280 : BadBox 10060 10434 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 10247 (.splitD 1184 (.splitM 10153 (.splitD 1136 (.splitM 10106 (.done 1365 648 [(686,691,114),(838,844,115),(914,928,97),(1006,1152,0),(1274,1296,95)])
    (.done 1366 651 [(690,694,120),(842,848,115),(918,933,96),(1010,1157,0),(1281,1302,96)]))
    (.done 1365 694 [(914,928,97),(1006,1157,0),(1268,1302,0)]))
    (.splitD 1136 (.splitM 10200 (.done 1368 654 [(693,696,126),(846,852,115),(923,937,98),(1015,1162,0),(1288,1307,98)])
    (.done 1370 657 [(850,856,115),(927,942,96),(1020,1167,0),(1294,1313,98)]))
    (.splitM 10200 (.done 1368 698 [(923,932,108),(1015,1036,90),(1128,1162,0),(1281,1307,91)])
    (.done 1370 657 [(693,701,104),(927,937,105),(1020,1041,91),(1133,1167,0),(1288,1313,92)]))))
    (.splitM 10153 (.splitD 1232 (.splitM 10106 (.done 1365 691 [(735,741,112),(1006,1020,99),(1117,1148,0),(1261,1296,0),(1471,1481,116)])
    (.done 1366 694 [(739,744,116),(1010,1025,98),(1122,1154,0),(1267,1302,0),(1479,1487,121)]))
    (.splitM 10106 (.splitD 1256 (.done 1365 691 [(733,741,105),(1006,1015,110),(1117,1142,89),(1257,1296,0),(1467,1481,108)])
    (.done 1365 741 [(1006,1012,119),(1117,1139,92),(1257,1296,0),(1463,1481,102)]))
    (.splitD 1256 (.done 1366 694 [(737,744,108),(1010,1020,107),(1122,1148,88),(1264,1302,0),(1475,1487,112)])
    (.done 1366 694 [(735,744,102),(1010,1017,115),(1122,1145,91),(1263,1302,0),(1471,1487,105)]))))
    (.splitD 1232 (.done 1368 701 [(743,744,153),(928,932,126),(1015,1036,90),(1128,1165,0),(1274,1313,0),(1486,1488,153)])
    (.splitM 10200 (.splitD 1256 (.done 1368 698 [(741,747,112),(1015,1025,107),(1128,1153,89),(1271,1307,0),(1482,1494,112)])
    (.done 1368 698 [(739,747,105),(1015,1023,112),(1128,1150,92),(1269,1307,0),(1478,1494,105)]))
    (.splitD 1256 (.done 1370 701 [(745,751,112),(1020,1031,105),(1133,1159,88),(1277,1313,0),(1490,1501,114)])
    (.done 1370 701 [(743,751,105),(1020,1028,113),(1133,1156,91),(1275,1313,0),(1486,1501,107)]))))))
    (.splitD 1184 (.splitM 10340 (.splitD 1136 (.splitM 10293 (.done 1371 660 [(853,861,108),(931,947,95),(1024,1173,0),(1301,1319,100)])
    (.done 1373 663 [(857,865,109),(935,951,95),(1029,1178,0),(1308,1325,101)]))
    (.splitM 10293 (.done 1371 660 [(697,704,107),(931,942,103),(1024,1173,0),(1294,1319,92)])
    (.done 1373 663 [(700,707,107),(935,946,103),(1029,1178,0),(1301,1325,93)])))
    (.splitD 1136 (.splitM 10387 (.done 1375 666 [(861,869,109),(940,956,95),(1034,1183,0),(1314,1331,101)])
    (.done 1376 669 [(865,873,109),(944,961,94),(1038,1188,0),(1321,1337,103)]))
    (.splitM 10387 (.done 1375 666 [(704,710,111),(940,951,103),(1034,1183,0),(1308,1331,94)])
    (.done 1376 669 [(707,713,111),(944,956,102),(1038,1188,0),(1314,1337,94)]))))
    (.splitM 10340 (.splitD 1232 (.splitM 10293 (.done 1371 704 [(931,937,117),(1024,1041,95),(1138,1171,0),(1287,1319,0)])
    (.done 1373 707 [(935,942,114),(1029,1046,96),(1143,1177,0),(1294,1325,0)]))
    (.splitM 10293 (.splitD 1256 (.done 1371 704 [(749,754,116),(1024,1036,103),(1138,1165,0),(1284,1319,0),(1498,1507,119)])
    (.done 1371 704 [(747,754,109),(1024,1033,110),(1138,1162,90),(1281,1319,0),(1494,1507,110)]))
    (.done 1373 707 [(751,757,112),(1029,1041,104),(1143,1171,0),(1287,1325,0),(1502,1514,112)])))
    (.splitD 1232 (.splitM 10387 (.done 1375 710 [(940,946,117),(1034,1051,96),(1148,1183,0),(1301,1331,0)])
    (.done 1376 713 [(944,951,114),(1038,1057,93),(1154,1188,0),(1307,1337,0)]))
    (.splitM 10387 (.done 1375 710 [(755,761,112),(1034,1046,104),(1148,1177,0),(1294,1331,0),(1510,1521,114)])
    (.splitD 1256 (.done 1376 713 [(1038,1051,102),(1154,1183,0),(1304,1337,0)])
    (.done 1376 713 [(758,764,112),(1038,1049,106),(1154,1180,89),(1301,1337,0),(1517,1528,114)])))))))
  decide +kernel
private lemma s10060_10434_896_1280 : BadBox 10060 10434 896 1280 := divideD s10060_10434_896_1088 s10060_10434_1088_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s10434_10808_896_1088 : BadBox 10434 10808 896 1088 := by
  apply plan_sound _ _ _ _
    (.splitM 10621 (.splitD 992 (.splitM 10527 (.splitD 944 (.done 1378 1079 [(1186,1199,105)])
    (.done 1378 600 [(695,703,104),(745,1079,0),(1180,1199,96)]))
    (.splitD 944 (.done 1381 573 [(598,600,132),(657,1088,0),(1197,1200,139)])
    (.done 1381 605 [(701,1088,0),(1191,1209,98)])))
    (.splitM 10527 (.splitD 1040 (.done 1378 635 [(745,754,103),(802,1079,0),(1174,1199,90)])
    (.splitM 10480 (.done 1378 632 [(667,671,119),(802,808,114),(869,882,98),(948,1193,0),(1335,1342,122)])
    (.done 1379 635 [(670,672,135),(806,812,114),(873,886,98),(952,1079,0),(1174,1199,90),(1341,1344,141)])))
    (.splitD 1040 (.splitM 10574 (.done 1381 602 [(632,638,108),(751,757,112),(809,820,100),(877,1083,0),(1185,1204,96)])
    (.done 1383 605 [(635,640,112),(755,761,112),(813,824,100),(881,1088,0),(1191,1209,98)]))
    (.done 1381 640 [(809,820,100),(877,1209,0)]))))
    (.splitD 992 (.splitM 10714 (.splitD 944 (.done 1384 578 [(663,1097,0)])
    (.done 1384 610 [(708,1097,0),(1203,1219,101)]))
    (.splitD 944 (.done 1387 583 [(669,1107,0)])
    (.done 1387 615 [(714,1107,0),(1215,1230,102)])))
    (.splitM 10714 (.splitD 1040 (.splitM 10667 (.done 1384 607 [(638,643,113),(758,764,112),(817,828,100),(885,1093,0),(1197,1214,99)])
    (.done 1386 610 [(641,646,113),(761,768,109),(820,832,98),(888,1097,0),(1203,1219,101)]))
    (.done 1384 646 [(817,828,100),(885,1219,0)]))
    (.splitD 1040 (.done 1387 615 [(644,648,118),(765,775,101),(824,1107,0),(1209,1230,94)])
    (.done 1387 651 [(824,836,98),(892,1230,0)])))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s10434_10808_1088_1280 : BadBox 10434 10808 1088 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 10621 (.splitD 1184 (.splitM 10527 (.splitD 1136 (.splitM 10480 (.done 1378 632 [(664,671,106),(869,878,106),(948,965,94),(1043,1193,0),(1328,1342,106)])
    (.done 1379 635 [(667,674,106),(873,882,106),(952,970,93),(1048,1199,0),(1334,1348,106)]))
    (.splitM 10480 (.done 1378 671 [(711,716,115),(948,960,102),(1043,1193,0),(1321,1342,96)])
    (.done 1379 674 [(715,719,120),(952,965,100),(1048,1199,0),(1328,1348,98)])))
    (.splitD 1136 (.splitM 10574 (.done 1381 638 [(670,677,106),(877,886,106),(957,1204,0),(1341,1354,108)])
    (.done 1383 640 [(674,680,110),(881,890,107),(961,979,93),(1057,1209,0),(1348,1360,110)]))
    (.splitM 10574 (.done 1381 677 [(718,720,136),(880,882,141),(957,970,100),(1052,1204,0),(1334,1354,98)])
    (.done 1383 680 [(881,886,120),(961,975,98),(1057,1209,0),(1341,1360,99)]))))
    (.splitM 10527 (.splitD 1232 (.splitM 10480 (.done 1378 716 [(948,956,111),(1043,1062,93),(1159,1193,0),(1314,1342,90)])
    (.done 1379 674 [(711,719,104),(952,960,111),(1048,1067,93),(1164,1199,0),(1321,1348,91)]))
    (.splitM 10480 (.done 1378 716 [(762,767,117),(1043,1056,102),(1159,1188,0),(1307,1342,0),(1525,1534,119)])
    (.done 1379 719 [(766,768,138),(1048,1062,100),(1164,1194,0),(1314,1348,0),(1533,1536,144)])))
    (.splitD 1232 (.splitM 10574 (.done 1381 677 [(715,722,108),(957,965,111),(1052,1072,92),(1169,1204,0),(1327,1354,91)])
    (.done 1383 680 [(718,726,105),(961,970,109),(1057,1077,93),(1174,1209,0),(1334,1360,92)]))
    (.done 1381 726 [(1052,1072,92),(1169,1206,0),(1321,1360,0)]))))
    (.splitD 1184 (.splitM 10714 (.splitD 1136 (.splitM 10667 (.done 1384 643 [(677,683,110),(885,895,104),(965,1214,0),(1355,1366,112)])
    (.done 1386 646 [(680,686,110),(888,899,102),(969,1219,0),(1361,1372,112)]))
    (.splitM 10667 (.done 1384 683 [(885,890,120),(965,979,99),(1062,1214,0),(1348,1366,100)])
    (.done 1386 686 [(888,894,116),(969,984,97),(1066,1219,0),(1354,1372,101)])))
    (.splitD 1136 (.splitM 10761 (.done 1387 649 [(684,689,114),(892,903,102),(974,1225,0),(1368,1378,114)])
    (.done 1389 651 [(687,692,114),(896,907,102),(978,1230,0),(1375,1383,119)]))
    (.splitM 10761 (.done 1387 689 [(892,899,113),(974,989,97),(1071,1225,0),(1361,1378,102)])
    (.done 1389 692 [(896,903,113),(978,993,97),(1076,1230,0),(1368,1383,105)]))))
    (.splitM 10714 (.splitD 1232 (.splitM 10667 (.done 1384 683 [(722,729,108),(965,974,109),(1062,1083,92),(1180,1214,0),(1341,1366,93)])
    (.done 1386 686 [(725,732,108),(969,979,106),(1066,1088,91),(1185,1219,0),(1347,1372,93)]))
    (.done 1384 732 [(1062,1082,93),(1180,1218,0),(1334,1372,0)]))
    (.splitD 1232 (.splitM 10761 (.done 1387 689 [(729,735,111),(974,984,106),(1071,1093,91),(1190,1225,0),(1354,1378,94)])
    (.done 1389 692 [(733,738,116),(978,988,107),(1076,1098,91),(1195,1230,0),(1361,1383,96)]))
    (.splitM 10761 (.done 1387 735 [(976,979,134),(1071,1088,96),(1190,1224,0),(1347,1378,0)])
    (.done 1389 738 [(978,984,118),(1076,1093,97),(1195,1229,0),(1354,1383,90)]))))))
  decide +kernel
private lemma s10434_10808_896_1280 : BadBox 10434 10808 896 1280 := divideD s10434_10808_896_1088 s10434_10808_1088_1280
private lemma s10060_10808_896_1280 : BadBox 10060 10808 896 1280 := divideM s10060_10434_896_1280 s10434_10808_896_1280
private lemma s10060_10808_512_1280 : BadBox 10060 10808 512 1280 := divideD s10060_10808_512_896 s10060_10808_896_1280
private lemma s9312_10808_512_1280 : BadBox 9312 10808 512 1280 := divideM s9312_10060_512_1280 s10060_10808_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s10808_11556_512_896 : BadBox 10808 11556 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1390 1152 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s10808_11182_896_1280 : BadBox 10808 11182 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 10995 (.splitD 992 (.splitM 10901 (.splitD 944 (.done 1390 588 [(640,642,134),(675,1015,0),(1096,1116,93)])
    (.done 1390 620 [(720,1116,0),(1227,1240,106)]))
    (.splitD 944 (.done 1394 1023 [(1106,1126,94)])
    (.done 1394 593 [(619,624,112),(726,1126,0),(1238,1248,112)])))
    (.splitM 10901 (.splitD 1040 (.done 1390 620 [(772,782,101),(831,1116,0),(1221,1240,97)])
    (.done 1390 657 [(831,1116,0),(1215,1240,91)]))
    (.splitD 1040 (.done 1394 626 [(778,1126,0),(1232,1251,97)])
    (.done 1394 662 [(784,786,138),(838,1126,0),(1226,1251,91)]))))
    (.splitD 992 (.done 1397 1144 [])
    (.splitM 11088 (.splitD 1040 (.done 1397 631 [(736,740,121),(785,1135,0),(1244,1261,100)])
    (.splitM 11041 (.done 1397 628 [(660,665,113),(785,789,122),(845,855,103),(916,1130,0),(1238,1256,98)])
    (.done 1398 631 [(663,668,113),(788,793,117),(849,859,103),(920,1135,0),(1244,1261,100)])))
    (.splitD 1040 (.splitM 11135 (.done 1400 600 [(628,633,112),(739,743,121),(792,800,107),(852,1140,0),(1256,1266,112)])
    (.done 1401 602 [(630,636,108),(742,747,116),(795,804,104),(856,1144,0),(1261,1271,112)]))
    (.splitM 11135 (.done 1400 633 [(666,671,114),(792,797,118),(852,863,101),(924,1140,0),(1250,1266,101)])
    (.done 1401 636 [(669,672,125),(795,800,118),(856,867,101),(927,1144,0),(1255,1271,101)]))))))
    (.splitM 10995 (.splitD 1184 (.splitM 10901 (.splitD 1136 (.splitM 10854 (.done 1390 654 [(690,695,114),(832,836,124),(900,912,100),(982,1235,0),(1381,1389,120)])
    (.done 1392 657 [(694,696,136),(834,840,115),(904,916,101),(986,1240,0),(1388,1392,136)]))
    (.splitM 10854 (.done 1390 695 [(900,907,113),(982,998,96),(1080,1235,0),(1374,1389,105)])
    (.done 1392 698 [(904,911,113),(986,1003,95),(1085,1240,0),(1381,1395,107)])))
    (.splitD 1136 (.done 1394 662 [(838,847,105),(908,1251,0)])
    (.splitM 10948 (.done 1394 660 [(694,701,107),(908,916,110),(991,1007,96),(1090,1245,0),(1388,1401,109)])
    (.done 1395 662 [(697,704,107),(912,920,110),(995,1012,95),(1094,1251,0),(1394,1407,109)]))))
    (.splitM 10901 (.splitD 1232 (.splitM 10854 (.done 1390 695 [(736,741,116),(982,993,104),(1080,1103,90),(1200,1235,0),(1368,1389,97)])
    (.done 1392 698 [(740,744,121),(986,998,103),(1085,1240,0),(1374,1395,97)]))
    (.splitM 10854 (.done 1390 741 [(982,988,118),(1080,1098,95),(1200,1235,0),(1361,1389,91)])
    (.done 1392 698 [(736,744,105),(986,993,115),(1085,1103,95),(1206,1240,0),(1367,1395,91)])))
    (.splitD 1232 (.splitM 10948 (.done 1394 701 [(743,744,153),(991,1002,105),(1090,1245,0),(1381,1401,99)])
    (.done 1395 704 [(995,1007,103),(1094,1251,0),(1388,1407,100)]))
    (.splitM 10948 (.done 1394 701 [(740,747,108),(991,998,115),(1090,1108,96),(1211,1245,0),(1374,1401,92)])
    (.done 1395 704 [(743,751,105),(995,1002,115),(1094,1114,93),(1216,1251,0),(1381,1407,93)])))))
    (.splitD 1184 (.splitM 11088 (.splitD 1136 (.done 1397 668 [(845,855,103),(916,1261,0)])
    (.splitM 11041 (.done 1397 665 [(700,707,107),(916,924,110),(999,1017,94),(1099,1256,0),(1401,1413,111)])
    (.done 1398 668 [(704,709,115),(920,928,110),(1003,1021,94),(1104,1261,0),(1408,1418,115)])))
    (.splitD 1136 (.done 1400 673 [(852,863,101),(924,1271,0)])
    (.splitM 11135 (.done 1400 671 [(707,712,115),(924,933,108),(1008,1026,94),(1108,1266,0),(1414,1424,115)])
    (.done 1401 673 [(710,715,115),(927,937,105),(1012,1271,0),(1421,1430,117)]))))
    (.splitM 11088 (.splitD 1232 (.splitM 11041 (.done 1397 707 [(999,1012,101),(1099,1256,0),(1394,1413,100)])
    (.done 1398 709 [(1003,1016,101),(1104,1261,0),(1401,1418,103)]))
    (.splitM 11041 (.done 1397 707 [(747,754,109),(999,1007,112),(1099,1119,93),(1221,1256,0),(1387,1413,93)])
    (.done 1398 709 [(750,757,109),(1003,1012,110),(1104,1124,93),(1226,1261,0),(1394,1418,95)])))
    (.splitD 1232 (.splitM 11135 (.done 1400 712 [(1008,1021,101),(1108,1266,0),(1408,1424,104)])
    (.done 1401 715 [(928,933,121),(1012,1026,100),(1113,1271,0),(1414,1430,104)]))
    (.splitM 11135 (.done 1400 712 [(754,760,112),(1008,1016,112),(1108,1129,92),(1232,1266,0),(1401,1424,96)])
    (.done 1401 715 [(758,763,117),(1012,1021,110),(1113,1134,93),(1237,1271,0),(1407,1430,96)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s11182_11556_896_1280 : BadBox 11182 11556 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 11369 (.splitD 992 (.done 1403 1163 [])
    (.splitM 11275 (.splitD 1040 (.splitM 11228 (.done 1403 605 [(633,638,112),(745,750,116),(798,808,102),(860,1149,0),(1267,1276,115)])
    (.done 1404 607 [(636,641,113),(748,753,116),(802,811,104),(863,1154,0),(1273,1282,115)]))
    (.done 1403 641 [(798,807,104),(860,1154,0),(1261,1282,95)]))
    (.splitD 1040 (.splitM 11322 (.done 1406 610 [(639,644,113),(751,757,112),(805,815,102),(867,1053,0),(1137,1158,93),(1279,1287,118)])
    (.done 1407 612 [(642,646,118),(754,760,112),(808,818,102),(870,1057,0),(1142,1163,93),(1285,1292,121)]))
    (.done 1406 646 [(805,815,102),(867,1163,0),(1273,1292,98)]))))
    (.splitD 992 (.splitM 11462 (.done 1409 1066 [(1153,1172,96)])
    (.done 1412 1074 [(1163,1182,96)]))
    (.splitM 11462 (.splitD 1040 (.done 1409 617 [(645,648,125),(757,1172,0),(1291,1296,129)])
    (.done 1409 651 [(812,822,102),(874,1172,0),(1285,1302,101)]))
    (.splitD 1040 (.done 1412 622 [(764,773,103),(818,1182,0)])
    (.splitM 11509 (.done 1412 620 [(648,654,109),(818,825,111),(881,894,98),(955,1177,0),(1296,1308,109)])
    (.done 1413 622 [(651,657,109),(822,829,111),(885,898,98),(959,1182,0),(1302,1313,111)]))))))
    (.splitM 11369 (.splitD 1184 (.splitM 11275 (.splitD 1136 (.done 1403 679 [(860,871,101),(931,1282,0)])
    (.splitM 11228 (.done 1403 676 [(714,718,120),(931,941,105),(1016,1035,93),(1118,1276,0),(1428,1436,120)])
    (.done 1404 679 [(717,720,127),(935,945,105),(1020,1282,0),(1434,1440,127)])))
    (.splitD 1136 (.splitM 11322 (.done 1406 682 [(867,875,109),(939,954,96),(1025,1158,0),(1267,1287,97)])
    (.done 1407 646 [(679,684,114),(870,879,106),(943,958,96),(1029,1163,0),(1273,1292,98)]))
    (.done 1406 684 [(939,954,96),(1025,1292,0)])))
    (.splitM 11275 (.splitD 1232 (.splitM 11228 (.done 1403 718 [(931,937,117),(1016,1030,100),(1118,1276,0),(1421,1436,106)])
    (.done 1404 679 [(714,721,107),(935,941,117),(1020,1035,98),(1122,1282,0),(1428,1442,107)]))
    (.splitM 11228 (.done 1403 718 [(761,766,117),(1016,1026,107),(1118,1140,92),(1242,1276,0),(1414,1436,97)])
    (.done 1404 721 [(765,768,128),(1020,1030,107),(1122,1145,91),(1247,1282,0),(1421,1442,98)])))
    (.splitD 1232 (.splitM 11322 (.done 1406 682 [(717,724,108),(939,945,117),(1025,1040,98),(1127,1287,0),(1434,1448,108)])
    (.splitD 1208 (.done 1407 684 [(722,727,115),(943,950,114),(1029,1045,97),(1132,1292,0),(1444,1454,115)])
    (.done 1407 684 [(720,727,108),(1029,1042,102),(1132,1292,0),(1441,1454,109)])))
    (.splitM 11322 (.done 1406 724 [(1025,1035,108),(1127,1150,91),(1252,1287,0),(1427,1448,98)])
    (.done 1407 727 [(1029,1040,106),(1132,1155,91),(1258,1292,0),(1434,1454,99)])))))
    (.splitD 1184 (.splitM 11462 (.splitD 1136 (.done 1409 690 [(874,886,100),(947,1172,0),(1279,1302,94)])
    (.done 1409 690 [(880,882,141),(947,962,97),(1033,1302,0)]))
    (.splitD 1136 (.splitM 11509 (.done 1412 654 [(688,693,114),(881,890,107),(955,971,95),(1042,1177,0),(1290,1308,99)])
    (.done 1413 657 [(691,695,120),(885,894,107),(959,975,95),(1046,1182,0),(1296,1313,101)]))
    (.splitM 11509 (.done 1412 693 [(881,886,120),(955,967,102),(1042,1177,0),(1284,1308,93)])
    (.done 1413 695 [(885,890,120),(959,971,102),(1046,1182,0),(1290,1313,94)]))))
    (.splitM 11462 (.splitD 1232 (.splitM 11415 (.done 1409 687 [(724,730,111),(947,954,114),(1033,1049,97),(1136,1297,0),(1448,1459,113)])
    (.done 1410 690 [(727,733,111),(951,958,114),(1037,1054,96),(1141,1302,0),(1454,1465,113)]))
    (.splitM 11415 (.done 1409 730 [(1033,1044,106),(1136,1160,90),(1263,1297,0),(1441,1459,102)])
    (.done 1410 733 [(1037,1049,104),(1141,1302,0),(1447,1465,102)])))
    (.splitD 1232 (.splitM 11509 (.done 1412 693 [(730,736,112),(955,962,114),(1042,1059,96),(1146,1308,0),(1461,1471,116)])
    (.done 1413 695 [(734,739,116),(959,967,111),(1046,1063,96),(1150,1313,0),(1468,1477,118)]))
    (.splitM 11509 (.done 1412 736 [(1042,1054,104),(1146,1308,0),(1454,1471,103)])
    (.done 1413 739 [(1046,1058,104),(1150,1313,0),(1461,1477,105)])))))))
  decide +kernel
private lemma s10808_11556_896_1280 : BadBox 10808 11556 896 1280 := divideM s10808_11182_896_1280 s11182_11556_896_1280
private lemma s10808_11556_512_1280 : BadBox 10808 11556 512 1280 := divideD s10808_11556_512_896 s10808_11556_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s11556_12304_512_896 : BadBox 11556 12304 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1415 1142 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s11556_11930_896_1280 : BadBox 11556 11930 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 11743 (.splitD 992 (.splitM 11649 (.done 1415 1083 [(1173,1191,97)])
    (.done 1418 1091 [(1184,1200,100)]))
    (.splitM 11649 (.splitD 1040 (.done 1415 627 [(770,1191,0)])
    (.splitM 11602 (.done 1415 625 [(654,659,113),(825,833,108),(888,1186,0),(1308,1318,113)])
    (.done 1416 627 [(657,662,113),(828,836,108),(892,1191,0),(1314,1323,116)])))
    (.splitD 1040 (.done 1418 632 [(776,1091,0),(1178,1200,93)])
    (.splitM 11696 (.done 1418 630 [(660,664,119),(832,840,108),(896,1196,0),(1320,1328,119)])
    (.done 1419 632 [(663,667,119),(835,843,108),(899,1091,0),(1178,1200,93),(1326,1334,119)])))))
    (.splitD 992 (.splitM 11836 (.splitD 944 (.done 1420 576 [(599,600,148),(652,1100,0),(1199,1200,164)])
    (.done 1420 605 [(690,697,107),(733,1100,0),(1194,1210,100)]))
    (.splitD 944 (.done 1423 581 [(657,1108,0)])
    (.done 1423 610 [(696,703,107),(739,1108,0),(1204,1219,102)])))
    (.splitM 11836 (.splitD 1040 (.done 1420 637 [(736,740,121),(782,1100,0),(1189,1210,94)])
    (.splitM 11789 (.done 1420 634 [(665,670,114),(784,787,129),(838,847,105),(903,1095,0),(1183,1205,93),(1331,1339,119)])
    (.done 1422 637 [(668,672,119),(785,790,117),(842,851,106),(906,1100,0),(1189,1210,94),(1337,1344,122)])))
    (.splitD 1040 (.done 1423 642 [(739,747,105),(789,1108,0),(1199,1219,95)])
    (.done 1423 642 [(671,672,151),(789,797,107),(845,1219,0),(1343,1344,167)])))))
    (.splitM 11743 (.splitD 1184 (.splitM 11649 (.splitD 1136 (.done 1415 662 [(694,696,136),(832,833,156),(888,1191,0),(1302,1323,96)])
    (.splitM 11602 (.done 1415 659 [(691,698,107),(888,894,116),(963,975,102),(1050,1186,0),(1296,1318,95)])
    (.done 1416 662 [(694,701,107),(892,898,116),(966,979,100),(1054,1191,0),(1302,1323,96)])))
    (.splitD 1136 (.splitM 11696 (.done 1418 664 [(832,836,124),(896,906,105),(970,1196,0),(1314,1328,106)])
    (.done 1419 667 [(835,840,119),(899,910,102),(974,1200,0),(1320,1334,106)]))
    (.splitM 11696 (.done 1418 664 [(697,704,107),(896,902,116),(970,984,99),(1059,1196,0),(1308,1328,97)])
    (.done 1419 667 [(700,706,111),(899,906,113),(974,988,99),(1063,1200,0),(1314,1334,97)]))))
    (.splitM 11649 (.splitD 1232 (.splitM 11602 (.done 1415 698 [(737,742,116),(963,971,111),(1050,1068,95),(1155,1318,0),(1474,1483,118)])
    (.done 1416 701 [(740,744,121),(966,975,109),(1054,1073,94),(1160,1191,0),(1296,1323,90),(1481,1488,124)]))
    (.splitM 11602 (.done 1415 698 [(734,742,105),(1050,1063,102),(1155,1318,0),(1468,1483,107)])
    (.done 1416 701 [(737,745,105),(1054,1068,101),(1160,1323,0),(1474,1489,107)])))
    (.splitD 1232 (.done 1418 706 [(970,984,99),(1059,1334,0)])
    (.splitM 11696 (.done 1418 704 [(740,747,108),(1059,1072,102),(1164,1328,0),(1481,1494,110)])
    (.done 1419 706 [(744,750,112),(976,979,134),(1063,1077,101),(1169,1334,0),(1488,1500,112)])))))
    (.splitD 1184 (.splitM 11836 (.splitD 1136 (.splitM 11789 (.done 1420 670 [(838,843,119),(903,914,103),(978,1205,0),(1325,1339,106)])
    (.done 1422 672 [(842,847,119),(906,917,103),(982,1210,0),(1331,1344,108)]))
    (.splitM 11789 (.done 1420 670 [(703,709,111),(903,910,113),(978,992,99),(1067,1205,0),(1319,1339,98)])
    (.done 1422 672 [(707,712,115),(906,913,113),(982,996,99),(1071,1210,0),(1325,1344,99)])))
    (.splitD 1136 (.splitM 11883 (.done 1423 675 [(845,851,115),(910,921,103),(986,1214,0),(1337,1349,110)])
    (.done 1425 642 [(671,677,110),(848,854,115),(914,925,103),(990,1219,0),(1343,1354,112)]))
    (.splitM 11883 (.done 1423 675 [(710,715,115),(910,917,113),(986,1001,97),(1076,1214,0),(1331,1349,100)])
    (.done 1425 677 [(713,717,120),(914,921,113),(990,1005,98),(1080,1219,0),(1337,1354,102)]))))
    (.splitM 11836 (.splitD 1232 (.done 1420 712 [(978,992,99),(1067,1344,0)])
    (.splitM 11789 (.splitD 1256 (.done 1420 709 [(749,753,121),(978,983,122),(1067,1082,99),(1174,1339,0),(1498,1506,121)])
    (.done 1420 709 [(747,753,112),(1067,1079,104),(1174,1199,90),(1307,1339,0),(1494,1506,112)]))
    (.splitD 1256 (.done 1422 712 [(752,756,121),(982,988,118),(1071,1086,99),(1178,1207,0),(1316,1344,90),(1504,1512,121)])
    (.done 1422 712 [(750,756,112),(1071,1084,103),(1178,1204,89),(1313,1344,0),(1501,1512,114)]))))
    (.splitD 1232 (.done 1423 717 [(986,1001,97),(1076,1354,0)])
    (.splitM 11883 (.done 1423 715 [(754,759,116),(986,992,118),(1076,1091,99),(1183,1349,0),(1508,1518,116)])
    (.splitD 1256 (.done 1425 717 [(990,996,119),(1080,1096,98),(1188,1218,0),(1328,1354,92)])
    (.done 1425 717 [(757,762,117),(1080,1093,103),(1188,1215,88),(1325,1354,89),(1514,1524,117)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s11930_12304_896_1280 : BadBox 11930 12304 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 12117 (.splitD 992 (.splitM 12023 (.splitD 944 (.done 1426 585 [(662,1117,0)])
    (.done 1426 614 [(701,1117,0),(1215,1228,105)]))
    (.splitD 944 (.done 1429 590 [(667,1032,0),(1107,1125,96)])
    (.done 1429 619 [(707,1125,0),(1225,1238,106)])))
    (.splitM 12023 (.splitD 1040 (.done 1426 647 [(745,753,105),(795,1117,0),(1210,1228,98)])
    (.done 1426 647 [(795,803,107),(852,1228,0)]))
    (.splitD 1040 (.done 1429 619 [(646,648,134),(751,759,106),(801,1125,0),(1220,1238,98)])
    (.done 1429 652 [(801,810,104),(858,1125,0),(1215,1238,93)]))))
    (.splitD 992 (.splitM 12210 (.splitD 944 (.done 1432 1039 [(1117,1134,97)])
    (.done 1432 624 [(712,1134,0),(1236,1247,110)]))
    (.done 1435 1142 [(1246,1248,149)]))
    (.splitM 12210 (.splitD 1040 (.done 1432 624 [(757,765,106),(807,1134,0),(1230,1247,100)])
    (.done 1432 657 [(807,817,102),(865,1134,0),(1225,1247,94)]))
    (.splitD 1040 (.done 1435 628 [(763,1142,0),(1241,1256,103)])
    (.done 1435 662 [(814,823,105),(872,1142,0),(1235,1256,95)])))))
    (.splitM 12117 (.splitD 1184 (.splitM 12023 (.splitD 1136 (.splitM 11976 (.done 1426 644 [(674,680,110),(852,858,115),(917,929,101),(994,1224,0),(1349,1360,112)])
    (.done 1428 647 [(677,683,110),(855,861,115),(921,933,101),(998,1228,0),(1355,1365,114)]))
    (.splitM 11976 (.done 1426 680 [(716,720,120),(917,925,110),(994,1009,98),(1084,1224,0),(1343,1360,102)])
    (.done 1428 683 [(719,720,152),(921,929,110),(998,1013,98),(1088,1228,0),(1349,1365,103)])))
    (.splitD 1136 (.splitM 12070 (.done 1429 649 [(680,685,114),(858,865,112),(924,937,99),(1001,1233,0),(1360,1370,114)])
    (.done 1430 652 [(683,688,114),(862,869,112),(928,941,99),(1005,1238,0),(1366,1375,117)]))
    (.done 1429 688 [(924,937,99),(1001,1238,0),(1354,1375,97)])))
    (.splitM 12023 (.splitD 1232 (.done 1426 723 [(994,1009,98),(1084,1228,0),(1337,1365,90)])
    (.splitM 11976 (.done 1426 720 [(760,765,117),(994,1000,119),(1084,1100,98),(1193,1360,0),(1521,1529,122)])
    (.done 1428 723 [(764,768,122),(998,1005,115),(1088,1105,97),(1197,1228,0),(1337,1365,90),(1528,1535,125)])))
    (.splitD 1232 (.splitM 12070 (.done 1429 685 [(719,726,108),(928,929,158),(1001,1013,103),(1093,1233,0),(1348,1370,96)])
    (.done 1430 688 [(722,728,111),(928,933,121),(1005,1018,101),(1097,1238,0),(1354,1375,97)]))
    (.splitM 12070 (.done 1429 726 [(767,768,154),(1001,1009,112),(1093,1110,97),(1202,1233,0),(1342,1370,90),(1534,1536,154)])
    (.done 1430 728 [(1005,1013,112),(1097,1115,96),(1207,1238,0),(1348,1375,91)])))))
    (.splitD 1184 (.splitM 12210 (.splitD 1136 (.splitM 12163 (.done 1432 654 [(686,690,119),(865,872,112),(932,945,99),(1009,1129,0),(1220,1242,94),(1372,1380,119)])
    (.done 1433 657 [(689,693,119),(868,876,109),(935,949,98),(1013,1134,0),(1225,1247,94),(1378,1386,119)]))
    (.done 1432 693 [(932,945,99),(1009,1247,0),(1366,1386,98)]))
    (.splitD 1136 (.done 1435 662 [(692,696,120),(872,883,102),(939,1256,0),(1384,1392,120)])
    (.done 1435 698 [(939,952,100),(1017,1256,0),(1378,1396,101)])))
    (.splitM 12210 (.splitD 1232 (.splitM 12163 (.done 1432 690 [(725,731,111),(932,937,121),(1009,1022,101),(1101,1242,0),(1360,1380,98)])
    (.done 1433 693 [(728,734,111),(935,941,117),(1013,1026,101),(1105,1247,0),(1366,1386,98)]))
    (.done 1432 734 [(1009,1022,101),(1101,1386,0)]))
    (.splitD 1232 (.splitM 12257 (.done 1435 696 [(731,737,112),(939,945,117),(1017,1030,101),(1110,1252,0),(1372,1391,100)])
    (.done 1436 698 [(735,739,121),(942,948,117),(1021,1035,100),(1114,1256,0),(1378,1396,101)]))
    (.done 1435 739 [(1017,1030,101),(1110,1396,0)]))))))
  decide +kernel
private lemma s11556_12304_896_1280 : BadBox 11556 12304 896 1280 := divideM s11556_11930_896_1280 s11930_12304_896_1280
private lemma s11556_12304_512_1280 : BadBox 11556 12304 512 1280 := divideD s11556_12304_512_896 s11556_12304_896_1280
private lemma s10808_12304_512_1280 : BadBox 10808 12304 512 1280 := divideM s10808_11556_512_1280 s11556_12304_512_1280
private lemma s9312_12304_512_1280 : BadBox 9312 12304 512 1280 := divideM s9312_10808_512_1280 s10808_12304_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s12304_13052_512_896 : BadBox 12304 13052 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1437 1152 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s12304_12678_896_1280 : BadBox 12304 12678 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 12491 (.splitD 992 (.done 1437 1159 [])
    (.splitM 12397 (.splitD 1040 (.done 1437 633 [(769,1151,0),(1251,1266,103)])
    (.done 1437 666 [(820,830,103),(878,1151,0),(1246,1266,96)]))
    (.splitD 1040 (.done 1440 638 [(774,1159,0),(1261,1275,105)])
    (.done 1440 671 [(826,1159,0),(1256,1275,98)]))))
    (.splitD 992 (.done 1443 1176 [])
    (.splitM 12584 (.splitD 1040 (.done 1443 642 [(736,741,116),(780,1168,0),(1272,1284,108)])
    (.done 1443 642 [(670,672,135),(784,787,129),(832,1168,0),(1267,1284,100)]))
    (.splitD 1040 (.splitM 12631 (.done 1445 614 [(641,645,118),(740,744,121),(786,793,110),(838,1074,0),(1154,1172,97),(1282,1289,121)])
    (.done 1447 616 [(643,647,118),(743,747,121),(789,797,107),(842,1078,0),(1159,1176,98),(1287,1294,121)]))
    (.done 1445 647 [(786,793,110),(838,1176,0),(1277,1294,101)])))))
    (.splitM 12491 (.splitD 1184 (.splitM 12397 (.splitD 1136 (.done 1437 666 [(878,890,100),(946,1266,0)])
    (.splitM 12350 (.done 1437 664 [(695,701,110),(880,883,132),(946,956,106),(1025,1261,0),(1390,1401,112)])
    (.done 1439 666 [(697,703,110),(882,886,125),(950,960,106),(1029,1266,0),(1395,1406,112)])))
    (.splitD 1136 (.done 1440 671 [(832,833,156),(885,897,100),(953,1275,0)])
    (.splitM 12444 (.done 1440 669 [(700,706,111),(885,890,120),(953,964,104),(1033,1270,0),(1401,1412,113)])
    (.done 1441 671 [(703,709,111),(888,894,116),(957,968,104),(1037,1275,0),(1407,1417,115)]))))
    (.splitM 12397 (.splitD 1232 (.splitM 12350 (.done 1437 701 [(738,742,121),(946,952,117),(1025,1039,100),(1118,1261,0),(1384,1401,102)])
    (.done 1439 703 [(741,744,128),(950,956,118),(1029,1043,100),(1122,1266,0),(1389,1406,102)]))
    (.splitM 12350 (.done 1437 742 [(1025,1034,110),(1118,1138,94),(1230,1261,0),(1378,1401,95)])
    (.done 1439 703 [(738,745,108),(1029,1039,108),(1122,1143,93),(1235,1266,0),(1383,1406,95)])))
    (.splitD 1232 (.splitM 12444 (.done 1440 706 [(953,960,114),(1033,1047,100),(1127,1270,0),(1395,1412,103)])
    (.done 1441 709 [(957,964,114),(1037,1052,99),(1131,1275,0),(1401,1417,104)]))
    (.splitM 12444 (.done 1440 706 [(741,748,108),(1033,1043,108),(1127,1147,94),(1239,1270,0),(1389,1412,96)])
    (.done 1441 709 [(744,750,112),(1037,1047,108),(1131,1152,93),(1244,1275,0),(1395,1417,97)])))))
    (.splitD 1184 (.splitM 12584 (.splitD 1136 (.done 1443 676 [(832,840,108),(892,904,100),(960,1168,0),(1261,1284,93)])
    (.splitM 12537 (.done 1443 674 [(706,711,115),(892,897,120),(960,972,102),(1040,1163,0),(1256,1280,92),(1413,1422,117)])
    (.done 1444 676 [(709,714,115),(895,901,116),(964,976,102),(1044,1168,0),(1261,1284,93),(1419,1427,120)])))
    (.splitD 1136 (.done 1445 681 [(838,847,105),(898,1176,0),(1272,1294,95)])
    (.splitM 12631 (.done 1445 679 [(712,716,120),(898,904,116),(968,980,102),(1048,1172,0),(1266,1289,93),(1425,1432,123)])
    (.done 1447 681 [(715,719,120),(902,908,116),(971,984,100),(1052,1176,0),(1271,1294,94),(1430,1438,120)]))))
    (.splitM 12584 (.splitD 1232 (.splitM 12537 (.done 1443 711 [(960,968,111),(1040,1056,97),(1135,1280,0),(1407,1422,106)])
    (.done 1444 714 [(964,972,111),(1044,1060,97),(1139,1284,0),(1413,1427,107)]))
    (.splitM 12537 (.done 1443 711 [(747,753,112),(1040,1051,106),(1135,1280,0),(1401,1422,98)])
    (.done 1444 714 [(750,756,112),(1044,1056,104),(1139,1284,0),(1407,1427,99)])))
    (.splitD 1232 (.splitM 12631 (.done 1445 716 [(968,976,111),(1048,1064,97),(1144,1289,0),(1419,1432,109)])
    (.done 1447 719 [(971,980,109),(1052,1069,96),(1148,1294,0),(1424,1438,107)]))
    (.splitM 12631 (.done 1445 716 [(753,759,112),(1048,1060,104),(1144,1289,0),(1413,1432,100)])
    (.done 1447 719 [(756,761,116),(1052,1064,104),(1148,1294,0),(1418,1438,99)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s12678_13052_896_1280 : BadBox 12678 13052 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 12865 (.splitD 992 (.done 1448 1193 [])
    (.splitM 12771 (.splitD 1040 (.done 1448 621 [(646,648,134),(745,1185,0),(1293,1296,141)])
    (.done 1448 652 [(792,800,107),(845,1185,0),(1287,1303,102)]))
    (.splitD 1040 (.done 1451 625 [(751,1193,0)])
    (.done 1451 657 [(798,806,107),(851,1193,0),(1298,1313,104)]))))
    (.splitD 992 (.splitM 12958 (.done 1453 1102 [(1187,1202,102)])
    (.done 1456 1109 [(1196,1210,103)]))
    (.splitM 12958 (.splitD 1040 (.done 1453 630 [(756,764,106),(804,1102,0),(1182,1202,95)])
    (.done 1453 661 [(804,812,107),(857,1202,0),(1308,1322,105)]))
    (.splitD 1040 (.done 1456 634 [(762,1109,0),(1191,1210,96)])
    (.splitM 13005 (.done 1456 632 [(659,664,113),(809,815,114),(863,873,104),(925,1106,0),(1187,1206,96),(1318,1327,116)])
    (.done 1457 634 [(662,666,119),(812,818,114),(867,877,104),(928,1109,0),(1191,1210,96),(1324,1331,122)]))))))
    (.splitM 12865 (.splitD 1184 (.splitM 12771 (.splitD 1136 (.done 1448 686 [(845,853,108),(905,1185,0),(1282,1303,96)])
    (.done 1448 686 [(718,720,136),(905,915,105),(975,1303,0),(1436,1440,136)]))
    (.splitD 1136 (.splitM 12818 (.done 1451 654 [(684,689,114),(851,857,115),(912,922,105),(982,1189,0),(1292,1308,102)])
    (.done 1452 657 [(687,691,119),(854,860,115),(915,926,103),(986,1193,0),(1298,1313,104)]))
    (.done 1451 691 [(912,922,105),(982,1313,0)])))
    (.splitM 12771 (.splitD 1232 (.splitM 12724 (.done 1448 722 [(975,983,112),(1056,1073,96),(1152,1298,0),(1430,1443,109)])
    (.done 1449 686 [(718,724,111),(978,987,109),(1060,1077,96),(1156,1303,0),(1436,1448,111)]))
    (.splitM 12724 (.done 1448 722 [(759,764,117),(976,979,134),(1056,1068,104),(1152,1298,0),(1424,1443,100)])
    (.done 1449 724 [(762,767,117),(978,983,122),(1060,1073,102),(1156,1303,0),(1430,1448,102)])))
    (.splitD 1232 (.splitM 12818 (.done 1451 689 [(721,727,111),(982,991,109),(1064,1081,96),(1161,1308,0),(1442,1453,113)])
    (.done 1452 691 [(724,729,116),(986,995,109),(1068,1313,0),(1448,1458,116)]))
    (.splitM 12818 (.done 1451 727 [(766,768,138),(982,987,122),(1064,1077,102),(1161,1308,0),(1436,1453,103)])
    (.done 1452 729 [(986,991,123),(1068,1081,103),(1165,1313,0),(1442,1458,105)])))))
    (.splitD 1184 (.splitM 12958 (.splitD 1136 (.splitM 12911 (.done 1453 659 [(689,693,119),(857,863,115),(918,930,101),(989,1197,0),(1303,1317,105)])
    (.done 1455 661 [(692,696,120),(860,867,112),(922,933,103),(993,1202,0),(1308,1322,105)]))
    (.done 1453 696 [(918,930,101),(989,1322,0)]))
    (.splitD 1136 (.done 1456 666 [(695,696,152),(863,873,104),(925,1210,0),(1313,1331,100)])
    (.done 1456 701 [(925,937,101),(996,1210,0),(1308,1331,94)])))
    (.splitM 12958 (.splitD 1232 (.splitM 12911 (.done 1453 693 [(727,732,116),(989,999,107),(1072,1317,0),(1454,1463,118)])
    (.done 1455 696 [(729,735,111),(993,1003,107),(1075,1322,0),(1459,1469,116)]))
    (.splitM 12911 (.done 1453 732 [(989,995,118),(1072,1085,103),(1169,1317,0),(1448,1463,106)])
    (.done 1455 735 [(993,999,119),(1075,1090,99),(1173,1322,0),(1453,1469,105)])))
    (.splitD 1232 (.splitM 13005 (.done 1456 698 [(732,737,116),(928,929,158),(996,1007,105),(1079,1327,0),(1465,1474,118)])
    (.done 1457 701 [(735,740,116),(928,933,121),(1000,1011,105),(1083,1210,0),(1308,1331,94),(1471,1479,121)]))
    (.splitM 13005 (.done 1456 737 [(996,1003,115),(1079,1094,100),(1178,1327,0),(1459,1474,106)])
    (.done 1457 740 [(1000,1007,115),(1083,1098,100),(1182,1331,0),(1465,1479,108)])))))))
  decide +kernel
private lemma s12304_13052_896_1280 : BadBox 12304 13052 896 1280 := divideM s12304_12678_896_1280 s12678_13052_896_1280
private lemma s12304_13052_512_1280 : BadBox 12304 13052 512 1280 := divideD s12304_13052_512_896 s12304_13052_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s13052_13800_512_896 : BadBox 13052 13800 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1459 1152 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s13052_13426_896_1280 : BadBox 13052 13426 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 13239 (.splitD 992 (.splitM 13145 (.done 1459 1117 [(1206,1219,105)])
    (.done 1461 1125 [(1215,1227,107)]))
    (.splitM 13145 (.splitD 1040 (.done 1459 639 [(767,1117,0),(1201,1219,98)])
    (.splitM 13098 (.done 1459 636 [(664,668,119),(815,821,114),(870,880,104),(932,1113,0),(1196,1214,98),(1329,1336,122)])
    (.done 1460 639 [(667,671,119),(818,825,111),(873,883,104),(935,1117,0),(1201,1219,98),(1334,1341,122)])))
    (.splitD 1040 (.done 1461 643 [(773,1125,0),(1210,1227,99)])
    (.done 1461 643 [(669,672,125),(821,1227,0),(1339,1344,130)]))))
    (.splitD 992 (.splitM 13332 (.done 1464 1133 [(1224,1236,107)])
    (.done 1466 1141 [(1234,1244,112)]))
    (.splitM 13332 (.done 1464 648 [(736,741,116),(778,1236,0)])
    (.splitD 1040 (.done 1466 622 [(646,648,134),(740,747,108),(784,1141,0),(1229,1244,102)])
    (.done 1466 652 [(784,791,110),(833,1141,0),(1224,1244,96)])))))
    (.splitM 13239 (.splitD 1184 (.splitM 13145 (.splitD 1136 (.done 1459 671 [(870,880,104),(932,1219,0),(1324,1341,101)])
    (.done 1459 706 [(932,944,101),(1004,1219,0),(1318,1341,94)]))
    (.splitD 1136 (.done 1461 675 [(876,1227,0),(1334,1350,103)])
    (.done 1461 711 [(880,883,132),(938,1227,0),(1329,1350,97)])))
    (.splitM 13145 (.splitD 1232 (.splitM 13098 (.done 1459 703 [(738,742,121),(932,937,121),(1004,1015,105),(1087,1214,0),(1313,1336,94),(1477,1484,124)])
    (.done 1460 706 [(741,744,128),(935,940,121),(1007,1019,103),(1091,1219,0),(1318,1341,94),(1483,1488,132)]))
    (.splitM 13098 (.done 1459 703 [(735,742,108),(1004,1011,115),(1087,1102,100),(1186,1336,0),(1471,1484,110)])
    (.done 1460 706 [(738,745,108),(1007,1015,112),(1091,1107,98),(1190,1341,0),(1477,1489,112)])))
    (.splitD 1232 (.done 1461 711 [(938,947,108),(1011,1026,98),(1095,1350,0)])
    (.splitM 13192 (.done 1461 708 [(741,748,108),(1011,1018,115),(1095,1111,98),(1195,1345,0),(1483,1495,112)])
    (.done 1463 711 [(744,750,112),(1014,1022,112),(1099,1115,98),(1199,1350,0),(1489,1500,114)])))))
    (.splitD 1184 (.splitM 13332 (.splitD 1136 (.done 1464 680 [(832,834,140),(882,1236,0),(1344,1359,105)])
    (.splitM 13285 (.done 1464 678 [(709,713,120),(882,887,120),(945,955,106),(1018,1231,0),(1339,1355,103)])
    (.done 1465 680 [(711,716,115),(885,890,120),(948,958,106),(1021,1236,0),(1344,1359,105)])))
    (.splitD 1136 (.splitM 13379 (.done 1466 650 [(677,682,114),(833,837,124),(888,897,107),(952,1240,0),(1355,1364,116)])
    (.done 1468 652 [(680,685,114),(836,840,124),(891,900,107),(955,1141,0),(1224,1244,96),(1360,1369,116)]))
    (.splitM 13379 (.done 1466 682 [(714,718,120),(888,893,120),(952,962,106),(1025,1240,0),(1349,1364,105)])
    (.done 1468 685 [(717,720,127),(891,897,116),(955,966,104),(1029,1244,0),(1355,1369,106)]))))
    (.splitM 13332 (.splitD 1232 (.done 1464 716 [(945,955,106),(1018,1236,0),(1334,1359,93)])
    (.splitM 13285 (.done 1464 713 [(747,753,112),(1018,1026,113),(1103,1119,99),(1203,1355,0),(1494,1505,114)])
    (.done 1465 716 [(750,755,116),(1021,1030,110),(1107,1124,97),(1207,1359,0),(1500,1510,116)])))
    (.splitD 1232 (.done 1466 721 [(952,962,106),(1025,1244,0),(1344,1369,93)])
    (.splitM 13379 (.done 1466 718 [(753,758,116),(1025,1034,110),(1111,1128,97),(1212,1240,0),(1339,1364,93),(1506,1515,119)])
    (.done 1468 721 [(756,761,116),(1029,1038,110),(1114,1132,96),(1216,1244,0),(1344,1369,93),(1512,1521,119)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s13426_13800_896_1280 : BadBox 13426 13800 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 13613 (.splitD 992 (.done 1469 1156 [(1243,1248,128)])
    (.splitM 13519 (.splitD 1040 (.done 1469 627 [(745,752,108),(789,1148,0),(1238,1253,103)])
    (.done 1469 656 [(789,796,110),(839,1148,0),(1233,1253,96)]))
    (.splitD 1040 (.done 1471 631 [(751,758,109),(795,1156,0),(1247,1261,104)])
    (.done 1471 661 [(795,802,110),(844,1156,0),(1243,1261,99)]))))
    (.splitD 992 (.done 1474 1172 [])
    (.splitM 13706 (.splitD 1040 (.done 1474 635 [(756,763,109),(800,1164,0),(1257,1270,106)])
    (.done 1474 665 [(800,808,107),(850,1164,0),(1252,1270,99)]))
    (.splitD 1040 (.done 1476 639 [(761,1172,0),(1266,1278,108)])
    (.done 1476 670 [(806,814,107),(856,1172,0),(1261,1278,100)])))))
    (.splitM 13613 (.splitD 1184 (.splitM 13519 (.splitD 1136 (.splitM 13472 (.done 1469 654 [(682,687,114),(839,843,124),(895,903,110),(959,1144,0),(1229,1248,97),(1365,1373,119)])
    (.done 1470 656 [(685,689,119),(842,846,124),(898,907,107),(962,1148,0),(1233,1253,96),(1370,1378,119)]))
    (.done 1469 689 [(895,903,110),(959,1253,0),(1360,1378,101)]))
    (.splitD 1136 (.splitM 13566 (.done 1471 659 [(687,692,114),(844,849,119),(901,910,107),(965,1152,0),(1238,1257,97),(1375,1383,119)])
    (.done 1473 661 [(690,694,120),(847,853,115),(904,913,107),(969,1156,0),(1243,1261,99),(1381,1387,126)]))
    (.done 1471 694 [(901,910,107),(965,1261,0),(1370,1387,102)])))
    (.splitM 13519 (.splitD 1232 (.done 1469 725 [(959,969,106),(1032,1253,0),(1354,1378,94)])
    (.splitM 13472 (.done 1469 723 [(759,763,122),(1032,1042,108),(1118,1136,96),(1220,1248,88),(1349,1373,94),(1518,1526,122)])
    (.done 1470 725 [(762,766,122),(1036,1046,108),(1122,1253,0),(1354,1378,94),(1524,1531,125)])))
    (.splitD 1232 (.done 1471 730 [(965,976,104),(1039,1261,0),(1365,1387,96)])
    (.splitM 13566 (.done 1471 728 [(764,768,122),(1039,1050,106),(1126,1145,95),(1229,1257,88),(1359,1383,94),(1529,1536,125)])
    (.done 1473 730 [(767,768,154),(1043,1054,106),(1130,1149,95),(1233,1261,88),(1365,1387,96),(1535,1536,170)])))))
    (.splitD 1184 (.splitM 13706 (.splitD 1136 (.done 1474 665 [(693,696,126),(850,859,106),(907,1270,0),(1386,1392,126)])
    (.splitM 13659 (.done 1474 696 [(907,913,116),(972,983,104),(1047,1265,0),(1381,1392,112)])
    (.done 1475 665 [(693,699,110),(910,917,113),(975,987,102),(1050,1270,0),(1386,1397,112)])))
    (.splitD 1136 (.done 1476 670 [(856,865,106),(913,1172,0),(1257,1278,95)])
    (.splitM 13753 (.done 1476 701 [(913,920,113),(979,991,102),(1054,1274,0),(1391,1401,115)])
    (.done 1478 670 [(698,703,115),(916,923,113),(982,994,102),(1057,1278,0),(1396,1406,115)]))))
    (.splitM 13706 (.splitD 1232 (.done 1474 735 [(972,983,104),(1047,1270,0),(1375,1397,96)])
    (.done 1474 735 [(976,980,127),(1047,1061,100),(1134,1397,0)]))
    (.splitD 1232 (.splitM 13753 (.done 1476 701 [(733,738,116),(979,987,112),(1054,1069,99),(1142,1274,0),(1386,1401,105)])
    (.done 1478 703 [(736,740,121),(982,991,109),(1057,1073,98),(1146,1278,0),(1391,1406,105)]))
    (.splitM 13753 (.done 1476 738 [(979,983,128),(1054,1065,106),(1142,1274,0),(1380,1401,97)])
    (.done 1478 740 [(982,987,122),(1057,1069,104),(1146,1278,0),(1385,1406,98)])))))))
  decide +kernel
private lemma s13052_13800_896_1280 : BadBox 13052 13800 896 1280 := divideM s13052_13426_896_1280 s13426_13800_896_1280
private lemma s13052_13800_512_1280 : BadBox 13052 13800 512 1280 := divideD s13052_13800_512_896 s13052_13800_896_1280
private lemma s12304_13800_512_1280 : BadBox 12304 13800 512 1280 := divideM s12304_13052_512_1280 s13052_13800_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s13800_14548_512_896 : BadBox 13800 14548 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1479 1139 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s13800_14174_896_1280 : BadBox 13800 14174 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 13987 (.splitD 992 (.done 1479 1187 [])
    (.splitM 13893 (.splitD 1040 (.done 1479 644 [(766,1180,0),(1276,1287,110)])
    (.done 1479 644 [(669,672,125),(811,1180,0),(1271,1287,102)]))
    (.done 1481 648 [(736,737,153),(771,1187,0),(1280,1295,103)])))
    (.splitD 992 (.done 1484 1203 [])
    (.splitM 14080 (.splitD 1040 (.done 1484 624 [(647,648,150),(736,742,112),(777,1103,0),(1177,1195,97),(1294,1296,150)])
    (.done 1484 652 [(822,1195,0),(1289,1304,104)]))
    (.splitD 1040 (.done 1486 628 [(741,747,112),(782,1110,0),(1185,1203,97)])
    (.done 1486 656 [(784,788,122),(828,1203,0),(1299,1312,107)])))))
    (.splitM 13987 (.splitD 1184 (.splitM 13893 (.splitD 1136 (.done 1479 674 [(862,871,106),(920,1180,0),(1266,1287,95)])
    (.splitM 13846 (.done 1479 706 [(920,927,113),(985,998,101),(1061,1176,0),(1261,1282,95),(1401,1411,115)])
    (.done 1480 674 [(703,708,115),(923,930,113),(989,1001,103),(1065,1180,0),(1266,1287,95),(1406,1415,117)])))
    (.splitD 1136 (.done 1481 679 [(868,877,106),(926,1187,0),(1275,1295,97)])
    (.splitM 13940 (.done 1481 676 [(706,710,120),(926,933,113),(992,1005,101),(1068,1183,0),(1270,1291,96),(1412,1420,120)])
    (.done 1483 679 [(708,713,115),(929,937,110),(995,1187,0),(1275,1295,97),(1417,1425,120)]))))
    (.splitM 13893 (.splitD 1232 (.done 1479 708 [(739,744,116),(985,998,101),(1061,1287,0),(1396,1415,100)])
    (.splitM 13846 (.done 1479 743 [(985,990,123),(1061,1073,104),(1150,1282,0),(1391,1411,99)])
    (.done 1480 708 [(739,745,112),(989,994,123),(1065,1077,104),(1153,1287,0),(1396,1415,100)])))
    (.splitD 1232 (.splitM 13940 (.done 1481 710 [(928,930,142),(992,1001,109),(1068,1291,0),(1406,1420,107)])
    (.done 1483 713 [(929,933,126),(995,1005,107),(1072,1295,0),(1412,1425,109)]))
    (.splitM 13940 (.done 1481 748 [(992,998,119),(1068,1081,103),(1157,1291,0),(1401,1420,100)])
    (.done 1483 713 [(744,750,112),(995,1001,119),(1072,1085,103),(1161,1295,0),(1406,1425,100)])))))
    (.splitD 1184 (.splitM 14080 (.splitD 1136 (.done 1484 683 [(874,1195,0),(1285,1304,98)])
    (.splitM 14033 (.done 1484 681 [(711,715,120),(932,940,111),(999,1012,101),(1075,1191,0),(1280,1299,98),(1422,1429,123)])
    (.done 1485 683 [(713,717,120),(935,943,111),(1002,1195,0),(1284,1304,97),(1427,1434,123)])))
    (.splitD 1136 (.done 1486 688 [(832,834,140),(880,1203,0),(1294,1312,100)])
    (.splitM 14127 (.done 1486 685 [(716,720,120),(880,884,125),(938,947,108),(1005,1199,0),(1289,1308,98),(1432,1439,123)])
    (.done 1487 688 [(719,720,152),(882,887,120),(941,950,108),(1009,1203,0),(1294,1312,100),(1438,1440,152)]))))
    (.splitM 14080 (.splitD 1232 (.splitM 14033 (.done 1484 715 [(932,937,121),(999,1009,107),(1075,1299,0),(1417,1429,111)])
    (.done 1485 717 [(935,940,121),(1002,1012,107),(1079,1304,0),(1422,1434,111)]))
    (.splitM 14033 (.done 1484 715 [(747,753,112),(999,1005,119),(1075,1089,101),(1165,1299,0),(1411,1429,101)])
    (.done 1485 717 [(750,755,116),(1002,1008,119),(1079,1092,103),(1169,1304,0),(1417,1434,103)])))
    (.splitD 1232 (.splitM 14127 (.done 1486 720 [(938,943,121),(1005,1016,105),(1083,1308,0),(1427,1439,111)])
    (.done 1487 722 [(941,947,117),(1009,1019,107),(1086,1312,0),(1432,1443,113)]))
    (.splitM 14127 (.done 1486 720 [(752,757,116),(1005,1012,115),(1083,1096,103),(1173,1308,0),(1422,1439,103)])
    (.done 1487 722 [(755,760,116),(1009,1016,115),(1086,1100,101),(1177,1312,0),(1427,1443,104)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s14174_14548_896_1280 : BadBox 14174 14548 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 14361 (.splitD 992 (.done 1489 1219 [])
    (.splitM 14267 (.splitD 1040 (.done 1489 632 [(746,752,112),(787,1118,0),(1194,1211,99)])
    (.done 1489 661 [(787,794,110),(833,1211,0),(1308,1321,107)]))
    (.splitD 1040 (.done 1491 636 [(750,1125,0),(1202,1219,99)])
    (.done 1491 665 [(792,799,110),(839,1219,0),(1317,1329,109)]))))
    (.splitD 992 (.splitM 14454 (.done 1493 1132 [(1215,1226,109)])
    (.done 1496 1139 [(1223,1234,109)]))
    (.splitM 14454 (.splitD 1040 (.done 1493 640 [(755,1132,0),(1211,1226,102)])
    (.done 1493 669 [(797,1226,0),(1327,1338,111)]))
    (.splitD 1040 (.done 1496 644 [(760,1139,0),(1219,1234,102)])
    (.done 1496 644 [(668,672,119),(803,810,110),(850,1234,0),(1336,1344,119)])))))
    (.splitM 14361 (.splitD 1184 (.splitM 14267 (.splitD 1136 (.done 1489 692 [(833,840,111),(885,1211,0),(1303,1321,100)])
    (.done 1489 692 [(885,893,109),(944,1211,0),(1299,1321,95)]))
    (.splitD 1136 (.done 1491 665 [(691,696,114),(839,846,111),(891,1219,0),(1313,1329,103)])
    (.done 1491 697 [(891,899,109),(951,1219,0),(1308,1329,96)])))
    (.splitM 14267 (.splitD 1232 (.splitM 14220 (.done 1489 690 [(719,724,115),(944,950,117),(1012,1023,105),(1090,1316,0),(1438,1448,115)])
    (.done 1490 692 [(721,727,111),(948,953,122),(1015,1027,103),(1093,1321,0),(1443,1453,115)]))
    (.splitM 14220 (.done 1489 724 [(758,762,122),(1012,1019,115),(1090,1104,101),(1181,1316,0),(1432,1448,104)])
    (.done 1490 727 [(761,765,122),(1015,1023,112),(1093,1108,100),(1185,1321,0),(1437,1453,105)])))
    (.splitD 1232 (.splitM 14314 (.done 1491 694 [(724,729,116),(951,957,118),(1019,1030,105),(1097,1215,0),(1303,1325,95),(1448,1457,118)])
    (.done 1492 697 [(726,731,116),(954,960,118),(1022,1034,103),(1101,1219,0),(1308,1329,96),(1453,1462,118)]))
    (.splitM 14314 (.done 1491 729 [(763,767,122),(1019,1026,116),(1097,1112,100),(1188,1325,0),(1443,1457,108)])
    (.done 1492 731 [(766,768,138),(1022,1030,113),(1101,1116,100),(1192,1329,0),(1448,1462,108)])))))
    (.splitD 1184 (.splitM 14454 (.splitD 1136 (.done 1493 669 [(844,852,108),(897,1226,0),(1322,1338,103)])
    (.done 1493 701 [(897,905,110),(957,1226,0),(1317,1338,96)]))
    (.splitD 1136 (.done 1496 673 [(850,858,108),(903,1234,0),(1331,1346,104)])
    (.done 1496 705 [(903,912,107),(963,1234,0),(1327,1346,99)])))
    (.splitM 14454 (.splitD 1232 (.splitM 14407 (.done 1493 699 [(729,734,116),(957,963,118),(1025,1037,103),(1104,1222,0),(1312,1333,96),(1458,1467,118)])
    (.done 1495 701 [(731,736,116),(960,967,114),(1029,1041,104),(1108,1226,0),(1317,1338,96),(1463,1471,121)]))
    (.done 1493 736 [(1025,1037,103),(1104,1338,0),(1453,1471,102)]))
    (.splitD 1232 (.splitM 14501 (.done 1496 703 [(734,738,121),(963,970,114),(1032,1045,102),(1111,1230,0),(1322,1342,98),(1469,1476,124)])
    (.done 1497 705 [(737,741,121),(966,973,114),(1035,1048,102),(1115,1234,0),(1326,1346,98),(1474,1481,124)]))
    (.done 1496 741 [(1032,1044,104),(1111,1346,0),(1463,1481,102)]))))))
  decide +kernel
private lemma s13800_14548_896_1280 : BadBox 13800 14548 896 1280 := divideM s13800_14174_896_1280 s14174_14548_896_1280
private lemma s13800_14548_512_1280 : BadBox 13800 14548 512 1280 := divideD s13800_14548_512_896 s13800_14548_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s14548_15296_512_896 : BadBox 14548 15296 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1498 1152 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s14548_14922_896_1280 : BadBox 14548 14922 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 14735 (.splitD 992 (.splitM 14641 (.done 1498 1146 [(1232,1242,112)])
    (.done 1500 1154 [(1240,1248,117)]))
    (.done 1498 652 [(736,737,153),(765,1250,0)]))
    (.splitD 992 (.done 1503 1168 [])
    (.splitM 14828 (.done 1503 656 [(736,742,112),(775,1161,0),(1240,1257,100)])
    (.done 1505 660 [(741,747,112),(780,1168,0),(1249,1265,101)]))))
    (.splitM 14735 (.splitD 1184 (.splitM 14641 (.splitD 1136 (.done 1498 678 [(855,864,106),(909,1242,0),(1341,1355,106)])
    (.done 1498 710 [(909,918,107),(969,1242,0),(1336,1355,99)]))
    (.splitD 1136 (.done 1500 682 [(861,869,109),(915,1250,0),(1350,1363,108)])
    (.done 1500 714 [(915,924,107),(976,1250,0),(1345,1363,100)])))
    (.splitM 14641 (.splitD 1232 (.splitM 14594 (.done 1498 708 [(739,743,121),(969,977,111),(1039,1052,102),(1119,1238,0),(1331,1350,99),(1479,1485,128)])
    (.done 1499 710 [(742,744,137),(972,980,111),(1042,1055,102),(1122,1242,0),(1336,1355,99),(1484,1488,137)]))
    (.splitM 14594 (.done 1498 708 [(737,743,112),(1039,1048,110),(1119,1135,99),(1212,1350,0),(1474,1485,114)])
    (.done 1499 710 [(739,745,112),(976,977,159),(1042,1052,108),(1122,1355,0),(1479,1490,114)])))
    (.splitD 1232 (.done 1500 714 [(976,987,104),(1045,1363,0)])
    (.splitM 14688 (.done 1500 712 [(742,748,112),(976,980,127),(1045,1055,108),(1126,1143,98),(1220,1246,90),(1336,1359,95),(1484,1495,114)])
    (.done 1502 714 [(744,750,112),(979,983,128),(1049,1059,108),(1129,1147,96),(1224,1250,90),(1340,1363,95),(1489,1500,114)])))))
    (.splitD 1184 (.splitM 14828 (.splitD 1136 (.done 1503 686 [(866,875,106),(920,1257,0),(1359,1372,108)])
    (.done 1503 719 [(920,930,105),(982,1257,0),(1355,1372,102)]))
    (.splitD 1136 (.done 1505 690 [(872,881,106),(926,1265,0),(1369,1380,112)])
    (.done 1505 690 [(718,720,136),(926,1265,0),(1364,1380,103)])))
    (.splitM 14828 (.splitD 1232 (.done 1503 719 [(982,993,104),(1052,1257,0),(1350,1372,96)])
    (.splitM 14781 (.done 1503 717 [(747,752,116),(982,987,122),(1052,1062,108),(1133,1254,0),(1345,1367,96),(1495,1504,119)])
    (.done 1504 719 [(750,755,116),(985,990,123),(1055,1066,106),(1137,1155,97),(1231,1257,90),(1350,1372,96),(1500,1509,119)])))
    (.splitD 1232 (.done 1505 723 [(928,933,121),(988,1000,103),(1059,1265,0),(1359,1380,97)])
    (.splitM 14875 (.done 1505 721 [(752,757,116),(988,993,123),(1059,1070,106),(1140,1261,0),(1354,1376,96),(1505,1514,119)])
    (.done 1506 723 [(755,759,122),(991,997,119),(1062,1073,106),(1144,1265,0),(1359,1380,97),(1510,1518,122)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s14922_15296_896_1280 : BadBox 14922 15296 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 15109 (.splitD 992 (.done 1507 1182 [])
    (.splitM 15015 (.splitD 1040 (.done 1507 637 [(746,752,112),(785,1175,0),(1262,1273,110)])
    (.done 1507 664 [(785,791,113),(829,1175,0),(1257,1273,102)]))
    (.splitD 1040 (.done 1510 641 [(750,1182,0),(1270,1281,110)])
    (.done 1510 669 [(790,796,113),(834,1182,0),(1266,1281,103)]))))
    (.splitD 992 (.done 1512 1197 [])
    (.splitM 15202 (.splitD 1040 (.done 1512 645 [(755,1190,0),(1279,1289,113)])
    (.done 1512 672 [(795,801,113),(839,1190,0),(1274,1289,103)]))
    (.done 1514 648 [(760,1197,0),(1283,1296,107)]))))
    (.splitM 15109 (.splitD 1184 (.splitM 15015 (.splitD 1136 (.splitM 14968 (.done 1507 662 [(689,692,126),(877,884,112),(932,1172,0),(1253,1269,101),(1378,1384,126)])
    (.done 1508 664 [(691,695,120),(832,835,130),(880,887,112),(935,1175,0),(1257,1273,102),(1383,1389,126)]))
    (.done 1507 695 [(880,884,125),(932,1273,0),(1373,1389,104)]))
    (.splitD 1136 (.done 1510 669 [(693,696,126),(834,840,115),(883,1281,0),(1387,1392,130)])
    (.done 1510 699 [(883,890,112),(938,1281,0),(1383,1397,107)])))
    (.splitM 15015 (.splitD 1232 (.done 1507 728 [(932,940,111),(994,1273,0),(1369,1389,98)])
    (.splitM 14968 (.done 1507 725 [(757,762,117),(994,1000,119),(1065,1077,104),(1147,1166,96),(1243,1269,90),(1364,1384,98),(1515,1523,122)])
    (.done 1508 728 [(760,764,122),(997,1003,119),(1069,1080,106),(1151,1170,96),(1247,1273,90),(1368,1389,97),(1520,1528,122)])))
    (.splitD 1232 (.done 1510 732 [(938,946,111),(1001,1013,103),(1072,1281,0),(1378,1397,100)])
    (.splitM 15062 (.done 1510 730 [(763,766,128),(1001,1007,119),(1072,1084,104),(1155,1174,96),(1251,1277,90),(1373,1393,98),(1526,1532,128)])
    (.done 1511 732 [(765,768,128),(1004,1010,119),(1075,1088,103),(1158,1281,0),(1378,1397,100),(1531,1536,133)])))))
    (.splitD 1184 (.splitM 15202 (.splitD 1136 (.done 1512 673 [(839,846,111),(888,1190,0),(1270,1289,98)])
    (.splitM 15155 (.done 1512 671 [(696,701,115),(888,893,120),(944,952,111),(1007,1285,0),(1392,1401,117)])
    (.done 1513 673 [(698,703,115),(891,896,120),(947,955,111),(1010,1190,0),(1270,1289,98),(1397,1406,117)])))
    (.splitD 1136 (.done 1514 677 [(844,851,111),(894,1197,0),(1278,1296,99)])
    (.splitM 15249 (.done 1514 675 [(700,705,115),(894,899,120),(950,958,111),(1013,1193,0),(1274,1293,98),(1401,1410,117)])
    (.done 1515 677 [(703,707,120),(897,901,126),(953,962,108),(1016,1197,0),(1278,1296,99),(1406,1414,120)]))))
    (.splitM 15202 (.splitD 1232 (.splitM 15155 (.done 1512 701 [(730,734,121),(944,949,122),(1007,1017,107),(1079,1285,0),(1387,1401,107)])
    (.done 1513 703 [(732,737,116),(947,952,122),(1010,1020,107),(1082,1289,0),(1392,1406,107)]))
    (.done 1512 737 [(1007,1017,107),(1079,1406,0)]))
    (.splitD 1232 (.splitM 15249 (.done 1514 705 [(735,739,121),(950,955,122),(1013,1023,107),(1085,1293,0),(1397,1410,109)])
    (.done 1515 707 [(737,741,121),(953,958,122),(1016,1027,105),(1089,1296,0),(1401,1414,109)]))
    (.done 1514 741 [(1013,1023,107),(1085,1296,0),(1392,1414,97)]))))))
  decide +kernel
private lemma s14548_15296_896_1280 : BadBox 14548 15296 896 1280 := divideM s14548_14922_896_1280 s14922_15296_896_1280
private lemma s14548_15296_512_1280 : BadBox 14548 15296 512 1280 := divideD s14548_15296_512_896 s14548_15296_896_1280
private lemma s13800_15296_512_1280 : BadBox 13800 15296 512 1280 := divideM s13800_14548_512_1280 s14548_15296_512_1280
private lemma s12304_15296_512_1280 : BadBox 12304 15296 512 1280 := divideM s12304_13800_512_1280 s13800_15296_512_1280
private lemma s9312_15296_512_1280 : BadBox 9312 15296 512 1280 := divideM s9312_12304_512_1280 s12304_15296_512_1280
private lemma s3328_15296_512_1280 : BadBox 3328 15296 512 1280 := divideM s3328_9312_512_1280 s9312_15296_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s15296_16044_512_896 : BadBox 15296 16044 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1516 1152 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s15296_15670_896_1280 : BadBox 15296 15670 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 15483 (.splitD 992 (.done 1516 1211 [])
    (.splitM 15389 (.done 1516 652 [(764,1204,0),(1291,1304,107)])
    (.done 1518 656 [(736,738,137),(769,1211,0),(1300,1312,109)])))
    (.splitD 992 (.done 1521 1226 [])
    (.splitM 15576 (.splitD 1040 (.done 1521 634 [(737,742,116),(774,1131,0),(1203,1218,102)])
    (.done 1521 660 [(814,1218,0),(1308,1320,109)]))
    (.splitD 1040 (.done 1523 638 [(741,1138,0),(1211,1226,102)])
    (.done 1523 664 [(819,1226,0),(1317,1328,111)])))))
    (.splitM 15483 (.splitD 1184 (.splitM 15389 (.splitD 1136 (.done 1516 681 [(849,857,108),(899,1204,0),(1287,1304,101)])
    (.splitM 15342 (.done 1516 679 [(705,709,120),(899,904,120),(956,965,108),(1019,1200,0),(1282,1300,99),(1411,1418,123)])
    (.done 1517 681 [(707,712,115),(902,907,121),(958,968,106),(1022,1204,0),(1287,1304,101),(1415,1423,120)])))
    (.splitD 1136 (.done 1518 685 [(854,862,109),(905,1211,0),(1295,1312,101)])
    (.splitM 15436 (.done 1518 683 [(710,714,120),(905,910,121),(961,971,106),(1025,1208,0),(1291,1308,101),(1420,1427,123)])
    (.done 1520 685 [(712,716,120),(908,913,121),(964,974,106),(1029,1211,0),(1295,1312,101),(1425,1431,127)]))))
    (.splitM 15389 (.splitD 1232 (.splitM 15342 (.done 1516 709 [(740,743,128),(956,961,122),(1019,1030,105),(1092,1300,0),(1406,1418,111)])
    (.done 1517 712 [(742,744,137),(958,965,114),(1022,1033,105),(1095,1304,0),(1411,1423,111)]))
    (.done 1516 745 [(1019,1030,105),(1092,1304,0),(1401,1423,97)]))
    (.splitD 1232 (.done 1518 716 [(961,971,106),(1025,1312,0),(1415,1431,104)])
    (.done 1518 750 [(1025,1037,103),(1099,1312,0),(1410,1431,98)]))))
    (.splitD 1184 (.splitM 15576 (.splitD 1136 (.done 1521 689 [(860,868,109),(910,1218,0),(1304,1320,102)])
    (.splitM 15529 (.done 1521 687 [(714,718,120),(910,916,117),(967,977,106),(1032,1215,0),(1299,1316,101),(1429,1435,127)])
    (.done 1522 689 [(717,720,127),(913,919,117),(970,980,106),(1035,1218,0),(1304,1320,102),(1434,1440,127)])))
    (.done 1523 693 [(719,720,152),(865,873,109),(916,1226,0),(1308,1328,97),(1439,1440,168)]))
    (.splitM 15576 (.splitD 1232 (.done 1521 720 [(967,977,106),(1032,1320,0),(1425,1440,106)])
    (.done 1521 754 [(1032,1043,106),(1105,1320,0),(1420,1440,99)]))
    (.splitD 1232 (.done 1523 724 [(973,983,106),(1038,1328,0),(1434,1448,108)])
    (.splitM 15623 (.done 1523 722 [(752,757,116),(976,977,159),(1038,1047,110),(1112,1127,100),(1198,1324,0),(1429,1444,106)])
    (.done 1524 724 [(754,759,116),(976,980,127),(1041,1050,110),(1115,1328,0),(1434,1448,108)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s15670_16044_896_1280 : BadBox 15670 16044 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 15857 (.splitD 992 (.done 1525 1151 [(1223,1240,100)])
    (.splitM 15763 (.splitD 1040 (.done 1525 641 [(746,1145,0),(1219,1233,104)])
    (.done 1525 668 [(784,789,117),(824,1233,0),(1325,1335,113)]))
    (.splitD 1040 (.done 1527 645 [(750,1151,0),(1226,1240,104)])
    (.done 1527 672 [(788,794,113),(829,1240,0),(1334,1343,116)]))))
    (.splitD 992 (.done 1529 1165 [(1238,1248,112)])
    (.done 1529 652 [(671,672,151),(755,1254,0),(1342,1344,151)])))
    (.splitM 15857 (.splitD 1184 (.splitM 15763 (.done 1525 697 [(870,1233,0),(1316,1335,99)])
    (.splitD 1136 (.done 1527 672 [(832,835,130),(875,1240,0),(1329,1343,106)])
    (.done 1527 701 [(880,881,157),(927,1240,0),(1325,1343,100)])))
    (.splitM 15763 (.splitD 1232 (.done 1525 729 [(979,989,107),(1044,1335,0),(1443,1457,108)])
    (.splitM 15716 (.done 1525 726 [(757,761,122),(979,983,128),(1044,1053,110),(1119,1134,100),(1205,1331,0),(1439,1452,109)])
    (.done 1526 729 [(759,763,122),(982,986,128),(1047,1057,108),(1122,1335,0),(1443,1457,108)])))
    (.splitD 1232 (.splitM 15810 (.done 1527 699 [(726,731,116),(928,931,133),(985,993,112),(1050,1063,102),(1125,1236,0),(1321,1339,100),(1453,1461,121)])
    (.done 1528 701 [(728,733,116),(930,934,126),(988,996,112),(1054,1067,102),(1129,1240,0),(1325,1343,100),(1457,1465,121)]))
    (.splitM 15810 (.done 1527 731 [(762,766,122),(985,989,128),(1050,1060,108),(1125,1339,0),(1448,1461,109)])
    (.done 1528 733 [(764,768,122),(988,993,123),(1054,1063,111),(1129,1343,0),(1453,1465,111)])))))
    (.splitD 1184 (.splitM 15950 (.splitD 1136 (.done 1529 676 [(834,840,115),(880,1247,0),(1338,1351,108)])
    (.done 1529 705 [(880,887,112),(932,942,105),(991,1247,0),(1333,1351,100)]))
    (.splitD 1136 (.done 1531 680 [(839,846,111),(886,1254,0),(1346,1359,108)])
    (.done 1531 709 [(886,892,116),(938,1254,0),(1342,1359,102)])))
    (.splitM 15950 (.splitD 1232 (.splitM 15903 (.done 1529 703 [(731,735,121),(932,936,126),(991,999,112),(1057,1070,102),(1132,1243,0),(1329,1347,100),(1462,1469,124)])
    (.done 1530 705 [(733,737,121),(935,939,126),(993,1002,109),(1060,1073,102),(1135,1247,0),(1333,1351,100),(1467,1474,124)]))
    (.splitM 15903 (.done 1529 735 [(767,768,154),(991,996,123),(1057,1067,108),(1132,1347,0),(1457,1469,111)])
    (.done 1530 737 [(993,999,119),(1060,1070,108),(1135,1351,0),(1462,1474,112)])))
    (.splitD 1232 (.splitM 15997 (.done 1531 707 [(735,739,121),(938,942,127),(996,1005,109),(1063,1251,0),(1338,1355,102),(1471,1478,124)])
    (.done 1533 709 [(738,741,128),(941,945,127),(999,1008,109),(1066,1254,0),(1342,1359,102),(1476,1482,128)]))
    (.splitM 15997 (.done 1531 739 [(996,1002,119),(1063,1073,108),(1139,1355,0),(1467,1478,114)])
    (.done 1533 741 [(999,1005,119),(1066,1077,106),(1142,1359,0),(1471,1482,114)])))))))
  decide +kernel
private lemma s15296_16044_896_1280 : BadBox 15296 16044 896 1280 := divideM s15296_15670_896_1280 s15670_16044_896_1280
private lemma s15296_16044_512_1280 : BadBox 15296 16044 512 1280 := divideD s15296_16044_512_896 s15296_16044_896_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s16044_16792_512_896 : BadBox 16044 16792 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1534 1137 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s16044_16418_896_1280 : BadBox 16044 16418 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 16231 (.splitD 992 (.done 1534 1178 [])
    (.done 1534 660 [(736,738,137),(764,1269,0)]))
    (.splitD 992 (.done 1538 1191 [])
    (.splitM 16324 (.done 1538 664 [(737,1185,0),(1261,1276,103)])
    (.done 1540 667 [(742,747,116),(777,1191,0),(1269,1283,105)]))))
    (.splitM 16231 (.splitD 1184 (.splitM 16137 (.splitD 1136 (.done 1534 684 [(844,851,111),(891,1261,0),(1355,1367,110)])
    (.done 1534 713 [(891,898,113),(943,1261,0),(1350,1367,102)]))
    (.splitD 1136 (.done 1536 687 [(849,856,111),(896,1269,0),(1363,1374,112)])
    (.done 1536 687 [(712,717,115),(896,903,113),(949,1269,0),(1359,1374,105)])))
    (.splitM 16137 (.splitD 1232 (.splitM 16090 (.done 1534 711 [(740,743,128),(943,948,122),(1002,1011,109),(1069,1258,0),(1346,1363,102),(1481,1486,132)])
    (.done 1535 713 [(742,744,137),(946,951,122),(1005,1014,110),(1072,1261,0),(1350,1367,102),(1485,1488,144)]))
    (.splitM 16090 (.done 1534 711 [(738,743,116),(1002,1008,119),(1069,1080,106),(1146,1163,98),(1234,1258,92),(1342,1363,97),(1476,1486,116)])
    (.done 1535 746 [(1005,1011,119),(1072,1083,106),(1149,1167,97),(1237,1261,92),(1346,1367,97),(1481,1491,116)])))
    (.splitD 1232 (.done 1536 717 [(949,957,111),(1008,1269,0),(1355,1374,99)])
    (.splitM 16184 (.done 1536 748 [(1008,1014,119),(1075,1087,105),(1152,1170,97),(1241,1265,92),(1350,1370,98),(1485,1495,116)])
    (.done 1537 717 [(745,750,116),(1011,1017,119),(1078,1090,105),(1156,1269,0),(1354,1374,98),(1490,1499,119)])))))
    (.splitD 1184 (.splitM 16324 (.splitD 1136 (.done 1538 691 [(854,861,112),(901,1276,0),(1372,1382,114)])
    (.done 1538 691 [(716,720,120),(901,909,110),(954,1276,0),(1367,1382,105)]))
    (.splitD 1136 (.done 1540 695 [(859,866,112),(906,1283,0),(1380,1390,114)])
    (.done 1540 695 [(906,914,110),(960,1283,0),(1376,1390,107)])))
    (.splitM 16324 (.splitD 1232 (.done 1538 721 [(954,963,108),(1014,1276,0),(1363,1382,99)])
    (.splitM 16277 (.done 1538 719 [(747,752,116),(1014,1021,116),(1082,1093,107),(1159,1177,97),(1248,1272,92),(1359,1378,99),(1495,1503,121)])
    (.done 1539 721 [(749,754,116),(1017,1024,116),(1085,1097,105),(1162,1181,96),(1252,1276,92),(1363,1382,99),(1499,1508,119)])))
    (.splitD 1232 (.done 1540 725 [(960,969,109),(1020,1283,0),(1372,1390,101)])
    (.splitM 16371 (.done 1540 723 [(752,756,121),(1020,1027,116),(1088,1100,105),(1166,1185,96),(1255,1279,92),(1367,1386,100),(1504,1512,121)])
    (.done 1541 725 [(754,758,122),(1023,1030,116),(1091,1103,105),(1169,1188,96),(1259,1283,92),(1371,1390,100),(1509,1516,125)])))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s16418_16792_896_1280 : BadBox 16418 16792 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 1088 (.splitM 16605 (.splitD 992 (.done 1542 1205 [])
    (.splitM 16511 (.done 1542 671 [(746,1198,0),(1277,1290,107)])
    (.done 1544 649 [(670,672,135),(750,1205,0),(1285,1297,109)])))
    (.splitD 992 (.done 1546 1218 [])
    (.splitM 16698 (.done 1546 653 [(754,1211,0),(1293,1305,109)])
    (.done 1548 656 [(759,1218,0),(1300,1312,109)]))))
    (.splitM 16605 (.splitD 1184 (.splitM 16511 (.splitD 1136 (.done 1542 671 [(694,696,136),(864,1198,0),(1273,1290,100),(1389,1392,142)])
    (.done 1542 699 [(912,920,110),(965,1290,0),(1384,1398,107)]))
    (.splitD 1136 (.done 1544 675 [(869,1205,0),(1281,1297,102)])
    (.done 1544 703 [(917,925,110),(971,1297,0),(1393,1406,109)])))
    (.splitM 16511 (.splitD 1232 (.done 1542 729 [(965,974,109),(1026,1290,0),(1380,1398,101)])
    (.splitM 16464 (.done 1542 727 [(756,760,122),(1026,1033,116),(1094,1107,103),(1172,1287,0),(1376,1394,101),(1513,1520,125)])
    (.done 1543 729 [(759,763,122),(1029,1036,116),(1097,1110,103),(1176,1195,96),(1266,1290,92),(1380,1398,101),(1518,1525,125)])))
    (.splitD 1232 (.done 1544 734 [(971,980,109),(1031,1297,0),(1389,1406,102)])
    (.splitM 16558 (.done 1544 732 [(761,765,122),(1031,1039,113),(1100,1113,103),(1179,1294,0),(1384,1402,101),(1523,1529,128)])
    (.done 1545 734 [(763,767,122),(976,977,159),(1034,1042,113),(1103,1297,0),(1388,1406,101),(1527,1533,128)])))))
    (.splitD 1184 (.splitM 16698 (.splitD 1136 (.done 1546 679 [(832,836,124),(873,1211,0),(1289,1305,102)])
    (.done 1546 707 [(922,1305,0),(1401,1413,111)]))
    (.splitD 1136 (.done 1548 682 [(834,840,115),(878,1218,0),(1296,1312,102)])
    (.done 1548 711 [(880,884,125),(927,936,108),(982,1312,0),(1410,1421,113)])))
    (.splitM 16698 (.splitD 1232 (.done 1546 738 [(976,986,106),(1037,1305,0),(1397,1413,104)])
    (.splitM 16651 (.done 1546 736 [(766,768,138),(976,980,127),(1037,1045,113),(1107,1120,103),(1186,1301,0),(1393,1409,104),(1532,1536,138)])
    (.done 1547 738 [(979,983,128),(1040,1049,110),(1110,1123,103),(1189,1305,0),(1397,1413,104)])))
    (.splitD 1232 (.splitM 16745 (.done 1548 709 [(736,740,121),(928,931,133),(982,989,115),(1043,1308,0),(1406,1417,113)])
    (.done 1549 711 [(738,742,121),(930,934,126),(985,992,115),(1046,1312,0),(1410,1421,113)]))
    (.done 1548 742 [(982,989,115),(1043,1312,0),(1401,1421,99)]))))))
  decide +kernel
private lemma s16044_16792_896_1280 : BadBox 16044 16792 896 1280 := divideM s16044_16418_896_1280 s16418_16792_896_1280
private lemma s16044_16792_512_1280 : BadBox 16044 16792 512 1280 := divideD s16044_16792_512_896 s16044_16792_896_1280
private lemma s15296_16792_512_1280 : BadBox 15296 16792 512 1280 := divideM s15296_16044_512_1280 s16044_16792_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s16792_17540_512_1280 : BadBox 16792 17540 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 896 (.done 1550 1152 [])
    (.splitM 17166 (.splitD 1088 (.splitM 16979 (.splitD 992 (.done 1550 1232 [])
    (.splitM 16885 (.done 1550 660 [(763,1225,0),(1308,1319,111)])
    (.splitD 1040 (.done 1552 639 [(736,739,128),(767,1149,0),(1218,1232,104)])
    (.done 1552 663 [(804,810,114),(844,1232,0),(1316,1326,113)]))))
    (.splitD 992 (.done 1554 1245 [])
    (.splitM 17072 (.splitD 1040 (.done 1554 642 [(738,743,116),(771,1156,0),(1226,1238,108)])
    (.done 1554 667 [(808,1238,0),(1324,1333,116)]))
    (.splitD 1040 (.done 1556 646 [(742,747,116),(776,1162,0),(1233,1245,108)])
    (.done 1556 671 [(812,1245,0),(1332,1341,116)])))))
    (.splitM 16979 (.splitD 1184 (.splitM 16885 (.splitD 1136 (.done 1550 686 [(839,845,115),(883,1225,0),(1304,1319,104)])
    (.splitM 16838 (.done 1550 684 [(709,713,120),(883,887,125),(932,939,114),(987,1221,0),(1300,1315,104),(1418,1425,123)])
    (.done 1551 686 [(711,715,120),(886,890,125),(935,942,114),(990,1225,0),(1304,1319,104),(1423,1429,127)])))
    (.splitD 1136 (.done 1552 690 [(844,850,115),(888,1232,0),(1312,1326,106)])
    (.splitM 16932 (.done 1552 688 [(713,717,120),(888,892,125),(938,945,114),(993,1228,0),(1308,1323,104),(1427,1433,127)])
    (.done 1553 690 [(715,719,120),(891,895,125),(940,947,114),(996,1232,0),(1312,1326,106),(1431,1437,127)]))))
    (.splitM 16885 (.splitD 1232 (.splitM 16838 (.done 1550 713 [(740,744,121),(932,936,126),(987,995,112),(1049,1315,0),(1414,1425,113)])
    (.done 1551 715 [(743,744,153),(935,939,126),(990,998,112),(1052,1319,0),(1418,1429,113)]))
    (.done 1550 746 [(987,995,112),(1049,1319,0),(1410,1429,100)]))
    (.splitD 1232 (.done 1552 719 [(938,945,114),(993,1326,0),(1423,1437,107)])
    (.done 1552 750 [(993,1001,112),(1055,1326,0),(1418,1437,100)]))))
    (.splitD 1184 (.splitM 17072 (.splitD 1136 (.done 1554 694 [(848,855,111),(893,1238,0),(1320,1333,107)])
    (.done 1554 694 [(717,720,127),(893,900,113),(943,1238,0),(1316,1333,101),(1435,1440,131)]))
    (.done 1556 697 [(853,860,112),(898,1245,0),(1324,1341,101)]))
    (.splitM 17072 (.splitD 1232 (.done 1554 722 [(943,950,114),(998,1333,0),(1431,1444,109)])
    (.done 1554 754 [(998,1006,112),(1061,1333,0),(1427,1444,103)]))
    (.splitD 1232 (.done 1556 726 [(948,956,111),(1004,1341,0),(1440,1452,111)])
    (.done 1556 758 [(1004,1012,112),(1067,1341,0),(1435,1452,103)]))))))
    (.splitD 1088 (.splitM 17353 (.splitD 992 (.done 1558 1174 [(1244,1248,133)])
    (.splitM 17259 (.done 1558 649 [(669,672,125),(746,1252,0),(1339,1344,130)])
    (.done 1560 653 [(750,1174,0),(1243,1258,103)])))
    (.done 1562 1272 []))
    (.splitM 17353 (.splitD 1184 (.splitM 17259 (.done 1558 701 [(858,865,112),(903,1252,0),(1331,1348,101)])
    (.done 1560 705 [(862,1258,0),(1339,1355,103)]))
    (.splitM 17259 (.splitD 1232 (.done 1558 730 [(953,961,111),(1009,1348,0),(1448,1460,111)])
    (.done 1558 762 [(1009,1018,110),(1072,1348,0),(1444,1460,105)]))
    (.splitD 1232 (.done 1560 734 [(958,967,108),(1015,1355,0),(1457,1468,113)])
    (.done 1560 766 [(1015,1024,110),(1078,1355,0),(1452,1468,105)]))))
    (.splitD 1184 (.splitM 17446 (.done 1562 709 [(867,1265,0),(1347,1362,105)])
    (.splitD 1136 (.done 1564 685 [(832,836,124),(872,1272,0),(1359,1369,114)])
    (.done 1564 712 [(918,926,110),(969,1272,0),(1355,1369,106)])))
    (.splitM 17446 (.splitD 1232 (.done 1562 738 [(964,972,111),(1020,1362,0),(1465,1476,114)])
    (.done 1562 738 [(765,768,128),(1020,1030,107),(1084,1362,0),(1461,1476,106)]))
    (.splitD 1232 (.done 1564 712 [(737,742,116),(969,978,109),(1026,1272,0),(1351,1369,100),(1474,1483,118)])
    (.done 1564 742 [(1026,1036,108),(1090,1369,0),(1469,1483,108)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s17540_18288_512_896 : BadBox 17540 18288 512 896 := by
  apply plan_sound _ _ _ _
    (.done 1566 1152 [])
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s17540_18288_896_1280 : BadBox 17540 18288 896 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 17914 (.splitD 1088 (.splitM 17727 (.splitD 992 (.done 1566 1199 [])
    (.done 1566 667 [(736,739,128),(762,1285,0)]))
    (.splitD 992 (.done 1570 1212 [])
    (.splitM 17820 (.done 1570 670 [(738,1206,0),(1279,1292,107)])
    (.done 1572 649 [(669,672,125),(742,1212,0),(1287,1298,111)]))))
    (.splitM 17727 (.splitD 1184 (.splitM 17633 (.splitD 1136 (.done 1566 689 [(835,841,115),(877,1278,0),(1367,1377,114)])
    (.done 1566 716 [(880,882,141),(923,931,110),(974,1278,0),(1363,1377,106)]))
    (.splitD 1136 (.done 1568 692 [(839,845,115),(881,1199,0),(1269,1285,102),(1374,1384,114)])
    (.done 1568 720 [(881,887,116),(928,936,110),(979,1285,0),(1370,1384,107)])))
    (.splitM 17633 (.splitD 1232 (.done 1566 716 [(741,744,128),(928,929,158),(974,983,109),(1031,1278,0),(1359,1377,101),(1482,1488,128)])
    (.done 1566 746 [(976,980,127),(1031,1377,0),(1478,1491,110)]))
    (.splitD 1232 (.done 1568 720 [(928,934,117),(979,1285,0),(1366,1384,101)])
    (.splitM 17680 (.done 1568 718 [(743,748,116),(979,983,128),(1037,1044,116),(1102,1114,105),(1175,1282,0),(1362,1380,101),(1486,1495,119)])
    (.done 1569 720 [(745,750,116),(982,986,128),(1040,1047,116),(1105,1117,105),(1178,1285,0),(1366,1384,101),(1490,1499,119)])))))
    (.splitD 1184 (.splitM 17820 (.splitD 1136 (.done 1570 696 [(844,850,115),(886,1206,0),(1276,1292,102),(1382,1391,117)])
    (.done 1570 696 [(719,720,152),(886,892,116),(933,1292,0),(1378,1391,108)]))
    (.splitD 1136 (.done 1572 673 [(695,696,152),(848,1212,0),(1283,1298,103),(1390,1392,152)])
    (.done 1572 699 [(891,897,116),(937,1298,0),(1386,1398,110)])))
    (.splitM 17820 (.splitD 1232 (.done 1570 724 [(933,939,117),(984,1292,0),(1374,1391,102)])
    (.splitM 17773 (.done 1570 722 [(747,752,116),(984,989,123),(1042,1050,113),(1107,1120,103),(1181,1200,96),(1266,1288,94),(1370,1387,102),(1495,1503,121)])
    (.done 1571 724 [(749,754,116),(987,991,128),(1045,1053,113),(1110,1292,0),(1374,1391,102),(1499,1507,121)])))
    (.splitD 1232 (.done 1572 727 [(937,944,114),(990,1298,0),(1382,1398,104)])
    (.splitM 17867 (.done 1572 725 [(751,756,116),(990,994,128),(1048,1056,113),(1113,1295,0),(1378,1395,102),(1503,1511,121)])
    (.done 1573 727 [(753,758,116),(992,997,123),(1051,1059,113),(1116,1298,0),(1382,1398,104),(1507,1515,122)])))))))
    (.splitD 1088 (.splitM 18101 (.splitD 992 (.done 1574 1224 [])
    (.splitM 18007 (.done 1574 653 [(746,1218,0),(1294,1305,111)])
    (.done 1576 656 [(750,1224,0),(1301,1312,111)])))
    (.splitD 992 (.done 1577 1237 [])
    (.splitM 18194 (.done 1577 659 [(754,1230,0),(1308,1318,113)])
    (.done 1579 663 [(758,1237,0),(1315,1325,113)]))))
    (.splitM 18101 (.splitD 1184 (.splitM 18007 (.splitD 1136 (.done 1574 677 [(853,859,115),(895,1218,0),(1290,1305,104)])
    (.done 1574 703 [(895,902,113),(942,1305,0),(1394,1405,112)]))
    (.splitD 1136 (.done 1576 680 [(857,1224,0),(1297,1312,104)])
    (.done 1576 707 [(900,907,113),(947,1312,0),(1401,1413,111)])))
    (.splitM 18007 (.splitD 1232 (.done 1574 731 [(942,949,114),(995,1305,0),(1390,1405,105)])
    (.splitM 17960 (.done 1574 729 [(756,759,128),(995,1000,123),(1053,1062,111),(1119,1302,0),(1386,1402,104),(1512,1518,128)])
    (.done 1575 731 [(758,761,128),(997,1002,123),(1056,1065,111),(1122,1305,0),(1390,1405,105),(1516,1522,128)])))
    (.splitD 1232 (.done 1576 735 [(947,955,111),(1000,1312,0),(1397,1413,104)])
    (.splitM 18054 (.done 1576 733 [(760,763,128),(1000,1005,123),(1059,1068,111),(1125,1308,0),(1393,1409,104),(1520,1526,128)])
    (.done 1577 735 [(762,765,128),(1003,1008,123),(1062,1071,111),(1128,1312,0),(1397,1413,104),(1524,1530,128)])))))
    (.splitD 1184 (.splitM 18194 (.splitD 1136 (.done 1577 684 [(861,1230,0),(1305,1318,107)])
    (.done 1577 710 [(905,912,113),(952,1318,0),(1409,1420,113)]))
    (.splitD 1136 (.done 1579 687 [(866,1237,0),(1312,1325,107)])
    (.done 1579 714 [(909,1325,0),(1417,1427,115)])))
    (.splitM 18194 (.splitD 1232 (.done 1577 738 [(952,960,111),(1005,1318,0),(1405,1420,106)])
    (.splitM 18147 (.done 1577 737 [(764,767,128),(1005,1011,119),(1064,1074,108),(1131,1315,0),(1401,1416,105),(1529,1534,133)])
    (.done 1578 738 [(766,768,138),(1008,1013,123),(1067,1077,109),(1134,1318,0),(1405,1420,106),(1533,1536,144)])))
    (.done 1579 742 [(957,965,111),(1010,1325,0),(1409,1427,101)]))))))
  decide +kernel
private lemma s17540_18288_512_1280 : BadBox 17540 18288 512 1280 := divideD s17540_18288_512_896 s17540_18288_896_1280
private lemma s16792_18288_512_1280 : BadBox 16792 18288 512 1280 := divideM s16792_17540_512_1280 s17540_18288_512_1280
private lemma s15296_18288_512_1280 : BadBox 15296 18288 512 1280 := divideM s15296_16792_512_1280 s16792_18288_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s18288_19036_512_1280 : BadBox 18288 19036 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 896 (.done 1581 1135 [])
    (.splitM 18662 (.splitD 1088 (.splitM 18475 (.splitD 992 (.done 1581 1171 [(1235,1248,106)])
    (.splitM 18381 (.done 1581 666 [(762,1243,0),(1323,1332,116)])
    (.done 1583 669 [(736,740,121),(765,1171,0),(1235,1249,104),(1330,1338,119)])))
    (.splitD 992 (.done 1585 1183 [])
    (.splitM 18568 (.done 1585 672 [(739,743,121),(769,1177,0),(1241,1255,104),(1337,1344,122)])
    (.done 1587 653 [(742,1183,0),(1248,1262,104)]))))
    (.splitM 18475 (.splitD 1184 (.splitM 18381 (.splitD 1136 (.done 1581 691 [(832,836,124),(870,1243,0),(1319,1332,107)])
    (.done 1581 717 [(914,1332,0),(1425,1434,118)]))
    (.splitD 1136 (.done 1583 694 [(835,841,115),(875,1249,0),(1326,1338,109)])
    (.done 1583 694 [(716,720,120),(919,1249,0),(1322,1338,103),(1433,1440,123)])))
    (.splitM 18381 (.done 1581 746 [(962,970,111),(1016,1332,0),(1417,1434,103)])
    (.done 1583 750 [(967,975,111),(1021,1338,0),(1425,1441,104)])))
    (.splitD 1184 (.done 1585 701 [(839,1352,0)])
    (.splitM 18568 (.splitD 1232 (.done 1585 724 [(928,929,158),(972,980,111),(1026,1345,0),(1436,1448,111)])
    (.done 1585 753 [(976,978,143),(1026,1035,110),(1086,1345,0),(1432,1448,104)]))
    (.splitD 1232 (.done 1587 728 [(928,934,117),(977,1352,0),(1444,1456,111)])
    (.done 1587 757 [(977,983,118),(1031,1041,108),(1092,1352,0),(1440,1456,105)]))))))
    (.splitD 1088 (.done 1589 1287 [])
    (.splitM 18849 (.splitD 1184 (.splitM 18755 (.done 1589 705 [(848,854,115),(888,1268,0),(1344,1358,106)])
    (.done 1590 708 [(852,858,115),(893,1274,0),(1351,1365,106)]))
    (.splitM 18755 (.splitD 1232 (.done 1589 732 [(933,939,117),(982,1358,0),(1452,1463,113)])
    (.done 1589 761 [(982,988,118),(1036,1046,108),(1097,1358,0),(1448,1463,106)]))
    (.splitD 1232 (.splitM 18802 (.done 1590 706 [(730,733,127),(937,941,127),(987,993,118),(1041,1271,0),(1347,1362,105),(1460,1466,127)])
    (.done 1591 708 [(732,735,127),(940,944,127),(989,996,115),(1044,1274,0),(1351,1365,106),(1464,1470,127)]))
    (.done 1590 765 [(987,993,118),(1041,1365,0),(1456,1470,108)]))))
    (.splitD 1184 (.splitM 18942 (.done 1592 712 [(856,1280,0),(1358,1372,106)])
    (.done 1594 715 [(861,867,115),(902,1287,0),(1366,1378,110)]))
    (.splitM 18942 (.splitD 1232 (.done 1592 739 [(942,949,114),(992,1001,109),(1047,1280,0),(1355,1372,102),(1468,1477,118)])
    (.done 1592 768 [(992,999,115),(1047,1057,108),(1108,1372,0),(1464,1477,110)]))
    (.splitD 1232 (.done 1594 742 [(947,954,114),(996,1287,0),(1362,1378,103),(1475,1484,118)])
    (.done 1594 742 [(767,768,154),(996,1004,112),(1052,1378,0),(1471,1484,110)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s19036_19784_512_1280 : BadBox 19036 19784 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 896 (.done 1596 1152 [])
    (.splitM 19410 (.splitD 1088 (.splitM 19223 (.done 1596 1299 [])
    (.splitD 992 (.done 1599 1230 [])
    (.done 1599 656 [(671,672,151),(739,1312,0)])))
    (.splitM 19223 (.splitD 1184 (.splitM 19129 (.done 1596 693 [(714,718,120),(865,1293,0),(1373,1385,110)])
    (.splitD 1136 (.done 1598 696 [(832,836,124),(869,1218,0),(1285,1299,105),(1384,1392,120)])
    (.done 1598 696 [(717,720,127),(910,1299,0),(1380,1392,110)])))
    (.splitM 19129 (.splitD 1232 (.done 1596 718 [(741,744,128),(951,958,114),(1001,1293,0),(1369,1385,103),(1483,1488,132)])
    (.done 1596 746 [(1001,1009,112),(1057,1385,0),(1479,1492,110)]))
    (.splitD 1232 (.done 1598 722 [(956,963,114),(1006,1299,0),(1376,1392,104)])
    (.done 1598 750 [(1006,1014,112),(1062,1392,0),(1487,1499,112)]))))
    (.splitD 1184 (.splitM 19316 (.splitD 1136 (.done 1599 675 [(695,696,152),(835,1224,0),(1291,1305,105),(1391,1392,168)])
    (.done 1599 699 [(915,922,113),(961,1305,0),(1387,1398,112)]))
    (.splitD 1136 (.done 1601 679 [(839,845,115),(878,1230,0),(1298,1312,105)])
    (.done 1601 703 [(880,883,132),(919,1312,0),(1394,1405,112)])))
    (.splitM 19316 (.splitD 1232 (.done 1599 725 [(961,968,114),(1011,1305,0),(1383,1398,105)])
    (.done 1599 753 [(1011,1019,112),(1067,1398,0),(1495,1506,114)]))
    (.splitD 1232 (.done 1601 729 [(965,973,111),(1016,1312,0),(1391,1405,107)])
    (.done 1601 757 [(1016,1025,110),(1073,1405,0),(1503,1513,116)]))))))
    (.splitD 1088 (.splitM 19597 (.splitD 992 (.done 1603 1241 [])
    (.splitM 19503 (.done 1603 659 [(746,1235,0),(1308,1318,113)])
    (.done 1605 662 [(750,1241,0),(1315,1324,116)])))
    (.splitD 992 (.done 1606 1179 [(1240,1248,117)])
    (.splitM 19690 (.done 1606 665 [(753,1247,0),(1322,1330,119)])
    (.done 1608 668 [(757,1179,0),(1240,1253,106),(1328,1336,119)]))))
    (.splitM 19597 (.splitD 1184 (.splitM 19503 (.splitD 1136 (.done 1603 682 [(843,849,115),(882,1235,0),(1305,1318,107)])
    (.done 1603 706 [(882,887,120),(924,1318,0),(1402,1412,115)]))
    (.splitD 1136 (.done 1605 685 [(847,853,115),(886,1241,0),(1311,1324,107)])
    (.done 1605 710 [(886,892,116),(928,1324,0),(1409,1419,115)])))
    (.splitM 19503 (.splitD 1232 (.done 1603 732 [(928,929,158),(970,978,111),(1021,1318,0),(1398,1412,107)])
    (.done 1603 760 [(1021,1030,110),(1078,1412,0),(1510,1520,116)]))
    (.splitD 1232 (.done 1605 736 [(928,934,117),(975,983,112),(1026,1324,0),(1405,1419,107)])
    (.splitM 19550 (.done 1605 734 [(759,762,128),(976,978,143),(1026,1032,119),(1083,1093,109),(1147,1321,0),(1401,1415,107),(1518,1524,128)])
    (.done 1606 736 [(761,764,128),(977,981,128),(1028,1035,116),(1086,1096,109),(1150,1324,0),(1405,1419,107),(1522,1528,128)])))))
    (.splitD 1184 (.splitM 19690 (.splitD 1136 (.done 1606 688 [(852,1247,0),(1318,1330,109)])
    (.done 1606 713 [(890,896,116),(933,1247,0),(1315,1330,104),(1416,1425,117)]))
    (.splitD 1136 (.done 1608 692 [(856,862,115),(895,1253,0),(1325,1336,111)])
    (.done 1608 716 [(895,901,116),(937,1253,0),(1321,1336,104),(1423,1432,118)])))
    (.splitM 19690 (.splitD 1232 (.done 1606 739 [(933,939,117),(979,1330,0),(1412,1425,109)])
    (.splitM 19643 (.done 1606 737 [(763,766,128),(979,983,128),(1031,1038,116),(1088,1327,0),(1409,1422,109),(1526,1531,133)])
    (.done 1607 739 [(765,768,128),(982,985,134),(1033,1040,116),(1091,1101,109),(1155,1330,0),(1412,1425,109),(1530,1535,133)])))
    (.splitD 1232 (.done 1608 743 [(937,943,117),(984,1336,0),(1419,1432,109)])
    (.done 1608 743 [(767,768,154),(984,990,118),(1036,1045,110),(1093,1336,0),(1416,1432,104),(1534,1536,154)]))))))))
  decide +kernel
private lemma s18288_19784_512_1280 : BadBox 18288 19784 512 1280 := divideM s18288_19036_512_1280 s19036_19784_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s19784_20532_512_1280 : BadBox 19784 20532 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 896 (.done 1610 1152 [])
    (.splitM 20158 (.splitD 1088 (.splitM 19971 (.splitD 992 (.done 1610 1190 [])
    (.splitM 19877 (.done 1610 672 [(736,737,153),(760,1185,0),(1246,1259,106),(1335,1343,119)])
    (.done 1612 653 [(671,672,151),(736,740,121),(764,1190,0),(1252,1265,106),(1342,1344,151)])))
    (.done 1613 1276 []))
    (.splitM 19971 (.splitD 1184 (.splitM 19877 (.splitD 1136 (.done 1610 695 [(860,866,115),(899,1259,0),(1332,1343,111)])
    (.done 1610 720 [(899,905,116),(942,1259,0),(1328,1343,104),(1430,1439,118)]))
    (.done 1612 698 [(718,720,136),(832,833,156),(864,870,115),(903,1265,0),(1335,1349,106),(1437,1440,143)]))
    (.splitM 19877 (.done 1610 746 [(942,948,117),(989,1343,0),(1423,1439,104)])
    (.splitD 1232 (.done 1612 723 [(946,953,114),(993,1349,0),(1434,1445,113)])
    (.done 1612 750 [(993,1000,115),(1046,1349,0),(1430,1445,106)]))))
    (.splitD 1184 (.done 1613 704 [(832,1361,0)])
    (.splitM 20064 (.splitD 1232 (.done 1613 726 [(951,957,118),(998,1355,0),(1441,1452,113)])
    (.done 1613 753 [(998,1005,115),(1051,1355,0),(1437,1452,106)]))
    (.splitD 1232 (.done 1615 730 [(955,962,114),(1003,1361,0),(1448,1459,113)])
    (.done 1615 757 [(1003,1010,115),(1056,1361,0),(1444,1459,106)]))))))
    (.splitD 1088 (.done 1617 1300 [])
    (.splitM 20345 (.splitD 1184 (.splitM 20251 (.done 1617 708 [(839,1282,0),(1355,1368,108)])
    (.done 1618 711 [(843,1288,0),(1361,1374,108)]))
    (.splitM 20251 (.splitD 1232 (.done 1617 733 [(959,1368,0),(1455,1465,116)])
    (.done 1617 760 [(1007,1015,112),(1060,1368,0),(1452,1465,110)]))
    (.splitD 1232 (.done 1618 736 [(964,971,114),(1012,1288,0),(1358,1374,103),(1463,1472,118)])
    (.done 1618 763 [(1012,1020,112),(1065,1374,0),(1459,1472,110)]))))
    (.splitD 1184 (.splitM 20438 (.done 1620 714 [(847,1294,0),(1368,1380,110)])
    (.done 1622 717 [(851,1300,0),(1375,1386,112)]))
    (.splitM 20438 (.splitD 1232 (.done 1620 740 [(928,930,142),(968,1294,0),(1365,1380,105),(1470,1479,118)])
    (.done 1620 767 [(1017,1025,113),(1070,1380,0),(1466,1479,110)]))
    (.splitD 1232 (.done 1622 743 [(929,934,121),(973,1300,0),(1371,1386,105),(1477,1485,121)])
    (.done 1622 743 [(766,768,138),(976,978,143),(1021,1386,0),(1473,1485,112)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s20532_21280_512_1280 : BadBox 20532 21280 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 896 (.done 1623 1134 [])
    (.splitM 20906 (.splitD 1088 (.splitM 20719 (.done 1623 1311 [])
    (.done 1627 1323 []))
    (.splitM 20719 (.splitD 1184 (.splitM 20625 (.done 1623 720 [(855,1306,0),(1382,1393,112)])
    (.done 1625 700 [(859,1311,0),(1388,1399,112)]))
    (.splitM 20625 (.splitD 1232 (.done 1623 721 [(742,744,137),(933,938,121),(977,1306,0),(1378,1393,105),(1484,1488,137)])
    (.done 1623 746 [(977,983,118),(1026,1393,0),(1480,1492,112)]))
    (.splitD 1232 (.done 1625 724 [(937,943,117),(982,1311,0),(1385,1399,107)])
    (.done 1625 750 [(982,988,118),(1031,1399,0),(1488,1499,114)]))))
    (.splitD 1184 (.splitM 20812 (.done 1627 703 [(832,833,156),(863,1317,0),(1395,1405,115)])
    (.done 1628 706 [(832,837,119),(867,1323,0),(1402,1411,117)]))
    (.splitM 20812 (.splitD 1232 (.done 1627 727 [(941,947,117),(986,1317,0),(1391,1405,107)])
    (.done 1627 753 [(986,992,118),(1035,1405,0),(1495,1505,116)]))
    (.splitD 1232 (.done 1628 730 [(946,952,117),(991,1323,0),(1398,1411,109)])
    (.done 1628 756 [(991,997,119),(1040,1323,0),(1395,1411,104),(1502,1512,116)]))))))
    (.splitD 1088 (.splitM 21093 (.splitD 992 (.done 1630 1187 [(1244,1248,133)])
    (.done 1630 668 [(746,1256,0),(1321,1335,106)]))
    (.splitD 992 (.done 1633 1197 [])
    (.done 1633 672 [(753,1267,0),(1333,1344,111)])))
    (.splitM 21093 (.splitD 1184 (.splitM 20999 (.splitD 1136 (.done 1630 686 [(836,841,119),(871,1251,0),(1318,1329,111)])
    (.done 1630 709 [(908,1329,0),(1408,1417,117)]))
    (.splitD 1136 (.done 1632 689 [(839,1256,0),(1324,1335,111)])
    (.done 1632 712 [(913,919,117),(954,1256,0),(1321,1335,106),(1415,1424,117)])))
    (.splitM 20999 (.splitD 1232 (.done 1630 733 [(950,956,118),(995,1329,0),(1405,1417,111)])
    (.done 1630 760 [(995,1002,115),(1045,1329,0),(1401,1417,104),(1509,1519,116)]))
    (.splitD 1232 (.done 1632 737 [(954,961,114),(999,1335,0),(1411,1424,109)])
    (.done 1632 763 [(999,1006,115),(1049,1335,0),(1408,1424,104),(1516,1525,119)]))))
    (.splitD 1184 (.splitM 21186 (.splitD 1136 (.done 1633 692 [(843,1262,0),(1330,1341,111)])
    (.done 1633 715 [(880,883,132),(917,923,117),(958,1262,0),(1327,1341,106),(1422,1430,120)]))
    (.splitD 1136 (.done 1635 695 [(847,852,119),(882,1267,0),(1336,1346,114)])
    (.done 1635 718 [(882,887,120),(921,1267,0),(1333,1346,108),(1428,1436,120)])))
    (.splitM 21186 (.splitD 1232 (.done 1633 740 [(958,965,114),(1004,1341,0),(1418,1430,111)])
    (.done 1633 740 [(762,766,122),(1004,1011,115),(1054,1341,0),(1415,1430,106),(1524,1532,122)]))
    (.splitD 1232 (.done 1635 718 [(739,743,121),(963,970,114),(1008,1346,0),(1425,1436,113)])
    (.done 1635 743 [(765,768,128),(1008,1016,112),(1059,1346,0),(1421,1436,106),(1531,1536,133)]))))))))
  decide +kernel
private lemma s19784_21280_512_1280 : BadBox 19784 21280 512 1280 := divideM s19784_20532_512_1280 s20532_21280_512_1280
private lemma s18288_21280_512_1280 : BadBox 18288 21280 512 1280 := divideM s18288_19784_512_1280 s19784_21280_512_1280
private lemma s15296_21280_512_1280 : BadBox 15296 21280 512 1280 := divideM s15296_18288_512_1280 s18288_21280_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s21280_22028_512_1280 : BadBox 21280 22028 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 896 (.done 1636 1152 [])
    (.splitM 21654 (.splitD 1088 (.done 1636 1289 [])
    (.splitM 21467 (.splitD 1184 (.splitM 21373 (.done 1636 698 [(717,720,127),(851,856,119),(886,1273,0),(1339,1352,108),(1435,1440,131)])
    (.done 1638 701 [(854,1278,0),(1345,1358,108)]))
    (.splitM 21373 (.done 1636 746 [(928,930,142),(967,974,114),(1013,1352,0),(1428,1442,107)])
    (.done 1638 750 [(929,934,121),(971,1358,0),(1435,1449,108)])))
    (.splitD 1184 (.done 1640 707 [(832,833,156),(858,1370,0)])
    (.splitM 21560 (.splitD 1232 (.done 1640 728 [(933,938,121),(975,1364,0),(1445,1455,115)])
    (.done 1640 753 [(976,981,122),(1022,1030,113),(1073,1364,0),(1441,1455,108)]))
    (.splitD 1232 (.done 1641 731 [(937,943,117),(980,987,115),(1026,1370,0),(1452,1461,118)])
    (.done 1641 756 [(980,985,122),(1026,1034,113),(1078,1370,0),(1448,1461,109)]))))))
    (.splitD 1088 (.done 1643 1311 [])
    (.splitM 21841 (.splitD 1184 (.splitM 21747 (.done 1643 710 [(832,837,119),(866,1295,0),(1364,1376,110)])
    (.done 1644 713 [(836,841,119),(869,1300,0),(1370,1382,110)]))
    (.splitM 21747 (.splitD 1232 (.done 1643 734 [(941,947,117),(984,1376,0),(1458,1467,118)])
    (.done 1643 759 [(984,990,118),(1031,1039,113),(1082,1376,0),(1455,1467,111)]))
    (.splitD 1232 (.done 1644 737 [(945,951,117),(988,1300,0),(1367,1382,105),(1465,1474,118)])
    (.done 1644 737 [(758,762,122),(988,994,118),(1035,1382,0),(1461,1474,110)]))))
    (.splitD 1184 (.splitM 21934 (.done 1646 716 [(840,845,119),(873,1306,0),(1377,1387,114)])
    (.done 1648 719 [(843,848,119),(877,1311,0),(1383,1393,114)]))
    (.splitM 21934 (.splitD 1232 (.done 1646 740 [(949,955,118),(992,1306,0),(1373,1387,107),(1472,1480,121)])
    (.done 1646 766 [(992,998,119),(1040,1048,113),(1092,1387,0),(1468,1480,112)]))
    (.splitD 1232 (.done 1648 743 [(953,1311,0),(1380,1393,108),(1478,1486,121)])
    (.done 1648 743 [(764,768,122),(997,1003,119),(1044,1393,0),(1475,1486,114)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s22028_22776_512_1280 : BadBox 22028 22776 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitD 896 (.done 1649 1152 [])
    (.splitM 22402 (.splitD 1088 (.done 1649 1333 [])
    (.splitM 22215 (.splitD 1184 (.splitM 22121 (.done 1649 700 [(718,720,136),(847,852,119),(881,1317,0),(1389,1399,115)])
    (.done 1651 703 [(850,1322,0),(1395,1405,115)]))
    (.splitM 22121 (.done 1649 746 [(957,1399,0),(1482,1492,116)])
    (.splitD 1232 (.done 1651 725 [(961,1322,0),(1392,1405,109)])
    (.done 1651 750 [(1005,1012,115),(1053,1405,0),(1488,1499,114)]))))
    (.splitD 1184 (.splitM 22308 (.done 1652 706 [(854,1328,0),(1402,1411,117)])
    (.done 1654 709 [(858,863,119),(892,1259,0),(1320,1333,107),(1408,1417,117)]))
    (.splitM 22308 (.splitD 1232 (.done 1652 728 [(928,930,142),(965,1328,0),(1398,1411,109)])
    (.done 1652 753 [(1009,1016,115),(1057,1411,0),(1495,1505,116)]))
    (.splitD 1232 (.done 1654 731 [(929,934,121),(969,1333,0),(1405,1417,111)])
    (.done 1654 756 [(1014,1021,116),(1062,1417,0),(1502,1511,119)]))))))
    (.splitD 1088 (.splitM 22589 (.done 1655 1270 [(1332,1344,109)])
    (.done 1658 1280 [(1343,1344,167)]))
    (.splitM 22589 (.splitD 1184 (.splitM 22495 (.done 1655 711 [(832,834,140),(861,1264,0),(1326,1339,107),(1414,1422,120)])
    (.done 1657 714 [(833,837,124),(865,1270,0),(1331,1344,108),(1420,1428,120)]))
    (.splitM 22495 (.splitD 1232 (.done 1655 734 [(933,938,121),(974,1339,0),(1411,1422,113)])
    (.done 1655 759 [(976,979,134),(1018,1025,116),(1066,1339,0),(1408,1422,107),(1508,1517,119)]))
    (.splitD 1232 (.done 1657 737 [(937,942,121),(978,1344,0),(1417,1428,113)])
    (.done 1657 762 [(978,983,122),(1022,1344,0),(1414,1428,107),(1515,1523,122)]))))
    (.splitD 1184 (.splitM 22682 (.splitD 1136 (.done 1658 696 [(836,1275,0),(1340,1350,114)])
    (.done 1658 717 [(903,1275,0),(1337,1350,108),(1427,1434,123)]))
    (.done 1660 720 [(840,844,124),(872,1280,0),(1343,1355,110),(1433,1440,123)]))
    (.splitM 22682 (.splitD 1232 (.done 1658 740 [(941,946,122),(982,1350,0),(1423,1434,113)])
    (.done 1658 740 [(761,765,122),(982,987,122),(1026,1350,0),(1420,1434,107),(1522,1530,122)]))
    (.splitD 1232 (.done 1660 743 [(945,950,122),(986,1355,0),(1430,1440,115)])
    (.done 1660 743 [(764,768,122),(986,991,123),(1031,1355,0),(1426,1440,107),(1528,1536,122)]))))))))
  decide +kernel
private lemma s21280_22776_512_1280 : BadBox 21280 22776 512 1280 := divideM s21280_22028_512_1280 s22028_22776_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s22776_24272_512_1280 : BadBox 22776 24272 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 23524 (.splitD 896 (.done 1661 1133 [(1151,1152,163)])
    (.splitM 23150 (.splitD 1088 (.done 1661 1301 [])
    (.splitM 22963 (.splitD 1184 (.done 1661 704 [(719,720,152),(843,1366,0),(1439,1440,168)])
    (.splitM 22869 (.done 1661 746 [(767,768,154),(949,954,122),(990,1361,0),(1433,1446,109),(1535,1536,170)])
    (.done 1663 749 [(952,1366,0),(1439,1452,109)])))
    (.splitD 1184 (.done 1664 710 [(850,1377,0)])
    (.done 1664 756 [(956,1463,0)]))))
    (.splitD 1088 (.done 1667 1322 [])
    (.splitM 23337 (.splitD 1184 (.done 1667 715 [(832,834,140),(857,1388,0)])
    (.splitM 23243 (.done 1667 759 [(928,930,142),(964,1383,0),(1458,1469,113)])
    (.splitD 1232 (.done 1669 738 [(929,934,121),(968,1311,0),(1375,1388,108),(1467,1475,121)])
    (.done 1669 762 [(1010,1017,115),(1056,1388,0),(1464,1475,114)]))))
    (.splitD 1184 (.splitM 23430 (.done 1670 718 [(833,837,124),(864,1316,0),(1384,1394,114)])
    (.done 1672 700 [(717,720,127),(836,1322,0),(1390,1399,117)]))
    (.splitM 23430 (.splitD 1232 (.done 1670 741 [(933,938,121),(972,1316,0),(1381,1394,108),(1473,1481,121)])
    (.done 1670 765 [(976,977,159),(1014,1021,116),(1060,1394,0),(1470,1481,114)]))
    (.splitD 1232 (.done 1672 744 [(937,942,121),(976,1322,0),(1387,1399,110),(1479,1487,121)])
    (.done 1672 768 [(976,981,122),(1018,1025,116),(1065,1399,0),(1476,1487,114)]))))))))
    (.splitD 896 (.done 1673 1152 [])
    (.splitM 23898 (.splitD 1088 (.done 1673 1342 [])
    (.splitM 23711 (.splitD 1184 (.done 1673 705 [(840,1332,0),(1396,1410,107)])
    (.splitM 23617 (.splitD 1232 (.done 1673 724 [(743,744,153),(940,946,117),(980,1327,0),(1393,1405,110),(1486,1488,153)])
    (.done 1673 747 [(767,768,154),(980,985,122),(1022,1405,0),(1482,1493,114)]))
    (.done 1675 749 [(944,950,117),(984,1332,0),(1396,1410,107),(1489,1498,119)])))
    (.splitD 1184 (.splitM 23804 (.done 1676 708 [(846,1267,0),(1325,1337,109),(1407,1416,117)])
    (.done 1677 711 [(850,1272,0),(1330,1342,109),(1413,1421,120)]))
    (.splitM 23804 (.splitD 1232 (.done 1676 730 [(948,1337,0),(1404,1416,111)])
    (.done 1676 752 [(987,993,118),(1030,1416,0),(1495,1504,119)]))
    (.splitD 1232 (.done 1677 732 [(952,1342,0),(1410,1421,113)])
    (.done 1677 755 [(991,997,119),(1034,1342,0),(1407,1421,107),(1501,1510,119)]))))))
    (.splitD 1088 (.done 1679 1291 [(1341,1344,141)])
    (.splitM 24085 (.splitD 1184 (.splitM 23991 (.done 1679 714 [(853,1277,0),(1336,1348,109),(1419,1427,120)])
    (.done 1680 716 [(856,1282,0),(1341,1353,110),(1425,1432,123)]))
    (.splitM 23991 (.splitD 1232 (.done 1679 735 [(955,961,118),(995,1348,0),(1416,1427,113)])
    (.done 1679 758 [(995,1001,119),(1039,1348,0),(1413,1427,107),(1507,1516,119)]))
    (.splitD 1232 (.done 1680 738 [(959,965,118),(999,1353,0),(1422,1432,115)])
    (.done 1680 761 [(999,1005,119),(1043,1353,0),(1419,1432,109),(1514,1522,122)]))))
    (.splitD 1184 (.splitM 24178 (.done 1682 719 [(832,834,140),(860,1286,0),(1347,1358,112),(1431,1438,123)])
    (.done 1683 701 [(718,720,136),(833,1291,0),(1352,1363,112),(1437,1440,143)]))
    (.splitM 24178 (.splitD 1232 (.done 1682 741 [(928,930,142),(963,969,118),(1003,1358,0),(1428,1438,115)])
    (.done 1682 764 [(1003,1009,119),(1047,1358,0),(1425,1438,109),(1520,1528,122)]))
    (.splitD 1232 (.done 1683 744 [(929,934,121),(967,973,118),(1007,1363,0),(1434,1443,118)])
    (.done 1683 767 [(1007,1013,119),(1051,1363,0),(1431,1443,111),(1526,1533,125)])))))))))
  decide +kernel
private lemma s21280_24272_512_1280 : BadBox 21280 24272 512 1280 := divideM s21280_22776_512_1280 s22776_24272_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s24272_25768_512_1280 : BadBox 24272 25768 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 25020 (.splitD 896 (.done 1685 1149 [])
    (.splitM 24646 (.splitD 1088 (.done 1685 1311 [])
    (.splitM 24459 (.splitD 1184 (.done 1685 707 [(836,1374,0)])
    (.splitM 24365 (.splitD 1232 (.done 1685 725 [(743,744,153),(933,938,121),(970,1368,0),(1440,1449,118)])
    (.done 1685 747 [(766,768,138),(1011,1017,119),(1055,1368,0),(1437,1449,111),(1532,1536,138)]))
    (.done 1686 749 [(937,942,121),(974,1374,0),(1442,1454,111)])))
    (.splitD 1184 (.done 1687 712 [(843,1384,0)])
    (.done 1687 755 [(940,1465,0)]))))
    (.splitD 1088 (.done 1690 1331 [])
    (.splitM 24833 (.splitD 1184 (.done 1690 717 [(849,1394,0)])
    (.splitM 24739 (.done 1690 758 [(947,1389,0),(1460,1471,114)])
    (.done 1691 761 [(951,1394,0),(1466,1476,116)])))
    (.splitD 1184 (.done 1693 720 [(832,835,130),(856,1405,0)])
    (.splitM 24926 (.done 1693 764 [(955,960,122),(993,1399,0),(1472,1482,116)])
    (.done 1694 766 [(958,1405,0),(1477,1487,116)])))))))
    (.splitD 896 (.done 1696 1152 [])
    (.splitM 25394 (.splitD 1088 (.done 1696 1344 [])
    (.splitM 25207 (.splitD 1184 (.done 1696 708 [(834,1341,0),(1402,1415,109)])
    (.splitM 25113 (.splitD 1232 (.done 1696 725 [(743,744,153),(928,931,133),(962,1336,0),(1399,1410,113),(1486,1488,153)])
    (.done 1696 747 [(765,768,128),(1000,1006,119),(1042,1410,0),(1483,1493,116)]))
    (.done 1697 749 [(930,934,126),(965,1415,0),(1489,1498,119)])))
    (.splitD 1184 (.done 1698 713 [(840,1350,0),(1413,1425,111)])
    (.splitM 25300 (.splitD 1232 (.done 1698 731 [(933,938,121),(969,1346,0),(1410,1420,115)])
    (.done 1698 752 [(1008,1014,119),(1050,1346,0),(1407,1420,109),(1495,1504,119)]))
    (.done 1700 755 [(937,941,127),(973,1350,0),(1412,1425,109),(1501,1509,121)])))))
    (.splitD 1088 (.done 1701 1302 [])
    (.splitM 25581 (.splitD 1184 (.splitM 25487 (.done 1701 716 [(846,1288,0),(1345,1355,114),(1424,1431,123)])
    (.done 1702 718 [(849,1292,0),(1350,1360,114),(1429,1436,123)]))
    (.splitM 25487 (.splitD 1232 (.done 1701 736 [(940,945,121),(976,1355,0),(1421,1431,115)])
    (.done 1701 758 [(976,981,122),(1015,1355,0),(1418,1431,109),(1507,1515,122)]))
    (.splitD 1232 (.done 1702 739 [(943,1360,0),(1426,1436,115)])
    (.done 1702 760 [(980,985,122),(1019,1360,0),(1423,1436,109),(1512,1520,122)]))))
    (.splitD 1184 (.done 1704 720 [(852,1370,0),(1435,1440,131)])
    (.splitM 25674 (.splitD 1232 (.done 1704 741 [(947,952,122),(983,1365,0),(1432,1441,118)])
    (.done 1704 763 [(983,988,123),(1023,1365,0),(1429,1441,111),(1518,1526,122)]))
    (.splitD 1232 (.done 1705 744 [(950,1370,0),(1437,1446,118)])
    (.done 1705 766 [(987,992,123),(1026,1370,0),(1434,1446,111),(1524,1531,125)])))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s25768_27264_512_1280 : BadBox 25768 27264 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 26516 (.splitD 896 (.done 1706 1152 [])
    (.splitM 26142 (.splitD 1088 (.done 1706 1320 [])
    (.splitM 25955 (.splitD 1184 (.done 1706 709 [(832,1380,0)])
    (.splitM 25861 (.done 1706 747 [(765,768,128),(954,959,122),(991,1375,0),(1440,1451,113),(1530,1536,128)])
    (.done 1708 749 [(957,1380,0),(1445,1457,111)])))
    (.splitD 1184 (.done 1709 714 [(837,1390,0)])
    (.done 1709 755 [(928,1467,0)]))))
    (.splitD 1088 (.done 1712 1339 [])
    (.splitM 26329 (.splitD 1184 (.done 1712 719 [(843,1400,0)])
    (.splitM 26235 (.done 1712 757 [(933,938,121),(968,1395,0),(1462,1472,116)])
    (.done 1713 760 [(936,941,121),(971,1400,0),(1467,1477,116)])))
    (.splitD 1184 (.done 1714 705 [(718,720,136),(849,1410,0)])
    (.splitM 26422 (.done 1714 763 [(940,945,121),(975,1405,0),(1473,1483,116)])
    (.done 1716 765 [(943,948,122),(978,1410,0),(1478,1488,116)])))))))
    (.splitD 896 (.done 1717 1147 [])
    (.splitM 26890 (.splitD 1088 (.done 1717 1293 [(1338,1344,125)])
    (.splitM 26703 (.splitD 1184 (.done 1717 710 [(832,835,130),(855,1348,0),(1407,1419,111)])
    (.splitM 26609 (.done 1717 768 [(947,952,122),(982,1344,0),(1402,1414,111),(1484,1493,118)])
    (.done 1718 749 [(767,768,154),(950,955,122),(985,1348,0),(1407,1419,111),(1489,1498,119)])))
    (.splitD 1184 (.done 1719 715 [(834,1358,0),(1417,1429,111)])
    (.splitM 26796 (.done 1719 752 [(953,1353,0),(1412,1424,111),(1495,1503,121)])
    (.done 1721 755 [(957,962,122),(992,1358,0),(1417,1429,111),(1500,1509,119)])))))
    (.splitD 1088 (.done 1722 1311 [])
    (.splitM 27077 (.splitD 1184 (.done 1722 720 [(840,1367,0),(1428,1439,113)])
    (.splitM 26983 (.done 1722 757 [(928,931,133),(960,965,122),(995,1362,0),(1422,1434,111),(1506,1514,122)])
    (.splitD 1232 (.done 1723 739 [(930,934,126),(963,1367,0),(1430,1439,118)])
    (.done 1723 760 [(999,1004,123),(1037,1367,0),(1427,1439,111),(1511,1519,122)]))))
    (.splitD 1184 (.done 1725 706 [(719,720,152),(846,1376,0),(1438,1440,152)])
    (.splitM 27170 (.done 1725 762 [(933,938,121),(967,972,122),(1002,1372,0),(1433,1444,113),(1517,1524,125)])
    (.splitD 1232 (.done 1726 744 [(936,941,121),(970,1311,0),(1365,1376,112),(1441,1449,121)])
    (.done 1726 765 [(1006,1376,0),(1438,1449,113),(1522,1529,125)])))))))))
  decide +kernel
private lemma s24272_27264_512_1280 : BadBox 24272 27264 512 1280 := divideM s24272_25768_512_1280 s25768_27264_512_1280
private lemma s21280_27264_512_1280 : BadBox 21280 27264 512 1280 := divideM s21280_24272_512_1280 s24272_27264_512_1280
private lemma s15296_27264_512_1280 : BadBox 15296 27264 512 1280 := divideM s15296_21280_512_1280 s21280_27264_512_1280
private lemma s3328_27264_512_1280 : BadBox 3328 27264 512 1280 := divideM s3328_15296_512_1280 s15296_27264_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s27264_28760_512_1280 : BadBox 27264 28760 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 28012 (.splitD 896 (.done 1727 1152 [])
    (.splitM 27638 (.splitD 1088 (.done 1727 1329 [])
    (.splitM 27451 (.splitD 1184 (.done 1727 711 [(852,1386,0)])
    (.splitM 27357 (.splitD 1232 (.done 1727 727 [(743,744,153),(940,944,127),(973,1315,0),(1370,1381,112),(1446,1454,121)])
    (.done 1727 768 [(976,978,143),(1009,1381,0),(1443,1454,113),(1528,1535,125)]))
    (.done 1728 749 [(766,768,138),(943,948,122),(977,1386,0),(1448,1459,113),(1533,1536,144)])))
    (.splitD 1184 (.done 1730 716 [(832,1395,0)])
    (.done 1730 754 [(946,1469,0)]))))
    (.splitD 1088 (.done 1732 1344 [])
    (.splitM 27825 (.splitD 1184 (.done 1732 720 [(837,1405,0)])
    (.done 1732 759 [(953,1478,0)]))
    (.splitD 1184 (.done 1734 707 [(843,1414,0)])
    (.splitM 27918 (.done 1734 762 [(928,931,133),(959,964,122),(993,1409,0),(1474,1483,118)])
    (.done 1736 744 [(761,764,128),(930,934,126),(962,1414,0),(1479,1488,118)])))))))
    (.splitD 896 (.done 1737 1152 [])
    (.splitM 28386 (.splitD 1088 (.done 1737 1302 [])
    (.splitM 28199 (.splitD 1184 (.done 1737 712 [(848,1355,0),(1412,1423,113)])
    (.splitM 28105 (.done 1737 767 [(933,1419,0),(1485,1493,121)])
    (.done 1738 749 [(766,768,138),(936,941,121),(969,974,122),(1003,1423,0),(1490,1498,121)])))
    (.splitD 1184 (.done 1739 717 [(832,835,130),(854,1364,0),(1421,1433,111)])
    (.splitM 28292 (.done 1739 752 [(939,1428,0),(1495,1503,121)])
    (.done 1741 754 [(943,947,127),(975,1364,0),(1421,1433,111),(1500,1508,121)])))))
    (.splitD 1088 (.done 1742 1319 [])
    (.splitM 28573 (.splitD 1184 (.done 1742 720 [(834,1373,0),(1431,1440,118)])
    (.splitM 28479 (.done 1742 757 [(946,1369,0),(1426,1437,113),(1505,1513,122)])
    (.done 1743 759 [(949,1373,0),(1431,1442,113),(1511,1518,125)])))
    (.splitD 1184 (.done 1744 708 [(840,1382,0)])
    (.splitM 28666 (.done 1744 762 [(952,1378,0),(1436,1447,113),(1516,1523,125)])
    (.done 1745 764 [(955,1382,0),(1441,1451,115),(1521,1528,125)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s28760_30256_512_1280 : BadBox 28760 30256 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 29508 (.splitD 896 (.done 1747 1145 [])
    (.splitM 29134 (.splitD 1088 (.done 1747 1336 [])
    (.splitM 28947 (.splitD 1184 (.done 1747 713 [(845,1391,0)])
    (.splitM 28853 (.done 1747 767 [(928,931,133),(958,1387,0),(1446,1456,115),(1526,1533,125)])
    (.done 1748 768 [(930,934,126),(961,1391,0),(1451,1461,116),(1531,1536,133)])))
    (.splitD 1184 (.done 1749 717 [(832,833,156),(851,1400,0)])
    (.done 1749 754 [(933,1470,0)]))))
    (.splitD 1088 (.done 1751 1344 [])
    (.splitM 29321 (.splitD 1184 (.done 1751 720 [(832,1409,0)])
    (.done 1751 759 [(939,1479,0)]))
    (.splitD 1184 (.done 1754 709 [(837,1418,0)])
    (.done 1754 764 [(945,1489,0)]))))))
    (.splitD 896 (.done 1756 1152 [])
    (.splitM 29882 (.splitD 1088 (.done 1756 1311 [])
    (.splitM 29695 (.splitD 1184 (.done 1756 714 [(843,1362,0),(1416,1427,113)])
    (.done 1756 768 [(951,1498,0)]))
    (.splitD 1184 (.done 1758 718 [(848,1370,0),(1425,1436,113)])
    (.splitM 29788 (.done 1758 752 [(767,768,154),(928,931,133),(957,1366,0),(1420,1431,113),(1495,1503,121)])
    (.done 1759 754 [(930,934,126),(960,1370,0),(1425,1436,113),(1500,1507,125)])))))
    (.splitD 1088 (.done 1761 1327 [])
    (.splitM 30069 (.splitD 1184 (.done 1761 720 [(832,1379,0),(1434,1440,127)])
    (.splitM 29975 (.done 1761 756 [(933,937,126),(963,1375,0),(1430,1440,115),(1505,1512,125)])
    (.done 1762 759 [(936,1379,0),(1434,1445,113),(1510,1517,125)])))
    (.splitD 1184 (.done 1763 710 [(835,1387,0)])
    (.splitM 30162 (.done 1763 761 [(939,1383,0),(1439,1449,115),(1515,1521,128)])
    (.done 1764 763 [(942,1387,0),(1444,1453,118),(1520,1526,128)]))))))))
  decide +kernel
private lemma s27264_30256_512_1280 : BadBox 27264 30256 512 1280 := divideM s27264_28760_512_1280 s28760_30256_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s30256_33248_512_1280 : BadBox 30256 33248 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 31752 (.splitM 31004 (.splitD 896 (.done 1765 1152 [])
    (.splitM 30630 (.splitD 1088 (.done 1765 1343 [])
    (.splitM 30443 (.splitD 1184 (.done 1765 714 [(840,1396,0)])
    (.splitM 30349 (.done 1765 766 [(945,1392,0),(1448,1458,116),(1525,1531,128)])
    (.done 1766 768 [(948,1396,0),(1453,1462,118),(1529,1535,128)])))
    (.splitD 1184 (.done 1767 719 [(845,1404,0)])
    (.done 1767 754 [(767,768,154),(928,929,158),(951,1471,0),(1534,1536,154)]))))
    (.splitD 1088 (.done 1770 1303 [(1342,1344,151)])
    (.splitM 30817 (.splitD 1184 (.done 1770 720 [(832,833,156),(850,1413,0)])
    (.done 1770 758 [(928,1480,0)]))
    (.splitD 1184 (.done 1772 711 [(832,1360,0),(1411,1421,115)])
    (.done 1772 763 [(933,1489,0)]))))))
    (.splitD 896 (.done 1774 1144 [])
    (.splitM 31378 (.splitD 1088 (.done 1774 1319 [])
    (.splitM 31191 (.splitD 1184 (.done 1774 715 [(837,1368,0),(1420,1430,115)])
    (.done 1774 767 [(939,1498,0)]))
    (.splitD 1184 (.done 1776 719 [(843,1376,0),(1428,1438,115)])
    (.done 1776 754 [(766,768,138),(945,1438,0),(1495,1507,112)]))))
    (.splitD 1088 (.done 1778 1334 [])
    (.splitM 31565 (.splitD 1184 (.done 1778 720 [(848,1384,0),(1437,1440,143)])
    (.done 1778 758 [(928,929,158),(950,1447,0),(1504,1516,112)]))
    (.splitD 1184 (.done 1781 712 [(832,1392,0)])
    (.splitM 31658 (.done 1781 760 [(928,932,126),(956,1388,0),(1442,1451,118),(1514,1520,128)])
    (.done 1782 763 [(931,935,126),(959,1392,0),(1446,1455,118),(1518,1525,125)]))))))))
    (.splitM 32500 (.splitD 896 (.done 1783 1152 [])
    (.splitM 32126 (.splitD 1088 (.done 1783 1344 [])
    (.splitM 31939 (.splitD 1184 (.done 1783 716 [(835,1400,0)])
    (.splitM 31845 (.done 1783 765 [(933,937,126),(962,1396,0),(1451,1460,118),(1523,1529,128)])
    (.done 1784 767 [(936,940,127),(965,1400,0),(1455,1464,118),(1528,1534,128)])))
    (.splitD 1184 (.done 1785 720 [(840,1408,0)])
    (.done 1785 754 [(766,768,138),(939,1472,0),(1532,1536,138)]))))
    (.splitD 1088 (.done 1787 1311 [])
    (.splitM 32313 (.splitD 1184 (.done 1787 709 [(719,720,152),(845,1417,0)])
    (.done 1787 758 [(944,1481,0)]))
    (.splitD 1184 (.done 1789 713 [(832,834,140),(850,1425,0)])
    (.done 1789 762 [(928,929,158),(950,1489,0)]))))))
    (.splitD 896 (.done 1791 1152 [])
    (.splitM 32874 (.splitD 1088 (.done 1791 1326 [])
    (.splitM 32687 (.splitD 1184 (.done 1791 717 [(833,1373,0),(1423,1433,115)])
    (.done 1791 767 [(928,1498,0)]))
    (.splitD 1184 (.done 1793 720 [(838,1381,0),(1431,1440,118)])
    (.done 1793 753 [(766,768,138),(933,1441,0),(1495,1506,114)]))))
    (.splitD 1088 (.done 1796 1341 [])
    (.splitM 33061 (.splitD 1184 (.done 1796 709 [(842,1389,0)])
    (.done 1796 758 [(939,1449,0),(1504,1515,114)]))
    (.splitD 1184 (.done 1798 713 [(847,1396,0)])
    (.done 1798 762 [(944,1457,0),(1513,1523,117)]))))))))
  decide +kernel
private lemma s27264_33248_512_1280 : BadBox 27264 33248 512 1280 := divideM s27264_30256_512_1280 s30256_33248_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s33248_36240_512_1280 : BadBox 33248 36240 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 34744 (.splitM 33996 (.splitD 896 (.done 1800 1142 [])
    (.splitM 33622 (.splitD 1088 (.done 1800 1303 [(1340,1344,135)])
    (.splitM 33435 (.splitD 1184 (.done 1800 717 [(832,1404,0)])
    (.done 1800 766 [(928,929,158),(949,1465,0),(1522,1532,117)]))
    (.splitD 1184 (.done 1802 720 [(835,1412,0)])
    (.done 1802 768 [(928,1473,0),(1531,1536,133)]))))
    (.splitD 1088 (.done 1804 1318 [])
    (.splitM 33809 (.splitD 1184 (.done 1804 710 [(840,1420,0)])
    (.done 1804 757 [(933,1482,0)]))
    (.splitD 1184 (.done 1806 714 [(845,1428,0)])
    (.done 1806 762 [(939,1490,0)]))))))
    (.splitD 896 (.done 1808 1152 [])
    (.splitM 34370 (.splitD 1088 (.done 1808 1332 [])
    (.splitM 34183 (.splitD 1184 (.done 1808 718 [(832,834,140),(849,1378,0),(1426,1435,118)])
    (.done 1808 766 [(944,1498,0)]))
    (.splitD 1184 (.done 1810 720 [(833,1386,0),(1434,1440,127)])
    (.done 1810 768 [(928,929,158),(949,1506,0)]))))
    (.splitD 1088 (.done 1812 1344 [])
    (.splitM 34557 (.splitD 1184 (.done 1812 711 [(838,1393,0)])
    (.done 1812 757 [(928,1451,0),(1504,1514,116)]))
    (.splitD 1184 (.done 1814 715 [(842,1400,0)])
    (.done 1814 761 [(933,1459,0),(1512,1522,116)])))))))
    (.splitM 35492 (.splitD 896 (.done 1816 1152 [])
    (.splitM 35118 (.splitD 1088 (.done 1816 1311 [])
    (.splitM 34931 (.splitD 1184 (.done 1816 719 [(847,1408,0)])
    (.done 1816 765 [(939,1467,0),(1521,1530,119)]))
    (.splitD 1184 (.done 1818 720 [(832,1361,0),(1406,1415,117)])
    (.done 1818 768 [(944,1474,0),(1529,1536,125)]))))
    (.splitD 1088 (.done 1820 1324 [])
    (.splitM 35305 (.splitD 1184 (.done 1820 712 [(836,1423,0)])
    (.done 1820 757 [(928,930,142),(949,1482,0)]))
    (.splitD 1184 (.done 1822 715 [(840,1375,0),(1421,1430,117)])
    (.done 1822 761 [(929,1490,0)]))))))
    (.splitD 896 (.done 1824 1141 [])
    (.splitM 35866 (.splitD 1088 (.done 1824 1338 [])
    (.splitM 35679 (.splitD 1184 (.done 1824 719 [(845,1383,0),(1429,1438,118)])
    (.done 1824 765 [(934,1498,0)]))
    (.splitD 1184 (.done 1826 720 [(832,1390,0),(1437,1440,143)])
    (.done 1826 768 [(938,1506,0)]))))
    (.splitD 1088 (.done 1827 1344 [])
    (.splitM 36053 (.splitD 1184 (.done 1827 712 [(834,1397,0)])
    (.done 1827 757 [(943,1453,0),(1503,1513,116)]))
    (.splitD 1184 (.done 1829 716 [(838,1404,0)])
    (.done 1829 761 [(928,930,142),(948,1460,0),(1511,1521,116)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s36240_39232_512_1280 : BadBox 36240 39232 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 37736 (.splitM 36988 (.splitD 896 (.done 1831 1152 [])
    (.splitM 36614 (.splitD 1088 (.done 1831 1317 [])
    (.splitM 36427 (.splitD 1184 (.done 1831 720 [(842,1411,0)])
    (.done 1831 765 [(929,1468,0),(1520,1529,119)]))
    (.splitD 1184 (.done 1833 710 [(719,720,152),(832,833,156),(847,1419,0)])
    (.done 1833 768 [(934,1475,0),(1528,1536,122)]))))
    (.splitD 1088 (.done 1835 1331 [])
    (.splitM 36801 (.splitD 1184 (.done 1835 713 [(832,1426,0)])
    (.done 1835 757 [(938,1483,0)]))
    (.splitD 1184 (.done 1837 717 [(836,1433,0)])
    (.done 1837 761 [(943,1490,0)]))))))
    (.splitD 896 (.done 1839 1152 [])
    (.splitM 37362 (.splitD 1088 (.done 1839 1344 [])
    (.splitM 37175 (.splitD 1184 (.done 1839 720 [(840,1387,0),(1432,1440,120)])
    (.done 1839 764 [(928,930,142),(948,1498,0)]))
    (.splitD 1184 (.done 1841 710 [(719,720,152),(844,1394,0),(1439,1440,168)])
    (.done 1841 768 [(929,1505,0)]))))
    (.splitD 1088 (.done 1842 1311 [(1343,1344,167)])
    (.splitM 37549 (.splitD 1184 (.done 1842 714 [(832,1401,0)])
    (.done 1842 757 [(767,768,154),(934,1513,0)]))
    (.splitD 1184 (.done 1844 717 [(834,1408,0)])
    (.done 1844 760 [(938,1462,0),(1511,1520,119)])))))))
    (.splitM 38484 (.splitD 896 (.done 1846 1140 [(1151,1152,163)])
    (.splitM 38110 (.splitD 1088 (.done 1846 1323 [])
    (.splitM 37923 (.splitD 1184 (.done 1846 720 [(838,1415,0)])
    (.done 1846 764 [(943,1469,0),(1519,1528,119)]))
    (.splitD 1184 (.done 1848 711 [(842,1371,0),(1413,1421,120)])
    (.done 1848 768 [(928,930,142),(948,1476,0),(1526,1535,119)]))))
    (.splitD 1088 (.done 1850 1336 [])
    (.splitM 38297 (.splitD 1184 (.done 1850 714 [(832,833,156),(846,1377,0),(1420,1428,120)])
    (.done 1850 756 [(767,768,154),(929,1483,0),(1534,1536,154)]))
    (.splitD 1184 (.done 1852 718 [(832,1384,0),(1427,1435,120)])
    (.done 1852 760 [(934,1490,0)]))))))
    (.splitD 896 (.done 1853 1152 [])
    (.splitM 38858 (.splitD 1088 (.done 1853 1344 [])
    (.splitM 38671 (.splitD 1184 (.done 1853 720 [(836,1391,0),(1434,1440,127)])
    (.done 1853 764 [(938,1498,0)]))
    (.splitD 1184 (.done 1855 712 [(840,1397,0)])
    (.done 1855 767 [(943,1505,0)]))))
    (.splitD 1088 (.done 1857 1317 [])
    (.splitM 39045 (.splitD 1184 (.done 1857 715 [(844,1404,0)])
    (.done 1857 768 [(928,930,142),(947,1456,0),(1503,1512,119)]))
    (.splitD 1184 (.done 1859 718 [(832,1411,0)])
    (.done 1859 760 [(929,1463,0),(1510,1519,119)]))))))))
  decide +kernel
private lemma s33248_39232_512_1280 : BadBox 33248 39232 512 1280 := divideM s33248_36240_512_1280 s36240_39232_512_1280
private lemma s27264_39232_512_1280 : BadBox 27264 39232 512 1280 := divideM s27264_33248_512_1280 s33248_39232_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s39232_42224_512_1280 : BadBox 39232 42224 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 40728 (.splitM 39980 (.splitD 896 (.done 1860 1150 [])
    (.splitM 39606 (.splitD 1088 (.done 1860 1329 [])
    (.splitM 39419 (.splitD 1184 (.done 1860 720 [(834,1417,0)])
    (.done 1860 763 [(934,1470,0),(1518,1526,122)]))
    (.splitD 1184 (.done 1862 712 [(838,1375,0),(1416,1424,120)])
    (.done 1862 767 [(938,1477,0),(1525,1534,119)]))))
    (.splitD 1088 (.done 1864 1342 [])
    (.splitM 39793 (.splitD 1184 (.done 1864 716 [(842,1381,0),(1423,1431,120)])
    (.done 1864 768 [(943,1484,0),(1533,1536,144)]))
    (.splitD 1184 (.done 1866 719 [(832,833,156),(846,1388,0),(1429,1437,120)])
    (.done 1866 760 [(928,930,142),(947,1491,0)]))))))
    (.splitD 896 (.done 1867 1152 [])
    (.splitM 40354 (.splitD 1088 (.done 1867 1310 [(1341,1344,141)])
    (.splitM 40167 (.splitD 1184 (.done 1867 720 [(832,1394,0),(1436,1440,136)])
    (.done 1867 763 [(929,1498,0)]))
    (.splitD 1184 (.done 1869 713 [(836,1401,0)])
    (.done 1869 767 [(934,1505,0)]))))
    (.splitD 1088 (.done 1871 1323 [])
    (.splitM 40541 (.splitD 1184 (.done 1871 716 [(840,1407,0)])
    (.done 1871 768 [(938,1511,0)]))
    (.splitD 1184 (.done 1872 720 [(844,1414,0)])
    (.done 1872 759 [(942,1464,0),(1510,1518,122)])))))))
    (.splitM 41476 (.splitD 896 (.done 1874 1152 [])
    (.splitM 41102 (.splitD 1088 (.done 1874 1335 [])
    (.splitM 40915 (.splitD 1184 (.done 1874 720 [(832,1420,0)])
    (.done 1874 763 [(928,930,142),(947,1471,0),(1517,1525,122)]))
    (.splitD 1184 (.done 1876 714 [(835,1427,0)])
    (.done 1876 766 [(929,1478,0),(1524,1532,122)]))))
    (.splitD 1088 (.done 1877 1344 [])
    (.splitM 41289 (.splitD 1184 (.done 1877 717 [(838,1433,0)])
    (.done 1877 768 [(934,1484,0),(1531,1536,133)]))
    (.done 1879 759 [(842,1491,0)])))))
    (.splitD 896 (.done 1881 1149 [])
    (.splitM 41850 (.splitD 1088 (.done 1881 1316 [])
    (.splitM 41663 (.splitD 1184 (.done 1881 711 [(719,720,152),(832,1398,0),(1439,1440,168)])
    (.done 1881 763 [(942,1498,0)]))
    (.splitD 1184 (.done 1882 714 [(833,1404,0)])
    (.done 1882 766 [(928,1504,0)]))))
    (.splitD 1088 (.done 1884 1328 [])
    (.splitM 42037 (.splitD 1184 (.done 1884 717 [(837,1410,0)])
    (.done 1884 768 [(930,1511,0)]))
    (.splitD 1184 (.done 1886 720 [(840,1416,0)])
    (.done 1886 759 [(934,1518,0)]))))))))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s42224_45216_512_1280 : BadBox 42224 45216 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 43720 (.splitM 42972 (.splitD 896 (.done 1887 1152 [])
    (.splitM 42598 (.splitD 1088 (.done 1887 1340 [])
    (.splitM 42411 (.splitD 1184 (.done 1887 712 [(844,1423,0)])
    (.done 1887 762 [(938,1472,0),(1516,1524,122)]))
    (.splitD 1184 (.done 1889 715 [(832,1429,0)])
    (.done 1889 766 [(942,1478,0),(1523,1531,122)]))))
    (.splitD 1088 (.done 1891 1310 [(1339,1344,130)])
    (.splitM 42785 (.splitD 1184 (.done 1891 718 [(835,1389,0),(1428,1435,123)])
    (.done 1891 768 [(928,1485,0),(1530,1536,128)]))
    (.done 1892 759 [(838,1491,0)])))))
    (.splitD 896 (.done 1894 1152 [])
    (.splitM 43346 (.splitD 1088 (.done 1894 1322 [])
    (.splitM 43159 (.done 1894 762 [(842,1498,0)])
    (.splitD 1184 (.done 1895 715 [(832,1407,0)])
    (.done 1895 765 [(938,1504,0)]))))
    (.splitD 1088 (.done 1897 1333 [])
    (.splitM 43533 (.splitD 1184 (.done 1897 718 [(833,1413,0)])
    (.done 1897 768 [(942,1460,0),(1502,1510,121)]))
    (.splitD 1184 (.done 1899 720 [(837,1419,0)])
    (.done 1899 759 [(928,1466,0),(1509,1517,122)])))))))
    (.splitM 44468 (.splitD 896 (.done 1900 1147 [])
    (.splitM 44094 (.splitD 1088 (.done 1900 1344 [])
    (.splitM 43907 (.splitD 1184 (.done 1900 713 [(840,1425,0)])
    (.done 1900 762 [(930,1473,0),(1515,1523,122)]))
    (.splitD 1184 (.done 1902 716 [(844,1386,0),(1424,1431,123)])
    (.done 1902 765 [(934,1479,0),(1522,1530,122)]))))
    (.splitD 1088 (.done 1903 1316 [(1343,1344,167)])
    (.splitM 44281 (.splitD 1184 (.done 1903 719 [(832,1392,0),(1430,1437,123)])
    (.done 1903 768 [(938,1485,0),(1529,1536,125)]))
    (.done 1905 1491 [(1535,1536,170)])))))
    (.splitD 896 (.done 1906 1152 [])
    (.splitM 44842 (.done 1906 1504 [])
    (.splitD 1088 (.done 1909 1338 [])
    (.splitM 45029 (.done 1909 1461 [(1502,1510,121)])
    (.splitD 1184 (.done 1911 720 [(833,1421,0)])
    (.done 1911 758 [(767,768,154),(938,1516,0)]))))))))
  decide +kernel
private lemma s39232_45216_512_1280 : BadBox 39232 45216 512 1280 := divideM s39232_42224_512_1280 s42224_45216_512_1280
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s45216_48208_512_1280 : BadBox 45216 48208 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 46712 (.splitM 45964 (.splitD 896 (.done 1913 1152 [])
    (.splitM 45590 (.splitD 1088 (.done 1913 1344 [])
    (.splitM 45403 (.done 1913 761 [(837,1473,0),(1515,1522,125)])
    (.splitD 1184 (.done 1914 717 [(840,1433,0)])
    (.done 1914 765 [(928,1479,0),(1521,1529,122)]))))
    (.splitD 1088 (.done 1916 1321 [])
    (.splitM 45777 (.splitD 1184 (.done 1916 720 [(832,833,156),(844,1395,0),(1432,1439,123)])
    (.done 1916 768 [(930,1485,0),(1527,1535,122)]))
    (.done 1917 1491 [(1534,1536,154)])))))
    (.done 1919 1516 []))
    (.splitM 47460 (.splitD 896 (.done 1924 1152 [])
    (.splitM 47086 (.splitD 1088 (.done 1924 1316 [(1341,1344,141)])
    (.splitM 46899 (.done 1924 1522 [])
    (.splitD 1184 (.done 1926 718 [(837,1435,0)])
    (.done 1926 764 [(937,1528,0)]))))
    (.splitD 1088 (.done 1927 1326 [])
    (.splitM 47273 (.splitD 1184 (.done 1927 720 [(840,1398,0),(1434,1440,127)])
    (.done 1927 767 [(941,1534,0)]))
    (.done 1929 1492 [(1533,1536,144)])))))
    (.done 1930 1515 [])))
  decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private lemma s48208_51200_512_1280 : BadBox 48208 51200 512 1280 := by
  apply plan_sound _ _ _ _
    (.splitM 49704 (.splitM 48956 (.splitD 896 (.done 1936 1145 [])
    (.splitM 48582 (.done 1936 1527 [])
    (.splitD 1088 (.done 1939 1331 [])
    (.splitM 48769 (.splitD 1184 (.done 1939 720 [(837,1401,0),(1436,1440,136)])
    (.done 1939 767 [(934,1533,0)]))
    (.done 1940 1492 [(1531,1536,133)])))))
    (.done 1942 1514 []))
    (.done 1947 1536 []))
  decide +kernel
private lemma s45216_51200_512_1280 : BadBox 45216 51200 512 1280 := divideM s45216_48208_512_1280 s48208_51200_512_1280
private lemma s39232_51200_512_1280 : BadBox 39232 51200 512 1280 := divideM s39232_45216_512_1280 s45216_51200_512_1280
private lemma s27264_51200_512_1280 : BadBox 27264 51200 512 1280 := divideM s27264_39232_512_1280 s39232_51200_512_1280
private lemma s3328_51200_512_1280 : BadBox 3328 51200 512 1280 := divideM s3328_27264_512_1280 s27264_51200_512_1280

private lemma odd_witness {n m k e : ℕ}
    (hk : 2^(e+1) ≤ 2*k) (hn : n / 2^(e+1) = (n+k) / 2^(e+1))
    (hm : m / 2^(e+1) = (m+k) / 2^(e+1))
    (h : ¬ MatchAll n m k) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  by_contra! hx
  apply h
  intro q hp
  obtain ⟨p,a,pr,_,rfl⟩ := (isPrimePow_nat_iff q).mp hp
  by_cases h2 : p = 2
  · subst p
    by_cases ha : a ≤ e
    · rw [pow_succ] at hk
      have t : 2^a ≤ k := (Nat.pow_le_pow_right (by decide) ha).trans (by omega)
      have hdiv := Nat.div_pos t (by positivity)
      have hg (x : ℕ) : x/2^a < (x+k)/2^a :=
        lt_of_lt_of_le (Nat.lt_add_of_pos_right hdiv) Nat.div_add_div_le_add_div
      exact iff_of_true (hg n) (hg m)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show e+1 ≤ a by omega)
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hn, hm]
    simp
  have hh := hx p a pr h2
  rcases hh with he | he
  · exact iff_of_true he.1 he.2
  exact iff_of_false he.1.not_gt he.2.not_gt

end CellBound

open CellBound in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H1_R1.H3 := by
  intro n m k e hk _ hs hlow hb _ _ hn hm hm' _ hu
  apply odd_witness hb hn (hm.trans hm'.symm)
  intro h
  have hnm : n+k ≤ m := by omega
  have hd : m ≤ n+5*k := by omega
  have ht : chunks m k ≤ Chebyshev.psi (↑(6*k) : ℝ) := by
    apply chunks_le
    intro q hp hq _
    by_contra! hv
    exact (short_common h hnm hd q hp (by omega) hv).not_gt hq
  by_cases h500 : 500*k ≤ m
  · exact (above500 m k hk h500).not_ge (ht.trans (whole k hk))
  by_cases hsmall : k < 50000
  · exact no_far h hnm hd (small_range m k hk (by omega) (by omega) hsmall)
  have hk' : 50000 ≤ k := by omega
  by_cases h200 : 200*k ≤ m
  · exact (above200 m k hk' h200).not_ge (ht.trans (whole' k hk'))
  by_cases h11 : n ≤ 11*k
  · by_cases h2 : m+k ≤ 2*n
    · exact no_first h hnm h2 (between (gap_large n k (by omega) hk' h11))
    exact no_after h hnm (between (gap_large m k (by omega) hk' (by omega)))
  exact s3328_51200_512_1280
    (show Box m n k 3328 51200 512 1280 from
      ⟨hk',hnm,hd,by omega,by omega,by omega,by omega,h⟩) (by omega)
