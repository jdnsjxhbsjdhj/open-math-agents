import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2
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
-- Adjacent dyadic cells restrict the multipliers of any common prime
-- power. We compare this restriction with log binomial coefficients.
-- For the needed explicit Chebyshev bounds we use two new weighted
-- factorial certificates. Each block (i,b) encodes i*b*log((n/i)!).
-- Equal total weights on the two sides cancel the linear floor terms.
-- Check remaining residues up to 3200, then bound the entire tail
-- with the elementary rough bound for psi. The coefficient search
-- used linear programming. Lean checks all inequalities independently.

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

private lemma lower_main (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (a : ℕ) (ha : 1 ≤ a)
    (h : a*k ≤ m) :
    k * (Real.log ((a:ℝ)+1) + a / ((a:ℝ)+1)) - 3 * Real.log (m+k:ℕ) - 2 ≤ chunks m k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (0:ℝ) < m := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  have h' : (a:ℝ)*k ≤ m := by exact_mod_cast h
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

private lemma lower_large (m k : ℕ) (hk : 32 ≤ k) (hm : 120*k ≤ m) :
    (1.39:ℝ) * (4*k) < chunks m k := by
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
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
  have hp : (120:ℝ) ≤ m / (k:ℝ) := by rw [le_div_iff₀ hk0]; exact_mod_cast hm
  have hr := Real.log_le_log (by norm_num) hp
  rw [Real.log_div (by positivity) hk0.ne'] at hr
  have h120 : (4.78:ℝ) ≤ Real.log 120 := by
    have t : (2:ℝ)^690 ≤ 120^100 := by
      exact_mod_cast (by decide +kernel : (2:ℕ)^690 ≤ 120^100)
    have ht := Real.log_le_log (by positivity) t
    rw [Real.log_pow,Real.log_pow] at ht
    push_cast at ht
    linarith [Real.log_two_gt_d9]
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < k/32 by positivity)
  rw [Real.log_div hk0.ne' (by norm_num),
    show (32:ℝ) = 2^5 by norm_num, Real.log_pow] at ht
  push_cast at ht
  unfold chunks
  linarith [mul_le_mul_of_nonneg_left (h120.trans hr) hk0.le,Real.log_two_lt_d9]

private lemma log_cap {x k : ℕ} (hx : 1 ≤ x) (h : x ≤ 121*k) :
    Real.log x ≤ 16 + (k:ℝ)/50000 := by
  have ht : Real.log 6050000 ≤ 17 := by
    have hle : (6050000 : ℝ) ≤ 2^23 := by norm_num
    have hlt := Real.log_le_log (by norm_num) hle
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith [Real.log_two_lt_d9]
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < x/6050000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hh
  have he : (x:ℝ) ≤ 121*k := by exact_mod_cast h
  linarith

/-- A certified lower estimate for the entropy per letter, using only
rational powers of two. -/
private lemma entropy (a j : ℕ) (ht : 2^j ≤ (a+1)^1024) :
    (j:ℝ) * 0.69314 / 1024 + a / ((a:ℝ)+1) ≤
    Real.log ((a:ℝ)+1) + a / ((a:ℝ)+1) := by
  have h : (2:ℝ)^j ≤ ((a:ℝ)+1)^1024 := by exact_mod_cast ht
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  clear h ht
  linarith only [hh,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0:ℝ) ≤ j from Nat.cast_nonneg j),
    (show (0:ℝ) ≤ j from Nat.cast_nonneg j)]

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

private lemma beyond (m k y a b j : ℕ) (h0 : 5000 ≤ k) (h1 : 1 ≤ a)
    (hm : a*k ≤ m) (hma : m ≤ 120*k) (hy : 260 ≤ y) (hb : 100*y ≤ b*k)
    (hy' : y ≤ 4*k)
    (R : ℝ) (hR : 54 * (16 + (k:ℝ)/50000) + 53 < R*k)
    (ht : 2^j ≤ (a+1)^1024)
    (hr : 1.039 * b/100 + R ≤ (j:ℝ) * 0.69314 / 1024 + a / ((a:ℝ)+1)) :
    ψ y < chunks m k := by
  have hp := (Nat.le_mul_of_pos_left k h1).trans hm
  have h := lower_main m k (by omega) (by omega) a h1 hm
  have hm' := log_cap (x:=m+k) (k:=k) (by omega) (by omega)
  have hy'' := log_cap (x:=y) (k:=k) (by omega) (by omega)
  have hle := mul_le_mul_of_nonneg_left (hr.trans (entropy a j ht)) (Nat.cast_nonneg k)
  have hu := sharpU y hy
  have hb' : 100 * (y:ℝ) ≤ (b:ℝ) * k := by exact_mod_cast hb
  push_cast at *
  linarith only [hR,h,hm',hy'',hle,hu,hb']

private lemma beyond_short (m k a b j : ℕ) (hk : 50000 ≤ k)
    (h1 : 1 ≤ a) (hm : a*k ≤ m) (hma : m ≤ 120*k)
    (hb : 100 ≤ b) (hb' : b ≤ 400)
    (ht : 2^j ≤ (a+1)^1024)
    (hr : 1.039 * b/100 + 0.03 ≤ (j:ℝ) * 0.69314 / 1024 + a / ((a:ℝ)+1)) :
    ψ (↑(b*k/100) : ℝ) < chunks m k := by
  have hlow := Nat.mul_le_mul_right k hb
  have hhi := Nat.mul_le_mul_right k hb'
  apply beyond m k _ a b j (by omega) h1 hm hma (by omega) (by omega) (by omega)
    0.03 _ ht hr
  have h' : (50000:ℝ) ≤ k := by exact_mod_cast hk
  linarith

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

/-- Two shared hits use distinct multiples u q and v q. Compare the
extreme possible locations in the two adjacent cells. -/
private lemma common_bound {n m k B i q : ℕ}
    (hnm : n+k ≤ m) (hb : B ≤ 2*k) (hl : i*B ≤ n) (hu : m+k < (i+2)*B)
    (hq : 0 < q) (hn : n/q < (n+k)/q) (hm : m/q < (m+k)/q) :
    ∃ v : ℕ, v*q ≤ m+k ∧ i+3 ≤ 2*v ∧ v*q < (4*v-2)*k ∧ q ≤ 4*k := by
  let u := (n+k)/q
  let v := (m+k)/q
  have hu₁ : n < u*q := (Nat.div_lt_iff_lt_mul hq).mp hn
  have hu₂ : u*q ≤ n+k := Nat.div_mul_le_self _ _
  have hv₁ : m < v*q := (Nat.div_lt_iff_lt_mul hq).mp hm
  have hv₂ : v*q ≤ m+k := Nat.div_mul_le_self _ _
  have huv : u < v := by
    exact lt_of_mul_lt_mul_right (by omega : u*q < v*q) (Nat.zero_le _)
  have hk : 0 < B := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hu
  have hineq : i*v < (i+2)*u := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le B)
    nlinarith only [Nat.mul_lt_mul_of_pos_left (hl.trans_lt hu₁) (Nat.zero_lt_of_lt huv),
      Nat.mul_le_mul_left u (hv₂.trans hu.le)]
  have hi : i+3 ≤ 2*v := by nlinarith [Nat.mul_le_mul_left i (show u+1 ≤ v by omega)]
  have t : v*q < (4*v-2)*k := by
    refine (hv₂.trans_lt hu).trans_le ?_
    have t := Nat.mul_le_mul_left (i+2) hb
    nlinarith only [t,Nat.mul_le_mul_right k (show 2*(i+2) ≤ 4*v-2 by omega)]
  refine ⟨v,hv₂,hi,t,?_⟩
  apply le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt huv)
  nlinarith only [t.le,Nat.mul_le_mul_right k (show 4*v-2 ≤ 4*v by omega)]

private lemma scale_bound {v q k a : ℕ} (h : v*q < (4*v-2)*k)
    (hq : q ≤ 4*k) (hv : v ≤ a) (hv' : 1 ≤ v) : a*q < (4*a-2)*k := by
  have t := Nat.mul_le_mul_right k (show 4*v-2+2 = 4*v by omega).le
  have u := Nat.mul_le_mul_right k (show 4*a ≤ 4*a-2+2 by omega)
  have hw := Nat.mul_le_mul_left (a-v) hq
  have hw₁ := congrArg (· * q) (Nat.sub_add_cancel hv)
  have hw₂ := congrArg (· * k) (Nat.sub_add_cancel hv)
  nlinarith only [h,t,u,hw,hw₁,hw₂]
private def sieve (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt+1)).all fun i => decide (i < 2 ∨ p % i ≠ 0)

private lemma sieved {p : ℕ} (h : sieve p) : p.Prime := by
  simp only [sieve,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨h.1,fun i hi hh => mt Nat.dvd_iff_mod_eq_zero.mp
    ((h.2 i (by omega)).resolve_left (by omega))⟩

private def walk (b d : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (b ≤ a)
  | a, q :: qs => decide (q ≤ a + max 32 (a/d)) &&
      (decide (q = 1331) || sieve q) && walk b d q qs

private lemma climb (m k b d : ℕ) (hk : 32 ≤ k) (hm : m < b)
    (h : m/d ≤ k) (a : ℕ) (L : List ℕ) (ha : a ≤ m) (hw : walk b d a L) :
    ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  induction L generalizing a with
  | nil => simp only [walk,decide_eq_true_eq] at hw; omega
  | cons q qs ih =>
    simp only [walk,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hw
    by_cases hq : m < q
    · refine ⟨q,?_,hq,?_⟩
      · rcases hw.1.2 with rfl | hp
        · exact (isPrimePow_nat_iff _).mpr ⟨11,3,by decide,by decide,rfl⟩
        exact (sieved hp).isPrimePow
      have hi : a/d ≤ m/d := Nat.div_le_div_right ha
      have hu := hw.1.1
      omega
    exact ih q (by omega) hw.2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma cover32 (m k : ℕ) (hk : 32 ≤ k) (ha : 32 ≤ m) (hb : m < 3593)
    (hm : m ≤ 120*k) : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  refine climb m k 3593 120 hk hb (by omega) 32
    [61, 89, 113, 139, 167, 199, 229, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 541, 571, 601, 631, 661, 691, 719, 751, 773, 797, 829, 859, 887, 919, 947, 977, 1009, 1039, 1069, 1097, 1129, 1153, 1181, 1213, 1237, 1259, 1291, 1321, 1327, 1331, 1361, 1381, 1409, 1439, 1471, 1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1723, 1753, 1783, 1811, 1831, 1861, 1889, 1913, 1933, 1951, 1979, 2011, 2039, 2069, 2099, 2131, 2161, 2179, 2207, 2239, 2269, 2297, 2311, 2341, 2371, 2399, 2423, 2447, 2477, 2503, 2531, 2557, 2579, 2609, 2633, 2663, 2693, 2719, 2749, 2777, 2803, 2833, 2861, 2887, 2917, 2939, 2971, 3001, 3023, 3049, 3079, 3109, 3137, 3169, 3191, 3221, 3253, 3271, 3301, 3331, 3361, 3391, 3413, 3433, 3463, 3491, 3517, 3547, 3571, 3593] ha ?_
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma cover3593 (m k : ℕ) (hk : 32 ≤ k) (ha : 3593 ≤ m) (hb : m < 9241)
    (hm : m ≤ 120*k) : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  refine climb m k 9241 120 hk hb (by omega) 3593
    [3623, 3643, 3673, 3701, 3733, 3761, 3793, 3823, 3853, 3881, 3911, 3943, 3967, 3989, 4021, 4051, 4079, 4111, 4139, 4159, 4177, 4211, 4243, 4273, 4297, 4327, 4363, 4397, 4423, 4457, 4493, 4523, 4549, 4583, 4621, 4657, 4691, 4729, 4759, 4793, 4831, 4871, 4909, 4943, 4973, 5011, 5051, 5087, 5119, 5153, 5189, 5231, 5273, 5309, 5351, 5393, 5437, 5479, 5521, 5563, 5591, 5623, 5669, 5711, 5749, 5791, 5839, 5881, 5927, 5953, 5987, 6029, 6079, 6121, 6163, 6211, 6257, 6301, 6353, 6397, 6449, 6491, 6529, 6581, 6619, 6673, 6719, 6763, 6803, 6857, 6911, 6967, 7019, 7069, 7127, 7177, 7229, 7283, 7333, 7393, 7451, 7507, 7561, 7621, 7681, 7741, 7793, 7853, 7907, 7963, 8017, 8081, 8147, 8209, 8273, 8329, 8389, 8447, 8513, 8581, 8647, 8719, 8783, 8849, 8893, 8963, 9029, 9103, 9173, 9241] ha ?_
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma cover9241 (m k : ℕ) (hk : 32 ≤ k) (ha : 9241 ≤ m) (hb : m < 25633)
    (hm : m ≤ 120*k) : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  refine climb m k 25633 120 hk hb (by omega) 9241
    [9311, 9377, 9439, 9511, 9587, 9661, 9739, 9817, 9887, 9967, 10039, 10111, 10193, 10273, 10357, 10433, 10513, 10597, 10667, 10753, 10837, 10909, 10993, 11083, 11173, 11261, 11353, 11447, 11527, 11621, 11717, 11813, 11909, 12007, 12107, 12203, 12301, 12401, 12503, 12601, 12703, 12799, 12899, 13003, 13109, 13217, 13327, 13421, 13523, 13633, 13729, 13841, 13933, 14033, 14149, 14251, 14369, 14479, 14593, 14713, 14831, 14951, 15073, 15193, 15319, 15443, 15569, 15683, 15809, 15937, 16069, 16193, 16319, 16453, 16573, 16703, 16831, 16963, 17099, 17239, 17377, 17519, 17659, 17791, 17939, 18077, 18223, 18371, 18523, 18671, 18803, 18959, 19087, 19237, 19391, 19543, 19699, 19861, 20023, 20183, 20347, 20509, 20663, 20809, 20981, 21149, 21323, 21499, 21673, 21851, 22031, 22193, 22369, 22549, 22727, 22907, 23087, 23279, 23459, 23633, 23827, 24023, 24223, 24421, 24623, 24821, 25013, 25219, 25423, 25633] ha ?_
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma cover25633 (m k : ℕ) (hk : 32 ≤ k) (ha : 25633 ≤ m) (hb : m < 73483)
    (hm : m ≤ 120*k) : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  refine climb m k 73483 120 hk hb (by omega) 25633
    [25841, 26053, 26267, 26479, 26699, 26921, 27143, 27367, 27583, 27809, 28031, 28229, 28463, 28697, 28933, 29173, 29411, 29641, 29881, 30119, 30367, 30593, 30841, 31091, 31337, 31583, 31817, 32077, 32341, 32609, 32869, 33119, 33391, 33647, 33923, 34183, 34457, 34739, 35027, 35317, 35603, 35899, 36191, 36479, 36781, 37087, 37379, 37663, 37967, 38281, 38593, 38903, 39227, 39551, 39877, 40193, 40519, 40853, 41189, 41521, 41863, 42209, 42557, 42901, 43237, 43597, 43951, 44293, 44657, 45013, 45377, 45751, 46103, 46477, 46861, 47251, 47639, 48029, 48413, 48809, 49211, 49613, 50023, 50423, 50839, 51257, 51683, 52103, 52529, 52963, 53401, 53831, 54277, 54727, 55171, 55621, 56081, 56543, 56999, 57467, 57943, 58417, 58901, 59387, 59879, 60373, 60869, 61363, 61871, 62383, 62897, 63421, 63949, 64453, 64969, 65497, 66041, 66587, 67141, 67699, 68261, 68821, 69389, 69959, 70537, 71119, 71711, 72307, 72907, 73483] ha ?_
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma cover73483 (m k : ℕ) (hk : 32 ≤ k) (ha : 73483 ≤ m) (hb : m < 213751)
    (hm : m ≤ 120*k) : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  refine climb m k 213751 120 hk hb (by omega) 73483
    [74093, 74707, 75329, 75941, 76561, 77191, 77813, 78439, 79087, 79699, 80363, 81031, 81703, 82373, 83059, 83737, 84431, 85133, 85837, 86539, 87257, 87977, 88681, 89417, 90149, 90887, 91639, 92401, 93169, 93941, 94723, 95507, 96293, 97081, 97883, 98689, 99497, 100313, 101141, 101977, 102811, 103657, 104513, 105379, 106243, 107123, 108013, 108907, 109807, 110711, 111623, 112543, 113467, 114407, 115343, 116293, 117259, 118219, 119191, 120181, 121181, 122173, 123191, 124213, 125243, 126271, 127321, 128377, 129443, 130517, 131591, 132679, 133781, 134887, 135979, 137089, 138209, 139343, 140477, 141637, 142811, 143999, 145193, 146389, 147607, 148829, 150067, 151303, 152563, 153817, 155087, 156371, 157669, 158981, 160253, 161573, 162917, 164267, 165617, 166987, 168353, 169753, 171167, 172589, 174019, 175463, 176923, 178397, 179849, 181303, 182813, 184333, 185869, 187417, 188957, 190529, 192113, 193703, 195311, 196927, 198553, 200201, 201847, 203461, 205151, 206827, 208529, 210263, 211997, 213751] ha ?_
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma cover213751 (m k : ℕ) (hk : 32 ≤ k) (ha : 213751 ≤ m) (hb : m < 600000)
    (hm : m ≤ 120*k) : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  refine climb m k 600000 120 hk hb (by omega) 213751
    [215531, 217319, 219119, 220939, 222779, 224633, 226487, 228359, 230257, 232171, 234103, 236053, 238019, 239999, 241993, 244009, 246017, 248063, 250123, 252193, 254291, 256393, 258527, 260677, 262819, 265007, 267203, 269429, 271657, 273919, 276191, 278491, 280811, 283139, 285497, 287873, 290249, 292667, 295081, 297533, 300007, 302507, 305023, 307543, 310091, 312673, 315269, 317887, 320533, 323201, 325891, 328591, 331319, 334069, 336829, 339631, 342451, 345271, 348097, 350989, 353911, 356831, 359783, 362759, 365779, 368803, 371873, 374953, 378071, 381221, 384383, 387577, 390791, 394039, 397303, 400607, 403933, 407299, 410687, 414109, 417559, 421037, 424537, 428047, 431611, 435191, 438793, 442447, 446129, 449833, 453571, 457339, 461147, 464983, 468851, 472751, 476683, 480647, 484643, 488651, 492721, 496817, 500957, 505129, 509329, 513533, 517747, 522061, 526397, 530773, 535193, 539641, 544133, 548657, 553229, 557831, 562477, 567143, 571867, 576617, 581411, 586237, 591113, 596027, 600983] ha ?_
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private lemma cover600000 (m k : ℕ) (hk : 32 ≤ k) (ha : 600000 ≤ m) (hb : m < 1500000)
    (hm : m ≤ 30*k) : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  refine climb m k 1500000 30 hk hb (by omega) 600000
    [619999, 640663, 662003, 684053, 706847, 730399, 754739, 779887, 805877, 832729, 860479, 889139, 918767, 949391, 981037, 1013729, 1047511, 1082399, 1118441, 1155709, 1194211, 1234003, 1275133, 1317629, 1361533, 1406897, 1453783, 1502233] ha ?_
  decide +kernel

private lemma small_range (m k : ℕ) (hk : 32 ≤ k) (h : k ≤ m)
    (hm : m ≤ 120*k) (hb : k < 5000 ∨ (m ≤ 30*k ∧ k < 50000)) :
    ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  by_cases h3593 : m < 3593
  · exact cover32 m k hk (by omega) h3593 hm
  by_cases h9241 : m < 9241
  · exact cover3593 m k hk (by omega) h9241 hm
  by_cases h25633 : m < 25633
  · exact cover9241 m k hk (by omega) h25633 hm
  by_cases h73483 : m < 73483
  · exact cover25633 m k hk (by omega) h73483 hm
  by_cases h213751 : m < 213751
  · exact cover73483 m k hk (by omega) h213751 hm
  by_cases h600000 : m < 600000
  · exact cover213751 m k hk (by omega) h600000 hm
  exact cover600000 m k hk (by omega) (by omega) (by omega)

private lemma adjacent {n m k B i : ℕ} (hk : 32 ≤ k) (hnm : n+k ≤ m)
    (hb : B ≤ 2*k) (hl : i*B ≤ n) (hn : n+k < (i+1)*B) (hu : m+k < (i+2)*B)
    (h : MatchAll n m k) : False := by
  have chunk (y : ℕ) (test : ∀ v q : ℕ, v*q ≤ m+k → i+3 ≤ 2*v →
      v*q < (4*v-2)*k → q ≤ 4*k → q ≤ y) : chunks m k ≤ ψ y := by
    apply chunks_le
    intro q hq hp _
    by_contra! hm
    obtain ⟨v,t,r,s,l⟩ := common_bound hnm hb hl hu (by omega) ((h q hq).mpr hm) hm
    exact (test v q t r s l).not_gt hp
  have h4 : chunks m k ≤ ψ (↑(4*k) : ℝ) := chunk _ (fun _ _ _ _ _ hq => hq)
  by_cases hma : 120*k ≤ m
  · have hr := rough (4*k)
    push_cast at h4 hr
    exact (lower_large m k hk hma).not_ge (h4.trans hr)
  by_cases small : k < 5000 ∨ (m ≤ 30*k ∧ k < 50000)
  · exact no_after h hnm (small_range m k hk (by omega) (by omega) small)
  by_cases h30 : 30*k ≤ m
  · have hs : (5000:ℝ) ≤ k := by exact_mod_cast (show 5000 ≤ k by omega)
    exact (beyond m k (4*k) 30 400 5073 (by omega) (by decide) h30 (by omega)
      (by omega) (by omega) (by omega) 0.2 (by linarith only [hs]) (by decide +kernel)
      (by norm_num)).not_ge h4
  have hk' : 50000 ≤ k := by omega
  by_cases h11 : n ≤ 11*k
  · by_cases h2 : m+k ≤ 2*n
    · exact no_first h hnm h2 (between (gap_large n k (by omega) hk' h11))
    have hi : i ≤ 1 := by
      by_contra! ht
      nlinarith only [Nat.mul_le_mul_right B (show i+2 ≤ 2*i by omega),hl,hu,h2]
    have hm : m ≤ 11*k := by nlinarith [Nat.mul_le_mul_right B hi]
    exact no_after h hnm (between (gap_large m k (by omega) hk' hm))
  have hi : 6 ≤ i := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul_right B (show i+1 ≤ 6 by omega)]
  by_cases h14 : m ≤ 14*k
  · apply (beyond_short m k 12 300 3789 hk' (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide +kernel) (by norm_num)).not_ge
    apply chunk
    intro v q t r _ _
    have hv := Nat.mul_le_mul_right q (show 5 ≤ v by omega)
    omega
  by_cases h16 : m ≤ 16*k
  · apply (beyond_short m k 14 340 4000 hk' (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide +kernel) (by norm_num)).not_ge
    apply chunk
    intro v q t r _ _
    have hv := Nat.mul_le_mul_right q (show 5 ≤ v by omega)
    omega
  by_cases h20 : m ≤ 20*k
  · apply (beyond_short m k 16 360 4185 hk' (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide +kernel) (by norm_num)).not_ge
    apply chunk
    intro v q t r s l
    by_cases hv : v ≤ 5
    · have hh := scale_bound s l hv (by omega)
      omega
    have hh := Nat.mul_le_mul_right q (show 6 ≤ v by omega)
    omega
  by_cases h25 : m ≤ 25*k
  · apply (beyond_short m k 20 375 4497 hk' (by decide) (by omega) (by omega)
      (by decide) (by decide) (by decide +kernel) (by norm_num)).not_ge
    apply chunk
    intro v q t r s l
    by_cases hv : v ≤ 6
    · have hh := scale_bound s l hv (by omega)
      omega
    have hh := Nat.mul_le_mul_right q (show 7 ≤ v by omega)
    omega
  apply (beyond_short m k 25 400 4813 hk' (by decide) (by omega) (by omega)
    (by decide) (by decide) (by decide +kernel) (by norm_num)).not_ge
  rwa [show 400*k/100 = 4*k by omega]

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
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2.H2 := by
  intro n m k e hk _ hnm hlow hb _ _ hn hm hm' _
  let B := 2^(e+1)
  have hB : 0 < B := by positivity
  apply odd_witness hb hn (hm.trans hm'.symm)
  intro h
  apply adjacent (i := n/B) hk hnm hb (Nat.div_mul_le_self _ _) _ _ h
  · exact (Nat.div_lt_iff_lt_mul hB).mp (by unfold B; omega)
  exact (Nat.div_lt_iff_lt_mul hB).mp (by unfold B; omega)
