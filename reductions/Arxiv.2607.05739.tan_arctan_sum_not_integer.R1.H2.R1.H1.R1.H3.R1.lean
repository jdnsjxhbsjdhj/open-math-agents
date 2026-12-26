import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Sharpened phase pinning, arithmetic invariants, and crossing exclusion for the
deep odd-index tail of the Amdeberhan-Medina-Moll arctangent conjecture.

Starting from H3 (odd indices above 2^128 with exponential slope and 44-digit
phase enclosure), we:
  1. Prove the exact phase equation angleSum n - k * pi = arctan (1 / m).
  2. Define the exact phase constant c via the convergent midpoint defect series,
     establish eighth-order telescoping bounds, and derive septic-precision
     pinning |exp(k * pi - c) - (u + 5/(24u) - 89/(1152u^3) + 43265/(580608u^5))|
     < 1 / n^7, uniquely fixing n = floor(exp(k * pi - c)).
  3. Establish the exact 2-adic valuations of A n and 1 + m^2, 2n-smooth split-prime
     characterization of A n, squarefree kernel divisibility kernel n | 1 + m^2,
     and squarefree inert-modulus quotient congruences.
  4. Split the range k >= 29 into:
     - H1: finite exclusion of the 28 crossings 29 <= k <= 56 (covering 2^128 < n <= 2^256),
     - H2: the sharpened deep tail k >= 57 (n > 2^256) carrying all proved invariants.
-/

namespace ArctanH3Deep

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

-- 1. Exact phase alignment

private lemma scaled_coords (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Real.cos (∑ k ∈ Icc 1 n, Real.arctan k) = c * (A n : ℝ) ∧
      Real.sin (∑ k ∈ Icc 1 n, Real.arctan k) = c * (B n : ℝ) := by
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, by norm_num [A, gaussProd], by norm_num [B, gaussProd]⟩
  | succ n ih =>
    obtain ⟨c, hc, hcos, hsin⟩ := ih
    let t : ℝ := (n + 1 : ℕ)
    have ht := Real.cos_arctan_pos t
    have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
      apply (div_eq_iff ht.ne').mp
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hp : gaussProd (n + 1) = gaussProd n * (⟨1, (n + 1 : ℕ)⟩ : GaussianInt) := by
      unfold gaussProd; rw [prod_Icc_succ_top (by omega)]
    have ha : (A (n + 1) : ℝ) = A n - t * B n := by simp [A, B, hp, t, sub_eq_add_neg]; ring
    have hb : (B (n + 1) : ℝ) = t * A n + B n := by simp [A, B, hp, t]; ring
    refine ⟨c * Real.cos (Real.arctan t), mul_pos hc ht, ?_, ?_⟩
    · rw [sum_Icc_succ_top (by omega), Real.cos_add, hcos, hsin, ha]
      change _ - _ * Real.sin (Real.arctan t) = _; rw [hs]; ring
    · rw [sum_Icc_succ_top (by omega), Real.sin_add, hcos, hsin, hb]
      change _ + _ * Real.sin (Real.arctan t) = _; rw [hs]; ring

private lemma comp_angles (n : ℕ) :
    (∑ j ∈ Icc 1 n, Real.arctan j) + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  unfold angleSum
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j ∈ Icc 1 n, Real.pi / 2 := by
      apply sum_congr rfl
      intro j hj
      have hp : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      rw [one_div, Real.arctan_inv_of_pos hp]; ring
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma arctan_abs_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ {u : ℝ}, 0 ≤ u → Real.arctan u ≤ u := fun {u} hu => by
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using up (neg_nonneg.mpr h.le)

theorem exact_angle_eq {n : ℕ} {m k : ℤ} (hn : 2 ^ 128 < n) (hm : B n = A n * m)
    (hmbig : 4 ≤ |m|)
    (hxl : -(1 / |(m : ℝ)|) - (30164032046753319788753165779689654065989979 : ℝ) / 10 ^ 44 -
      1 / (4 * (n : ℝ) ^ 2) ≤ Real.log ((n : ℝ) + 1 / 2) - (k : ℝ) * Real.pi)
    (hxu : Real.log ((n : ℝ) + 1 / 2) - (k : ℝ) * Real.pi ≤
      1 / |(m : ℝ)| - (30164032046753319788753165779689654065989976 : ℝ) / 10 ^ 44) :
    angleSum n - (k : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ)) := by
  have hm0 : m ≠ 0 := by intro h; subst h; simp at hmbig
  let θ := ∑ j ∈ Icc 1 n, Real.arctan j
  let ε := Real.arctan (1 / (m : ℝ))
  obtain ⟨c, _, hcos, hsin⟩ := scaled_coords n
  have hε : Real.sin ε = (1 / (m : ℝ)) * Real.cos ε := by
    apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  have zm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hzero : Real.cos (θ + ε) = 0 := by
    rw [Real.cos_add, hε]
    dsimp only [θ]
    rw [hcos, hsin, hm, Int.cast_mul]
    field_simp; ring
  obtain ⟨r, hr⟩ := Real.cos_eq_zero_iff.mp hzero
  let j : ℤ := (n : ℤ) - (2 * r + 1)
  have hs := comp_angles n
  change θ + angleSum n = _ at hs
  have he : angleSum n - (j : ℝ) * (Real.pi / 2) = ε := by
    dsimp only [j]; push_cast; linarith only [hs, hr]
  have hj : |angleSum n - (j : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| := by
    rw [he]; simpa only [ε, abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))
  have hn160 : 160 ≤ n := le_trans (by decide : 160 ≤ 2 ^ 128) hn.le
  obtain ⟨hpl, hpu⟩ := ArctanDeepPhase.phase_window_44 n hn160
  have hmr : (4 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hmbig
  have hinv : 1 / |(m : ℝ)| ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hmr
  have hn160R : (160 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn160
  have hquad : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10000)]
    nlinarith only [hn160R]
  obtain ⟨hjl, hju⟩ := abs_le.mp hj
  have hpi := ArctanDeepPhase.pi_bounds_46
  have hdiff_lo : -(1 : ℝ) < ((j - 2 * k : ℤ) : ℝ) * (Real.pi / 2) := by
    push_cast; linarith only [hjl, hju, hpl, hpu, hxl, hxu, hinv, hquad]
  have hdiff_hi : ((j - 2 * k : ℤ) : ℝ) * (Real.pi / 2) < 1 := by
    push_cast; linarith only [hjl, hju, hpl, hpu, hxl, hxu, hinv, hquad]
  have hjk : j = 2 * k := by
    by_contra hne
    rcases le_or_gt (1 : ℤ) (j - 2 * k) with hp | hm'
    · have hpR : (1 : ℝ) ≤ ((j - 2 * k : ℤ) : ℝ) := by exact_mod_cast hp
      nlinarith only [hpR, hdiff_hi, hpi.1]
    · have hmR : ((j - 2 * k : ℤ) : ℝ) ≤ -1 := by
        have : j - 2 * k ≤ -1 := by omega
        exact_mod_cast this
      nlinarith only [hmR, hdiff_lo, hpi.1]
  rw [hjk] at he
  have heq : ((2 * k : ℤ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by push_cast; ring
  rwa [heq] at he

-- 2. Exponential lower bound helpers and direct exclusion of k = 29, 30, 31

lemma exp_ge_sixteen_pow8 {n : ℕ} (hn : 2 ^ 128 < n) : 16 * n ^ 8 ≤ 2 ^ (n / 8) := by
  have h64 : 64 ≤ n / 256 := by omega
  have hstep : ∀ t : ℕ, 16 ≤ t → 2 * t ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.pow_succ]
      omega
  have hdiv : n ≤ 256 * (n / 256) + 255 := by omega
  have h1 : 2 * (n / 256 + 1) ≤ 2 ^ (n / 256) := by
    have := hstep (n / 256) (by omega)
    have h2 : 2 ^ 6 ≤ 2 ^ (n / 256) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : n / 256 ≤ 2 ^ (n / 256 - 1) := by
      have hm := hstep (n / 256) (by omega)
      have hpow : 2 ^ (n / 256) = 2 * 2 ^ (n / 256 - 1) := by
        conv_lhs => rw [show n / 256 = (n / 256 - 1) + 1 by omega, Nat.pow_succ]
        ring
      omega
    have h2' : 2 * (n / 256) ≤ 2 ^ (n / 256) := this
    have h4 : 2 * (n / 256) + 2 ≤ 2 ^ (n / 256) := by
      have : 4 ≤ n / 256 := by omega
      have h5 : 2 ^ 64 ≤ 2 ^ (n / 256) := Nat.pow_le_pow_right (by decide) h64
      have h6 : ∀ s : ℕ, 16 ≤ s → 2 * s + 2 ≤ 2 ^ s := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => decide
        | succ k hk ih => rw [Nat.pow_succ]; omega
      exact h6 (n / 256) (by omega)
    omega
  have hn_le : n ≤ 2 ^ (n / 256 + 8) := by
    calc n ≤ 256 * (n / 256 + 1) := by omega
      _ = 128 * (2 * (n / 256 + 1)) := by ring
      _ ≤ 128 * 2 ^ (n / 256) := Nat.mul_le_mul_left 128 h1
      _ = 2 ^ 7 * 2 ^ (n / 256) := by norm_num
      _ ≤ 2 ^ 8 * 2 ^ (n / 256) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (n / 256 + 8) := by rw [← pow_add, Nat.add_comm]
  have hpow8 : 16 * n ^ 8 ≤ 2 ^ (8 * (n / 256 + 8) + 4) := by
    calc 16 * n ^ 8 ≤ 16 * (2 ^ (n / 256 + 8)) ^ 8 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn_le 8)
      _ = 2 ^ 4 * 2 ^ (8 * (n / 256 + 8)) := by rw [← pow_mul, Nat.mul_comm (n / 256 + 8) 8]; norm_num
      _ = 2 ^ (8 * (n / 256 + 8) + 4) := by rw [← pow_add, Nat.add_comm]
  exact hpow8.trans (Nat.pow_le_pow_right (by decide) (by omega))

-- 3. Exact phase constant and eighth-order telescoping bounds

private lemma nonneg_on_seg {b : ℝ} (hb0 : 0 ≤ b) {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 b from ⟨le_rfl, hb0⟩) ⟨hx, hxb⟩ hx

private lemma defect_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let d := Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    0 ≤ d ∧ d ≤ x ^ 3 := by
  let d (y : ℝ) := Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let g (y : ℝ) := 5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt d (g y) y := by
    obtain ⟨h0, h1⟩ := hy
    have hp : 1 + y / 2 ≠ 0 := by linarith
    have hm : 1 - y / 2 ≠ 0 := by linarith
    have hp2 : 2 + y ≠ 0 := by linarith
    have hm2 : 2 - y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by nlinarith
    have hsq : 1 + y ^ 2 ≠ 0 := by positivity
    have h1' : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) y := ((hasDerivAt_id y).div_const 2).const_add 1
    have h2' : HasDerivAt (fun z : ℝ => 1 - z / 2) (-(1 / 2)) y := ((hasDerivAt_id y).div_const 2).const_sub 1
    convert ((h1'.log hp).sub (h2'.log hm)).sub (Real.hasDerivAt_arctan y) using 1 <;>
      first | rfl | (dsimp only [g]; field_simp [hp, hm, hp2, hm2, h4, hsq]; ring)
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ g y ∧ g y ≤ 3 * y ^ 2 := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ 1 := by nlinarith
    have hden : 3 ≤ (4 - y ^ 2) * (1 + y ^ 2) := by nlinarith
    dsimp only [g]
    constructor
    · exact div_nonneg (by positivity) (by linarith)
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg y]
  have hz : d 0 = 0 := by dsimp only [d]; norm_num
  constructor
  · exact nonneg_on_seg zero_le_one hz hd (fun y hy => (hb y hy).1) hx hx1
  · have hnn := nonneg_on_seg zero_le_one (f := fun y => y ^ 3 - d y) (g := fun y => 3 * y ^ 2 - g y)
      (by norm_num [hz])
      (fun y hy => by convert (hasDerivAt_pow 3 y).sub (hd y hy) using 1 <;> first | rfl | ring)
      (fun y hy => sub_nonneg.mpr (hb y hy).2) hx hx1
    linarith only [hnn]

theorem defect_summable :
    Summable (fun r : ℕ =>
      Real.log (1 + (1 / ((r : ℝ) + 1)) / 2) - Real.log (1 - (1 / ((r : ℝ) + 1)) / 2) -
        Real.arctan (1 / ((r : ℝ) + 1))) := by
  have hcomp : Summable (fun r : ℕ => (1 / ((r : ℝ) + 1)) ^ 3) := by
    have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
      (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) 1).mpr h0
    refine h1.congr fun r => ?_
    rw [one_div_pow, Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hcomp
  · have hx0 : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
    have hx1 : 1 / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact (defect_bounds hx0 hx1).1
  · have hx0 : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
    have hx1 : 1 / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact (defect_bounds hx0 hx1).2

theorem angleSum_sub_phaseConst_eq (n : ℕ) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    angleSum n - Real.log ((n : ℝ) + 1 / 2) - c = ∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1)) := by
  intro d c
  have hsum : Summable (fun r : ℕ => d (1 / ((r : ℝ) + 1))) := defect_summable
  have hpart : ∀ m : ℕ,
      (angleSum m - Real.log ((m : ℝ) + 1 / 2)) - (-Real.log (1 / 2)) =
        -(∑ r ∈ range m, d (1 / ((r : ℝ) + 1))) := by
    intro m
    induction m with
    | zero => simp [angleSum]
    | succ m ih =>
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hm2 : 0 < (m : ℝ) + 1 / 2 := by positivity
      have hm3 : 0 < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
      have ha : 1 + (1 / ((m : ℝ) + 1)) / 2 = (((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1) := by
        push_cast; field_simp
      have hb : 1 - (1 / ((m : ℝ) + 1)) / 2 = ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) := by
        field_simp; ring
      have hd_step : d (1 / ((m : ℝ) + 1)) =
          Real.log (((m + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((m : ℝ) + 1 / 2) -
            Real.arctan (1 / ((m : ℝ) + 1)) := by
        dsimp only [d]
        rw [ha, hb, Real.log_div hm3.ne' hm1.ne', Real.log_div hm2.ne' hm1.ne']
        ring
      have hang_step : angleSum (m + 1) = angleSum m + Real.arctan (1 / ((m : ℝ) + 1)) := by
        simp only [angleSum, sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_succ]
      rw [hang_step, sum_range_succ, hd_step]
      linarith only [ih]
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hcast : (∑' r : ℕ, d (1 / ((((r + n : ℕ) : ℝ) + 1)))) =
      ∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1)) := by
    congr 1; ext r; rw [Nat.add_comm]
  have hsplit' : (∑ r ∈ range n, d (1 / ((r : ℝ) + 1))) +
      (∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1))) = ∑' r : ℕ, d (1 / ((r : ℝ) + 1)) := by
    rw [← hcast]
    exact hsplit
  have hp := hpart n
  dsimp only [c]
  linarith only [hp, hsplit']

private lemma inv_pow_9_le (t : ℝ) (ht : 0 < t) :
    (1 / (t + 1)) ^ 9 ≤ 1 / (8 * t ^ 8) - 1 / (8 * (t + 1) ^ 8) := by
  have ht1 : 0 < t + 1 := by linarith
  have hdiff : 8 * t ^ 7 ≤ (t + 1) ^ 8 - t ^ 8 := by
    have hgeom : (t + 1) ^ 8 - t ^ 8 = ∑ i ∈ range 8, (t + 1) ^ i * t ^ (7 - i) := by
      have h := geom_sum₂_mul (t + 1) t 8
      have hsub : (t + 1) - t = 1 := by ring
      rw [hsub, mul_one] at h
      exact h.symm
    rw [hgeom]
    calc (8 : ℝ) * t ^ 7 = ∑ _i ∈ range 8, t ^ 7 := by simp
      _ ≤ ∑ i ∈ range 8, (t + 1) ^ i * t ^ (7 - i) := by
        apply sum_le_sum
        intro i hi
        have hi' : i ≤ 7 := by have := mem_range.mp hi; omega
        have hle : t ^ i ≤ (t + 1) ^ i := pow_le_pow_left₀ ht.le (by linarith) i
        calc t ^ 7 = t ^ i * t ^ (7 - i) := by rw [← pow_add, show i + (7 - i) = 7 by omega]
          _ ≤ (t + 1) ^ i * t ^ (7 - i) := mul_le_mul_of_nonneg_right hle (pow_nonneg ht.le _)
  have h8 : 8 * t ^ 8 ≤ (t + 1) * ((t + 1) ^ 8 - t ^ 8) := by
    have h1 : 8 * t ^ 7 * t ≤ 8 * t ^ 7 * (t + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 8 * t ^ 7 * (t + 1) ≤ ((t + 1) ^ 8 - t ^ 8) * (t + 1) :=
      mul_le_mul_of_nonneg_right hdiff ht1.le
    linarith only [h1, h2, show 8 * t ^ 8 = 8 * t ^ 7 * t by ring,
      show (t + 1) * ((t + 1) ^ 8 - t ^ 8) = ((t + 1) ^ 8 - t ^ 8) * (t + 1) by ring]
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h8, pow_pos ht 8, pow_pos ht1 8]

private lemma local_bound_6 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    let P6 (u : ℝ) := (5 / 24) * u ^ 2 - (19 / 192) * u ^ 4 + (755 / 8064) * u ^ 6
    let e := (P6 (2 * x / (2 - x)) - P6 (2 * x / (2 + x))) -
      (Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
    0 ≤ e ∧ e ≤ 2 * x ^ 9 := by
  let P6 (u : ℝ) := (5 / 24) * u ^ 2 - (19 / 192) * u ^ 4 + (755 / 8064) * u ^ 6
  let P6' (u : ℝ) := (5 / 12) * u - (19 / 48) * u ^ 3 + (755 / 1344) * u ^ 5
  let e (y : ℝ) := (P6 (2 * y / (2 - y)) - P6 (2 * y / (2 + y))) -
    (Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y)
  let v (y : ℝ) := y ^ 8 * (3409728 + 2007824 * y ^ 2 + 241244 * y ^ 4 + 2523 * y ^ 6) /
    (21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2))
  have hderivP (u : ℝ) : HasDerivAt P6 (P6' u) u := by
    dsimp only [P6, P6']
    have hd : ∀ (c : ℝ) (k : ℕ), HasDerivAt (fun z : ℝ => c * z ^ k) (c * ((k : ℝ) * u ^ (k - 1))) u :=
      fun c k => (hasDerivAt_pow k u).const_mul c
    convert ((hd (5 / 24) 2).sub (hd (19 / 192) 4)).add (hd (755 / 8064) 6) using 1 <;>
      first | rfl | (norm_num; ring)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : HasDerivAt e (v y) y := by
    obtain ⟨h0, h1⟩ := hy
    have hm2 : 2 - y ≠ 0 := by linarith
    have hp2 : 2 + y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by
      have : 4 - y ^ 2 = (2 - y) * (2 + y) := by ring
      rw [this]; exact mul_ne_zero hm2 hp2
    have hlogp : 1 + y / 2 ≠ 0 := by linarith
    have hlogm : 1 - y / 2 ≠ 0 := by linarith
    have hu1 : HasDerivAt (fun z : ℝ => 2 * z / (2 - z)) (4 / (2 - y) ^ 2) y := by
      convert ((hasDerivAt_id y).const_mul 2).div ((hasDerivAt_id y).const_sub 2) hm2 using 1 <;>
        first | rfl | (dsimp only [id]; field_simp [hm2]; ring)
    have hu2 : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
      convert ((hasDerivAt_id y).const_mul 2).div ((hasDerivAt_id y).const_add 2) hp2 using 1 <;>
        first | rfl | (dsimp only [id]; field_simp [hp2]; ring)
    have hP1 := (hderivP (2 * y / (2 - y))).comp y hu1
    have hP2 := (hderivP (2 * y / (2 + y))).comp y hu2
    have h1' : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) y := ((hasDerivAt_id y).div_const 2).const_add 1
    have h2' : HasDerivAt (fun z : ℝ => 1 - z / 2) (-(1 / 2)) y := ((hasDerivAt_id y).div_const 2).const_sub 1
    have hlog := ((h1'.log hlogp).sub (h2'.log hlogm)).sub (Real.hasDerivAt_arctan y)
    convert (hP1.sub hP2).sub hlog using 1 <;> first | rfl | skip
    dsimp only [P6', v]
    have hsq : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [hm2, hp2, h4, hlogp, hlogm, hsq]
    ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : 0 ≤ v y ∧ v y ≤ 18 * y ^ 8 := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
    have hD : (399 / 100 : ℝ) ≤ 4 - y ^ 2 := by linarith only [hs]
    have hD7 : (399 / 100 : ℝ) ^ 7 ≤ (4 - y ^ 2) ^ 7 := pow_le_pow_left₀ (by norm_num) hD 7
    have hden_lo : 21 * (399 / 100 : ℝ) ^ 7 ≤ 21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2) := by
      have hposD : 0 ≤ (4 - y ^ 2) ^ 7 := pow_nonneg (by linarith only [hD]) 7
      nlinarith only [hD7, mul_nonneg hposD (sq_nonneg y)]
    have hden_pos : 0 < 21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2) := by
      have : (0 : ℝ) < 21 * (399 / 100 : ℝ) ^ 7 := by positivity
      linarith only [this, hden_lo]
    dsimp only [v]
    constructor
    · exact div_nonneg (by positivity) hden_pos.le
    · rw [div_le_iff₀ hden_pos]
      have h4 : y ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
        have : y ^ 4 = (y ^ 2) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg y]
      have h6 : y ^ 6 ≤ (1 / 100 : ℝ) ^ 6 := by
        have : y ^ 6 = (y ^ 2) ^ 3 := by ring
        rw [this]
        calc (y ^ 2) ^ 3 ≤ ((1 / 100 : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg y) hs 3
          _ = (1 / 100 : ℝ) ^ 6 := by norm_num
      have hnum : 3409728 + 2007824 * y ^ 2 + 241244 * y ^ 4 + 2523 * y ^ 6 ≤
          18 * (21 * (399 / 100 : ℝ) ^ 7) := by
        norm_num at hs h4 h6 ⊢; linarith only [hs, h4, h6]
      have hmul : 3409728 + 2007824 * y ^ 2 + 241244 * y ^ 4 + 2523 * y ^ 6 ≤
          18 * (21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2)) := by
        linarith only [hnum, hden_lo]
      have hy8 : 0 ≤ y ^ 8 := pow_nonneg h0 8
      nlinarith only [hmul, hy8]
  have hz : e 0 = 0 := by dsimp only [e, P6]; norm_num
  constructor
  · exact nonneg_on_seg (by norm_num : (0 : ℝ) ≤ 1 / 100) hz hd (fun y hy => (hb y hy).1) hx hx1
  · have hnn := nonneg_on_seg (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (f := fun y => 2 * y ^ 9 - e y) (g := fun y => 18 * y ^ 8 - v y)
      (by norm_num [hz])
      (fun y hy => by
        convert ((hasDerivAt_pow 9 y).const_mul (2 : ℝ)).sub (hd y hy) using 1 <;>
          first | rfl | ring)
      (fun y hy => sub_nonneg.mpr (hb y hy).2) hx hx1
    dsimp only [e, P6] at hnn
    linarith only [hnn]

theorem phaseConst_eighth_order_bounds (n : ℕ) (hn : 100 ≤ n) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let u : ℝ := (n : ℝ) + 1 / 2
    5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) - 1 / (4 * (n : ℝ) ^ 8) ≤
      angleSum n - Real.log u - c ∧
    angleSum n - Real.log u - c ≤
      5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) := by
  intro d c u
  rw [angleSum_sub_phaseConst_eq n]
  let P6 (z : ℝ) := (5 / 24) * z ^ 2 - (19 / 192) * z ^ 4 + (755 / 8064) * z ^ 6
  have hP6_eq : P6 (1 / u) = 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) := by
    dsimp only [P6]; ring
  rw [← hP6_eq]
  have hstep (r : ℕ) :
      P6 (1 / (((n + r : ℕ) : ℝ) + 1 / 2)) - P6 (1 / (((n + r + 1 : ℕ) : ℝ) + 1 / 2)) -
        (1 / (4 * ((n + r : ℕ) : ℝ) ^ 8) - 1 / (4 * ((n + r + 1 : ℕ) : ℝ) ^ 8)) ≤
        d (1 / (((n + r : ℕ) : ℝ) + 1)) ∧
      d (1 / (((n + r : ℕ) : ℝ) + 1)) ≤
        P6 (1 / (((n + r : ℕ) : ℝ) + 1 / 2)) - P6 (1 / (((n + r + 1 : ℕ) : ℝ) + 1 / 2)) := by
    let m : ℕ := n + r
    have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 100 ≤ m by omega)
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    let v : ℝ := (m : ℝ) + 1
    have hv : 0 < v := by dsimp [v]; linarith
    have h1 : 1 / v ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hv (by norm_num : (0 : ℝ) < 100)]; dsimp [v]; linarith
    have hp1 : 2 * (1 / v) / (2 - 1 / v) = 1 / ((m : ℝ) + 1 / 2) := by
      have hd1 : 2 - 1 / v ≠ 0 := by linarith only [h1]
      have hd2 : (m : ℝ) + 1 / 2 ≠ 0 := by linarith
      rw [div_eq_div_iff hd1 hd2]; dsimp [v]; field_simp [hv.ne']; ring
    have hp2 : 2 * (1 / v) / (2 + 1 / v) = 1 / (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
      have hd1 : 2 + 1 / v ≠ 0 := by positivity
      have hd2 : ((m + 1 : ℕ) : ℝ) + 1 / 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2]; dsimp [v]; push_cast; field_simp [hv.ne']
    have hloc := local_bound_6 (by positivity : 0 ≤ 1 / v) h1
    dsimp only at hloc
    rw [hp1, hp2] at hloc
    have hinv := inv_pow_9_le (m : ℝ) hm0
    have h2inv : 2 * (1 / v) ^ 9 ≤ 1 / (4 * (m : ℝ) ^ 8) - 1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 8) := by
      have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have halg : (2 : ℝ) * (1 / (8 * (m : ℝ) ^ 8) - 1 / (8 * ((m : ℝ) + 1) ^ 8)) =
          1 / (4 * (m : ℝ) ^ 8) - 1 / (4 * ((m : ℝ) + 1) ^ 8) := by
        field_simp [hm0.ne', hm1.ne']; ring
      dsimp only [v]; push_cast
      linarith only [this, halg]
    dsimp only [P6, d, m, v] at hloc h2inv ⊢
    constructor <;> linarith only [hloc.1, hloc.2, h2inv]
  have hsum_tail : Summable (fun r : ℕ => d (1 / (((n + r : ℕ) : ℝ) + 1))) := by
    have h1 := (summable_nat_add_iff (f := fun r : ℕ => d (1 / ((r : ℝ) + 1))) n).mpr defect_summable
    refine h1.congr fun r => ?_
    simp [Nat.add_comm]
  have htend : Tendsto (fun N : ℕ => ∑ r ∈ range N, d (1 / (((n + r : ℕ) : ℝ) + 1)))
      atTop (𝓝 (∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1)))) :=
    hsum_tail.hasSum.tendsto_sum_nat
  have hadd_n : Tendsto (fun N : ℕ => n + N) atTop atTop :=
    (tendsto_add_atTop_nat n).congr (fun N => Nat.add_comm N n)
  have hP_zero : Tendsto (fun N : ℕ => P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (((n + N : ℕ) : ℝ) + 1 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (1 / 2 : ℝ)
          (tendsto_natCast_atTop_atTop.comp hadd_n))
    have hcont : ContinuousAt P6 0 := by dsimp only [P6]; fun_prop
    have hP0 : P6 0 = 0 := by dsimp only [P6]; norm_num
    have hcomp := hcont.tendsto.comp hinv
    rw [hP0] at hcomp
    exact hcomp
  have hR_zero : Tendsto (fun N : ℕ => (1 : ℝ) / (4 * ((n + N : ℕ) : ℝ) ^ 8)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((n + N : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hadd_n
    have hpow : Tendsto (fun N : ℕ => ((1 : ℝ) / 4) * ((1 : ℝ) / ((n + N : ℕ) : ℝ)) ^ 8) atTop (𝓝 0) := by
      simpa using (hinv.pow 8).const_mul ((1 : ℝ) / 4)
    refine hpow.congr fun N => ?_
    rw [one_div_pow]; ring
  have hpart_lo (N : ℕ) :
      P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)) -
        (1 / (4 * (n : ℝ) ^ 8) - 1 / (4 * ((n + N : ℕ) : ℝ) ^ 8)) ≤
        ∑ r ∈ range N, d (1 / (((n + r : ℕ) : ℝ) + 1)) := by
    induction N with
    | zero => simp [u]
    | succ N ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      have hs := (hstep N).1
      linarith only [ih, hs]
  have hpart_hi (N : ℕ) :
      ∑ r ∈ range N, d (1 / (((n + r : ℕ) : ℝ) + 1)) ≤
        P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)) := by
    induction N with
    | zero => simp [u]
    | succ N ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      have hs := (hstep N).2
      linarith only [ih, hs]
  constructor
  · have hlim : Tendsto (fun N : ℕ =>
        P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)) -
          (1 / (4 * (n : ℝ) ^ 8) - 1 / (4 * ((n + N : ℕ) : ℝ) ^ 8)))
        atTop (𝓝 (P6 (1 / u) - 1 / (4 * (n : ℝ) ^ 8))) := by
      simpa using ((tendsto_const_nhds.sub hP_zero).sub (tendsto_const_nhds.sub hR_zero))
    exact ge_of_tendsto' (htend.sub hlim) (fun N => sub_nonneg.mpr (hpart_lo N)) |> sub_nonneg.mp
  · have hlim : Tendsto (fun N : ℕ => P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)))
        atTop (𝓝 (P6 (1 / u))) := by
      simpa using (tendsto_const_nhds.sub hP_zero)
    exact ge_of_tendsto' (hlim.sub htend) (fun N => sub_nonneg.mpr (hpart_hi N)) |> sub_nonneg.mp

-- 4. Septic phase pinning, unique floor, and 2^256 lower bound for k >= 57

private lemma exp_cubic_bounds {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 ≤ Real.exp δ ∧
    Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg h0 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith only [h]
  · have hb := Real.exp_bound (x := δ) (n := 4) (by rw [abs_of_nonneg h0]; linarith) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb
    rw [abs_of_nonneg h0] at hb
    have hhi := (abs_le.mp hb).2
    have hcoeff : (5 : ℝ) / 96 ≤ 1 := by norm_num
    nlinarith only [hhi, hcoeff, pow_nonneg h0 4]

private lemma septic_poly_alg {u : ℝ} (hu : 0 < u) :
    let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
    u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) -
      (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) =
      4307 / (193536 * u ^ 7) - 230875 / (37158912 * u ^ 9) +
      4767709 / (2080899072 * u ^ 11) + 17124155 / (12485394432 * u ^ 13) -
      10830475 / (24970788864 * u ^ 15) + 430368875 / (3146319396864 * u ^ 17) := by
  intro δ₀; dsimp only [δ₀]; field_simp [hu.ne']; ring

private lemma septic_R_bound {u nR : ℝ} (hn_pos : 0 < nR) (hu_pos : 0 < u)
    (hu_ge : nR ≤ u) (hu2_big : (1000 : ℝ) ≤ u ^ 2) :
    let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
    0 ≤ u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) -
        (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) ∧
      u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) -
        (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) ≤
        1 / (20 * nR ^ 7) := by
  intro δ₀
  rw [septic_poly_alg hu_pos]
  have hu7 : nR ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ hn_pos.le hu_ge 7
  have hu9_le : 230875 / (37158912 * u ^ 9) ≤ 4307 / (193536 * u ^ 7) / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 : u ^ 9 = u ^ 7 * u ^ 2 := by ring
    nlinarith only [hu2_big, h9, pow_pos hu_pos 7]
  have hu15_le : 10830475 / (24970788864 * u ^ 15) ≤ 17124155 / (12485394432 * u ^ 13) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h15 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
    nlinarith only [hu2_big, h15, pow_pos hu_pos 13]
  have hu11_le : 4767709 / (2080899072 * u ^ 11) ≤ 1 / (1000 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h11 : u ^ 11 = u ^ 7 * u ^ 4 := by ring
    have hu4 : (1000 : ℝ) ≤ u ^ 4 := by
      have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      nlinarith only [hu2_big, this]
    nlinarith only [hu4, h11, pow_pos hu_pos 7]
  have hu13_le : 17124155 / (12485394432 * u ^ 13) ≤ 1 / (1000 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h13 : u ^ 13 = u ^ 7 * u ^ 6 := by ring
    have hu6 : (1000 : ℝ) ≤ u ^ 6 := by
      have : u ^ 6 = u ^ 2 * u ^ 2 * u ^ 2 := by ring
      nlinarith only [hu2_big, this]
    nlinarith only [hu6, h13, pow_pos hu_pos 7]
  have hu17_le : 430368875 / (3146319396864 * u ^ 17) ≤ 1 / (1000 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h17 : u ^ 17 = u ^ 7 * (u ^ 2) ^ 5 := by ring
    have hu10 : (1000 : ℝ) ≤ (u ^ 2) ^ 5 := by
      have h1 : (1000 : ℝ) ^ 5 ≤ (u ^ 2) ^ 5 := pow_le_pow_left₀ (by norm_num) hu2_big 5
      linarith only [h1, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 5 by norm_num]
    nlinarith only [hu10, h17, pow_pos hu_pos 7]
  have h7_le : 4307 / (193536 * u ^ 7) ≤ 1 / (40 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_pos hu_pos 7]
  have hsum_u : 1 / (40 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) ≤
      1 / (20 * nR ^ 7) := by
    have h1 : 1 / (40 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) =
        7 / (250 * u ^ 7) := by ring
    rw [h1]
    have h2 : 7 / (250 * u ^ 7) ≤ 7 / (250 * nR ^ 7) := by gcongr
    have h3 : (7 : ℝ) / (250 * nR ^ 7) ≤ 1 / (20 * nR ^ 7) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    exact h2.trans h3
  constructor
  · have p1 : (0 : ℝ) ≤ 4767709 / (2080899072 * u ^ 11) := by positivity
    have p2 : (0 : ℝ) ≤ 430368875 / (3146319396864 * u ^ 17) := by positivity
    have p3 : (0 : ℝ) ≤ 4307 / (193536 * u ^ 7) / 2 := by positivity
    linarith only [hu9_le, hu15_le, p1, p2, p3]
  · have p1 : (0 : ℝ) ≤ 230875 / (37158912 * u ^ 9) := by positivity
    have p2 : (0 : ℝ) ≤ 10830475 / (24970788864 * u ^ 15) := by positivity
    linarith only [h7_le, hu11_le, hu13_le, hu17_le, hsum_u, p1, p2]

theorem phase_septic_pin {n : ℕ} {k : ℤ} {m : ℤ} (hn : 2 ^ 128 < n)
    (hmb : 2 ^ (n / 8) ≤ m.natAbs)
    (hang : angleSum n - (k : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ))) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let t := Real.exp ((k : ℝ) * Real.pi - c)
    let u : ℝ := (n : ℝ) + 1 / 2
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5))| < 1 / (n : ℝ) ^ 7 := by
  intro d c t u
  have hn1000_nat : 1000 ≤ n := le_trans (by decide : 1000 ≤ 2 ^ 128) hn.le
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1000]
  have hu_pos : (0 : ℝ) < u := by dsimp only [u]; positivity
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_lt : u < 2 * (n : ℝ) := by dsimp only [u]; linarith only [hn1000]
  have hm8 : 16 * n ^ 8 ≤ m.natAbs := (exp_ge_sixteen_pow8 hn).trans hmb
  have hmR : 16 * (n : ℝ) ^ 8 ≤ |(m : ℝ)| := by
    have h1 : (16 * (n : ℤ) ^ 8) ≤ |m| := by rw [← Int.natCast_natAbs]; exact_mod_cast hm8
    exact_mod_cast h1
  have hangle : |angleSum n - (k : ℝ) * Real.pi| ≤ 1 / |(m : ℝ)| := by
    rw [hang]; simpa only [abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))
  have hdist : |angleSum n - (k : ℝ) * Real.pi| ≤ 1 / (16 * (n : ℝ) ^ 8) :=
    hangle.trans (one_div_le_one_div_of_le (by positivity) hmR)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
  obtain ⟨hT_lo, hT_hi⟩ := phaseConst_eighth_order_bounds n (by omega)
  dsimp only at hT_lo hT_hi
  let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
  let δ : ℝ := (k : ℝ) * Real.pi - c - Real.log u
  have hδ_lo : δ₀ - 5 / (16 * (n : ℝ) ^ 8) ≤ δ := by
    dsimp only [δ, δ₀, u]
    have hcomb : 1 / (4 * (n : ℝ) ^ 8) + 1 / (16 * (n : ℝ) ^ 8) = 5 / (16 * (n : ℝ) ^ 8) := by ring
    linarith only [hT_lo, hd_hi, hcomb]
  have hδ_hi : δ ≤ δ₀ + 1 / (16 * (n : ℝ) ^ 8) := by
    dsimp only [δ, δ₀, u]
    linarith only [hT_hi, hd_lo]
  have hu2_big : (1000 : ℝ) ≤ u ^ 2 := by nlinarith only [hn1000, hu_ge]
  have hn2_big : (1000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1000]
  have hn4_big : (1000 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    nlinarith only [hn2_big, h4]
  have hn6_big : (1000 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have h6 : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
    nlinarith only [hn2_big, hn4_big, h6]
  have hδ0_pos : 1 / (5 * u ^ 2) ≤ δ₀ := by
    dsimp only [δ₀]
    have h6nn : (0 : ℝ) ≤ 755 / (8064 * u ^ 6) := by positivity
    have h1 : 1 / (5 * u ^ 2) ≤ 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have he : (1 / (5 * u ^ 2) + 19 / (192 * u ^ 4)) * (24 * u ^ 2) = 24 / 5 + 19 / (8 * u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [he]
      have h2 : 19 / (8 * u ^ 2) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu2_big]
      linarith only [h2]
    linarith only [h1, h6nn]
  have hδ0_le : δ₀ ≤ 5 / (24 * u ^ 2) := by
    dsimp only [δ₀]
    have hsub : 755 / (8064 * u ^ 6) ≤ 19 / (192 * u ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : u ^ 6 = u ^ 4 * u ^ 2 := by ring
      nlinarith only [hu2_big, h6, pow_pos hu_pos 4]
    linarith only [hsub]
  have hδ_pos : 0 ≤ δ := by
    have h1 : 5 / (16 * (n : ℝ) ^ 8) ≤ 1 / (5 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hu2 : u ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hu_lt, hu_pos]
      have h8 : (n : ℝ) ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
      nlinarith only [hu2, hn6_big, h8, sq_nonneg (n : ℝ)]
    linarith only [hδ_lo, hδ0_pos, h1]
  have hδ_le_q : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 1 / (16 * (n : ℝ) ^ 8) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : (n : ℝ) ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
      nlinarith only [hn6_big, h8, sq_nonneg (n : ℝ)]
    have hsum : 5 / (24 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) := by ring
    linarith only [hδ_hi, hδ0_le, h1, h2, hsum]
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hn2_big]
    linarith only [hδ_le_q, h1]
  have ht_eq : t = u * Real.exp δ := by
    dsimp only [t, δ]
    rw [Real.exp_sub ((k : ℝ) * Real.pi - c), Real.exp_log hu_pos,
      mul_div_cancel₀ _ hu_pos.ne']
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_cubic_bounds hδ_pos hδ_le_half
  have hδ0_le_q : δ₀ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : (5 : ℝ) / (24 * (n : ℝ) ^ 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hn2_big]
    linarith only [hδ0_le, h1, h2]
  have hδ0_le_half : δ₀ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hn2_big]
    linarith only [hδ0_le_q, h1]
  have hδ0_nn : 0 ≤ δ₀ := le_trans (by positivity) hδ0_pos
  have hdif_abs : |δ - δ₀| ≤ 5 / (16 * (n : ℝ) ^ 8) := by
    rw [abs_le]
    constructor
    · linarith only [hδ_lo]
    · have : (1 : ℝ) / (16 * (n : ℝ) ^ 8) ≤ 5 / (16 * (n : ℝ) ^ 8) := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hδ_hi, this]
  have hsum_d : δ + δ₀ ≤ 1 := by linarith only [hδ_le_half, hδ0_le_half]
  have hquad_d : δ ^ 2 + δ * δ₀ + δ₀ ^ 2 ≤ 1 := by nlinarith only [hδ_pos, hδ0_nn, hδ_le_half, hδ0_le_half]
  have hu_poly : u * |(δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)| ≤
      13 / (16 * (n : ℝ) ^ 7) := by
    have hsum_tight : δ + δ₀ ≤ 1 / 2 := by
      have h1 : 1 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) = 1 / (2 * (n : ℝ) ^ 2) := by ring
      have h2 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
      linarith only [hδ_le_q, hδ0_le_q, h1, h2]
    have hquad_tight : δ ^ 2 + δ * δ₀ + δ₀ ^ 2 ≤ 3 / 16 := by
      have hq1 : δ ≤ 1 / 4 := by
        have : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
        linarith only [hδ_le_q, this]
      have hq2 : δ₀ ≤ 1 / 4 := by
        have : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
        linarith only [hδ0_le_q, this]
      nlinarith only [hδ_pos, hδ0_nn, hq1, hq2]
    have hfac : (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) =
        (δ - δ₀) * (1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) := by ring
    rw [hfac, abs_mul]
    have hpos_m : 0 ≤ 1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 := by
      nlinarith only [hδ_pos, hδ0_nn]
    rw [abs_of_nonneg hpos_m]
    have hle_m : 1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 ≤ 13 / 10 := by
      linarith only [hsum_tight, hquad_tight]
    have hstep1 : |δ - δ₀| * (1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) ≤
        (5 / (16 * (n : ℝ) ^ 8)) * (13 / 10) :=
      mul_le_mul hdif_abs hle_m hpos_m (by positivity)
    have hstep2 : u * ((5 / (16 * (n : ℝ) ^ 8)) * (13 / 10)) ≤
        (2 * (n : ℝ)) * ((5 / (16 * (n : ℝ) ^ 8)) * (13 / 10)) :=
      mul_le_mul_of_nonneg_right hu_lt.le (by positivity)
    have hstep3 : (2 * (n : ℝ)) * ((5 / (16 * (n : ℝ) ^ 8)) * (13 / 10)) =
        13 / (16 * (n : ℝ) ^ 7) := by
      have : (n : ℝ) ^ 8 = (n : ℝ) * (n : ℝ) ^ 7 := by ring
      rw [this]; field_simp [hn_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left hstep1 hu_pos.le).trans (hstep2.trans_eq hstep3)
  have hu_mul_lo : -(13 / (16 * (n : ℝ) ^ 7)) ≤
      u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) := by
    have h1 := (abs_le.mp (by rw [← abs_of_pos hu_pos, ← abs_mul] at hu_poly; exact hu_poly)).1
    exact h1
  have hu_mul_hi : u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) ≤
      13 / (16 * (n : ℝ) ^ 7) := by
    have h1 := (abs_le.mp (by rw [← abs_of_pos hu_pos, ← abs_mul] at hu_poly; exact hu_poly)).2
    exact h1
  have huδ4 : u * δ ^ 4 ≤ 1 / (16 * (n : ℝ) ^ 7) := by
    have hδ4 : δ ^ 4 ≤ (1 / (4 * (n : ℝ) ^ 2)) ^ 4 := pow_le_pow_left₀ hδ_pos hδ_le_q 4
    have h1 : u * δ ^ 4 ≤ (2 * (n : ℝ)) * (1 / (4 * (n : ℝ) ^ 2)) ^ 4 :=
      mul_le_mul hu_lt.le hδ4 (pow_nonneg hδ_pos 4) (by positivity)
    have h2 : (2 * (n : ℝ)) * (1 / (4 * (n : ℝ) ^ 2)) ^ 4 = 1 / (128 * (n : ℝ) ^ 7) := by
      field_simp [hn_pos.ne']; ring
    have h3 : (1 : ℝ) / (128 * (n : ℝ) ^ 7) ≤ 1 / (16 * (n : ℝ) ^ 7) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    exact (h1.trans_eq h2).trans h3
  have hR_bound := septic_R_bound hn_pos hu_pos hu_ge hu2_big
  dsimp only at hR_bound
  have hlower : u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) - 1 / (n : ℝ) ^ 7 < t := by
    have h1 : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6) ≤ t := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_lo hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) +
        u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) := by ring
    have hsum : 13 / (16 * (n : ℝ) ^ 7) < 1 / (n : ℝ) ^ 7 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    linarith only [h1, hsplit, hu_mul_lo, hR_bound.1, hsum]
  have hupper : t < u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) + 1 / (n : ℝ) ^ 7 := by
    have h1 : t ≤ u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4) := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_hi hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) +
        u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) + u * δ ^ 4 := by ring
    have hsum : 13 / (16 * (n : ℝ) ^ 7) + 1 / (16 * (n : ℝ) ^ 7) + 1 / (20 * (n : ℝ) ^ 7) < 1 / (n : ℝ) ^ 7 := by
      have hcomb : 13 / (16 * (n : ℝ) ^ 7) + 1 / (16 * (n : ℝ) ^ 7) + 1 / (20 * (n : ℝ) ^ 7) =
          37 / (40 * (n : ℝ) ^ 7) := by ring
      rw [hcomb, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    linarith only [h1, hsplit, hu_mul_hi, huδ4, hR_bound.2, hsum]
  rw [abs_lt]
  constructor <;> linarith only [hlower, hupper]

theorem floor_eq_of_septic {n : ℕ} {t : ℝ} (hn : 1000 ≤ n)
    (hpin : |t - (((n : ℝ) + 1 / 2) + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7) :
    ⌊t⌋₊ = n := by
  set u : ℝ := (n : ℝ) + 1 / 2
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_ge : (1000 : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_pos : (0 : ℝ) < u := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hpin
  have h1 : 5 / (24 * u) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hu_ge]
  have h2 : 89 / (1152 * u ^ 3) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ u ^ 3 := by
      have : (1000 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ge 3
      linarith only [this, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 3 by norm_num]
    linarith only [this]
  have h3 : 43265 / (580608 * u ^ 5) < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ u ^ 5 := by
      have : (1000 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu_ge 5
      linarith only [this, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 5 by norm_num]
    linarith only [this]
  have h4 : 1 / (n : ℝ) ^ 7 < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ (n : ℝ) ^ 7 := by
      have : (1000 : ℝ) ^ 7 ≤ (n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hn1000 7
      linarith only [this, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 7 by norm_num]
    linarith only [this]
  have hpos1 : 0 ≤ 5 / (24 * u) := by positivity
  have hpos2 : 0 ≤ 89 / (1152 * u ^ 3) := by positivity
  have hpos3 : 0 ≤ 43265 / (580608 * u ^ 5) := by positivity
  have hge : (n : ℝ) ≤ t := by dsimp only [u] at hl; linarith only [hl, h2, h4, hpos1, hpos3]
  have hlt : t < (n : ℝ) + 1 := by dsimp only [u] at hu; linarith only [hu, h1, h3, h4, hpos2]
  exact (Nat.floor_eq_iff (by linarith)).mpr ⟨hge, hlt⟩

theorem quintic_of_septic {n : ℕ} {t : ℝ} (hn : 1000 ≤ n)
    (hpin : |t - (((n : ℝ) + 1 / 2) + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7) :
    |t - (((n : ℝ) + 1 / 2) + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 := by
  set u : ℝ := (n : ℝ) + 1 / 2
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hn5 : (n : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hn_pos.le hu_ge 5
  have h5 : 43265 / (580608 * u ^ 5) ≤ 1 / (2 * (n : ℝ) ^ 5) := by
    have h1 : 43265 / (580608 * u ^ 5) ≤ 43265 / (580608 * (n : ℝ) ^ 5) := by gcongr
    have h2 : 43265 / (580608 * (n : ℝ) ^ 5) ≤ 1 / (2 * (n : ℝ) ^ 5) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 5]
    exact h1.trans h2
  have h7 : 1 / (n : ℝ) ^ 7 < 1 / (2 * (n : ℝ) ^ 5) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h7eq : (n : ℝ) ^ 7 = (n : ℝ) ^ 5 * (n : ℝ) ^ 2 := by ring
    have hn2 : (1000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1000]
    nlinarith only [h7eq, hn2, pow_pos hn_pos 5]
  obtain ⟨hl, hu⟩ := abs_lt.mp hpin
  have hpos5 : 0 ≤ 43265 / (580608 * u ^ 5) := by positivity
  have hhalf : 1 / (2 * (n : ℝ) ^ 5) + 1 / (2 * (n : ℝ) ^ 5) = 1 / (n : ℝ) ^ 5 := by ring
  rw [abs_lt]
  constructor <;> linarith only [hl, hu, h5, h7, hpos5, hhalf]

theorem n_gt_two_pow_256 {k : ℕ} (hk : 57 ≤ k) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 256 < ⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ := by
  intro d c
  obtain ⟨hw_lo, hw_hi⟩ := ArctanDeepPhase.phase_window_44 160 (by decide)
  obtain ⟨h8_lo, h8_hi⟩ := phaseConst_eighth_order_bounds 160 (by decide)
  dsimp only at h8_lo h8_hi
  have hc_hi : c ≤ 31 / 100 := by
    have h1 : (30164032046753319788753165779689654065989979 : ℝ) / 10 ^ 44 +
        1 / (4 * (160 : ℝ) ^ 2) ≤ 31 / 100 := by norm_num
    have h2 : (0 : ℝ) ≤ 5 / (24 * ((160 : ℝ) + 1 / 2) ^ 2) -
        19 / (192 * ((160 : ℝ) + 1 / 2) ^ 4) +
        755 / (8064 * ((160 : ℝ) + 1 / 2) ^ 6) - 1 / (4 * (160 : ℝ) ^ 8) := by norm_num
    linarith only [hw_hi, h8_lo, h1, h2]
  have hkR : (57 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hln2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have harg : Real.log ((2 : ℝ) ^ 257) < (k : ℝ) * Real.pi - c := by
    rw [Real.log_pow]
    have h257 : ((257 : ℕ) : ℝ) = 257 := by norm_num
    rw [h257]
    have hkpi : 57 * 3.1415 < (k : ℝ) * Real.pi := by nlinarith only [hkR, hpi]
    linarith only [hkpi, hc_hi, hln2]
  have hexp : ((2 ^ 257 : ℕ) : ℝ) < Real.exp ((k : ℝ) * Real.pi - c) := by
    have h1 := Real.exp_lt_exp.mpr harg
    rw [Real.exp_log (by positivity)] at h1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
  have hle : 2 ^ 257 ≤ ⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ :=
    Nat.le_floor hexp.le
  have hlt : 2 ^ 256 < 2 ^ 257 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 256 < 257)
  exact hlt.trans_le hle

-- 5. Arithmetic invariants: 2-adic valuations, 2n-smoothness, kernel, and inert congruences

lemma omega_eq_prod (n : ℕ) : omega n = ∏ j ∈ Icc 1 n, (1 + j ^ 2) := by
  induction n with
  | zero => simp [omega, A, B, gaussProd]
  | succ n ih =>
    have hp : gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
      unfold gaussProd; rw [prod_Icc_succ_top (by omega)]
    have hZ : (A (n + 1)) ^ 2 + (B (n + 1)) ^ 2 =
        (A n ^ 2 + B n ^ 2) * (1 + ((n + 1 : ℕ) : ℤ) ^ 2) := by
      simp only [A, B, hp, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    have hN : omega (n + 1) = omega n * (1 + (n + 1) ^ 2) := by
      have hcast : ((omega (n + 1) : ℕ) : ℤ) = ((omega n * (1 + (n + 1) ^ 2) : ℕ) : ℤ) := by
        simp only [omega, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Int.natAbs_sq]
        exact hZ
      exact_mod_cast hcast
    rw [hN, ih, prod_Icc_succ_top (by omega)]

lemma omega_pos (n : ℕ) : 0 < omega n := by
  rw [omega_eq_prod]
  exact Finset.prod_pos fun j _ => by positivity

private lemma val_two_one_add_sq_nat (j : ℕ) :
    (1 + j ^ 2).factorization 2 = j % 2 := by
  have hne : 1 + j ^ 2 ≠ 0 := by positivity
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hodd : ¬ 2 ∣ (1 + (r + r) ^ 2) := by
      intro ⟨q, hq⟩
      have : 1 + (r + r) ^ 2 = 2 * (2 * r ^ 2) + 1 := by ring
      omega
    have hmod : (r + r) % 2 = 0 := by omega
    rw [hmod]
    exact Nat.factorization_eq_zero_of_not_dvd hodd
  · have hdiv : 2 ∣ 1 + (2 * r + 1) ^ 2 := by
      refine ⟨2 * r ^ 2 + 2 * r + 1, ?_⟩; ring
    have hndiv : ¬ 2 ^ 2 ∣ 1 + (2 * r + 1) ^ 2 := by
      intro ⟨q, hq⟩
      have : (1 + (2 * r + 1) ^ 2) % 4 = 2 := by
        have : 1 + (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 2 := by ring
        omega
      omega
    have hmod : (2 * r + 1) % 2 = 1 := by omega
    rw [hmod]
    have hge : 1 ≤ (1 + (2 * r + 1) ^ 2).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp (by simpa using hdiv)
    have hlt : (1 + (2 * r + 1) ^ 2).factorization 2 < 2 := by
      by_contra h
      exact hndiv ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr (by omega))
    omega

lemma val_two_omega (n : ℕ) : (omega n).factorization 2 = (n + 1) / 2 := by
  induction n with
  | zero => simp [omega, A, B, gaussProd]
  | succ n ih =>
    have h1 : omega (n + 1) = omega n * (1 + (n + 1) ^ 2) := by
      rw [omega_eq_prod, omega_eq_prod, prod_Icc_succ_top (by omega)]
    rw [h1, Nat.factorization_mul (omega_pos n).ne' (by positivity), Finsupp.add_apply, ih,
      val_two_one_add_sq_nat (n + 1)]
    omega

theorem val_two_A_and_m {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    (A n).natAbs.factorization 2 = (n + 1) / 4 ∧
    (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2 := by
  have hom_eq : omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    have hcast : ((omega n : ℕ) : ℤ) = (((A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) : ℕ) : ℤ) := by
      simp only [omega, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Int.natAbs_sq, hm]
      ring
    exact_mod_cast hcast
  have hA_ne : (A n).natAbs ≠ 0 := by
    intro h0
    have hpos := omega_pos n
    rw [hom_eq, h0] at hpos
    simp at hpos
  have hv := val_two_omega n
  rw [hom_eq, Nat.factorization_mul (pow_ne_zero 2 hA_ne) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
  have hm_val : (1 + m.natAbs ^ 2).factorization 2 = m.natAbs % 2 := val_two_one_add_sq_nat m.natAbs
  have hlt2 : (1 + m.natAbs ^ 2).factorization 2 < 2 := by omega
  constructor <;> omega

private lemma eval_gauss_zmod {p : ℕ} (n : ℕ) (r : ZMod p) (hr : r * r = -1) :
    (A n : ZMod p) + (B n : ZMod p) * r = ∏ j ∈ Icc 1 n, (1 + (j : ZMod p) * r) := by
  let φ : GaussianInt →+* ZMod p :=
    Zsqrtd.lift ⟨r, by simpa only [Int.cast_neg, Int.cast_one] using hr⟩
  change φ (gaussProd n) = _
  rw [gaussProd, map_prod]
  apply prod_congr rfl
  intro j _
  change ((1 : ℤ) : ZMod p) + ((j : ℤ) : ZMod p) * r = _
  simp

theorem A_smooth_split {n : ℕ} {m : ℤ} (hm : B n = A n * m) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ (A n).natAbs) :
    p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n) := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  right
  let _ : Fact p.Prime := ⟨hp⟩
  have hpA : (p : ℤ) ∣ A n := Int.natCast_dvd.mpr hdvd
  have hpB : (p : ℤ) ∣ B n := hm ▸ dvd_mul_of_dvd_left hpA m
  have hp_om : p ∣ omega n := by
    have h1 : (p : ℤ) ∣ A n ^ 2 + B n ^ 2 := dvd_add (dvd_pow hpA (by decide)) (dvd_pow hpB (by decide))
    have h2 : ((omega n : ℕ) : ℤ) = A n ^ 2 + B n ^ 2 := by
      simp only [omega, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
    exact_mod_cast (h2 ▸ h1)
  rw [omega_eq_prod] at hp_om
  obtain ⟨j0, _, hj0⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp_om
  have hsq_ex : ∃ r : ZMod p, r ^ 2 = -1 := by
    refine ⟨(j0 : ZMod p), ?_⟩
    have h0 : ((1 + j0 ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (1 + j0 ^ 2) p).mpr hj0
    push_cast at h0
    linear_combination h0
  have hp_mod4 : p % 4 = 1 := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp (by
      obtain ⟨r, hr⟩ := hsq_ex; exact ⟨r, by rw [← sq]; exact hr.symm⟩)
    omega
  refine ⟨hp_mod4, ?_⟩
  obtain ⟨r, hr⟩ := hsq_ex
  have hrr : r * r = -1 := by simpa only [sq] using hr
  have hAz : (A n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpA
  have hBz : (B n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpB
  have hprod1 : ∏ j ∈ Icc 1 n, (1 + (j : ZMod p) * r) = 0 := by
    rw [← eval_gauss_zmod n r hrr, hAz, hBz]; simp
  have hprod2 : ∏ j ∈ Icc 1 n, (1 + (j : ZMod p) * (-r)) = 0 := by
    rw [← eval_gauss_zmod n (-r) (by simpa only [neg_mul_neg] using hrr), hAz, hBz]; simp
  obtain ⟨a, ha, ha0⟩ := Finset.prod_eq_zero_iff.mp hprod1
  obtain ⟨b, hb, hb0⟩ := Finset.prod_eq_zero_iff.mp hprod2
  obtain ⟨ha1, han⟩ := mem_Icc.mp ha
  obtain ⟨hb1, hbn⟩ := mem_Icc.mp hb
  have hsum0 : ((a + b : ℕ) : ZMod p) = 0 := by
    have h1 : ((a : ZMod p) + (b : ZMod p)) * r = 0 := by
      have : (1 + (a : ZMod p) * r) - (1 + (b : ZMod p) * (-r)) = ((a : ZMod p) + (b : ZMod p)) * r := by ring
      rw [← this, ha0, hb0, sub_self]
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hrr
      have : (1 : ZMod p) = 0 := by linear_combination hrr
      exact one_ne_zero this
    rw [Nat.cast_add]
    exact (mul_eq_zero.mp h1).resolve_right hr0
  have hd_ab : p ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) p).mp hsum0
  have hle_ab : p ≤ a + b := Nat.le_of_dvd (by omega) hd_ab
  omega

private lemma nat_prod_primes_dvd (s : Finset ℕ) {m : ℕ}
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp_s =>
        (Nat.coprime_primes ha_p (hp p (Finset.mem_insert_of_mem hp_s))).mpr (fun heq => ha (heq ▸ hp_s))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (fun p h => hp p (Finset.mem_insert_of_mem h)) (fun p h => hd p (Finset.mem_insert_of_mem h)))

theorem kernel_dvd_one_add_sq {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    (kernel n : ℤ) ∣ 1 + m ^ 2 := by
  have hom_eq : omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    have hcast : ((omega n : ℕ) : ℤ) = (((A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) : ℕ) : ℤ) := by
      simp only [omega, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Int.natAbs_sq, hm]
      ring
    exact_mod_cast hcast
  have hA_ne : (A n).natAbs ≠ 0 := by
    intro h0
    have hpos := omega_pos n
    rw [hom_eq, h0] at hpos
    simp at hpos
  have hker_nat : kernel n ∣ 1 + m.natAbs ^ 2 := by
    unfold kernel
    apply nat_prod_primes_dvd
    · intro p hp
      exact Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    · intro p hp
      obtain ⟨hpf, hodd⟩ := mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have hv : (omega n).factorization p = 2 * (A n).natAbs.factorization p + (1 + m.natAbs ^ 2).factorization p := by
        rw [hom_eq, Nat.factorization_mul (pow_ne_zero 2 hA_ne) (by positivity), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hv_pos : 0 < (1 + m.natAbs ^ 2).factorization p := by
        obtain ⟨t, ht⟩ := hodd
        omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization hpp (by positivity)).mpr hv_pos |> fun h => by
        simpa using h
  have hcast : ((kernel n : ℕ) : ℤ) ∣ ((1 + m.natAbs ^ 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hker_nat
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Int.natAbs_sq] using hcast

theorem inert_sqfree_congr {n q : ℕ} {m : ℤ} (hm : B n = A n * m)
    (_hq0 : 0 < q) (hsq : Squarefree q) (hinert : ∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) :
    (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q) := by
  have hdvd_q : (q : ℤ) ∣ A (n % q) * m - B (n % q) := by
    have hprod_eq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
    have hnat : q ∣ (A (n % q) * m - B (n % q)).natAbs := by
      suffices h : (∏ p ∈ q.primeFactors, p) ∣ (A (n % q) * m - B (n % q)).natAbs by
        rwa [hprod_eq] at h
      apply nat_prod_primes_dvd
      · intro p hp
        exact Nat.prime_of_mem_primeFactors hp
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
        have hp3 : p % 4 = 3 := hinert p hpp hpq
        let _ : Fact p.Prime := ⟨hpp⟩
        obtain ⟨hAp, hBp⟩ := ArctanCert.Periodic.inert_block hpp hp3
        obtain ⟨hAn, hBn⟩ := ArctanCert.Periodic.coordinates_mod hBp n
        obtain ⟨hAq, hBq⟩ := ArctanCert.Periodic.coordinates_mod hBp (n % q)
        have hmod_eq : (n % q) % p = n % p := Nat.mod_mod_of_dvd n hpq
        rw [hmod_eq] at hAq hBq
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have := Nat.le_of_dvd (by decide) hd2
          omega
        have hpow_ne : (A p : ZMod p) ^ (n / p) ≠ 0 := by rw [hAp]; exact pow_ne_zero _ h2ne
        have hBnm : (B n : ZMod p) = (A n : ZMod p) * (m : ZMod p) := by
          simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod p)) hm
        have hrem_eq : (A (n % p) : ZMod p) * (m : ZMod p) = (B (n % p) : ZMod p) := by
          have h1 : (A p : ZMod p) ^ (n / p) * ((A (n % p) : ZMod p) * (m : ZMod p) - (B (n % p) : ZMod p)) = 0 := by
            linear_combination hBnm.symm - hAn * (m : ZMod p) + hBn
          have h2 := (mul_eq_zero.mp h1).resolve_left hpow_ne
          exact sub_eq_zero.mp h2
        have hz : ((A (n % q) * m - B (n % q) : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [hAq, hBq]
          linear_combination (A p : ZMod p) ^ (n % q / p) * hrem_eq
        exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    exact Int.natCast_dvd.mpr hnat
  have hz : ((A (n % q) * m - B (n % q) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_q
  push_cast at hz
  exact sub_eq_zero.mp hz

end ArctanH3Deep

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1

open Arxiv.«2607.05739»

/-- Finite exclusion of the 28 even half-period crossings 29 <= k <= 56
(covering all odd indices in 2^128 < n <= 2^256). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 29 ≤ k → k ≤ 56 →
    let t := Real.exp ((k : ℝ) * Real.pi - c)
    let n := ⌊t⌋₊
    Odd n →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 →
    False

/-- Sharpened deep tail above 2^256 (k >= 57) with unique floor pinning,
septic-precision phase asymptotics, exact 2-adic valuations, 2n-smooth split-prime
factorization of A n, squarefree kernel divisibility, and squarefree inert-modulus
quotient congruences. -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 57 ≤ k →
    let t := Real.exp ((k : ℝ) * Real.pi - c)
    let n := ⌊t⌋₊
    2 ^ 256 < n →
    Odd n →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    (A n).natAbs.factorization 2 = (n + 1) / 4 →
    (∀ p : ℕ, p.Prime → p ∣ (A n).natAbs → p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n)) →
    ∀ m : ℤ, 2 ^ (n / 8) ≤ m.natAbs → |m| ≤ 2 * (n.factorial : ℤ) →
      angleSum n - (k : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ)) →
      (kernel n : ℤ) ∣ 1 + m ^ 2 →
      (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2 →
      (∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n + a < p → p ∣ 1 + a ^ 2 →
        (m : ZMod p) = (a : ZMod p)) →
      (∀ q : ℕ, 0 < q → Squarefree q → (∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) →
        (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q)) →
      B n ≠ A n * m

theorem main : H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1.H3 := by
  intro mid deep n hn128 hodd hinert S w m k hk29 hexp hmb _ hsigned x hxl hxu hm
  dsimp only [x] at hxl hxu
  have hmbig : 4 ≤ |m| := by
    have h1 : 4 ≤ 2 ^ (n / 8) := by
      change 2 ^ 2 ≤ 2 ^ (n / 8)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (4 : ℤ) ≤ (m.natAbs : ℤ) := by exact_mod_cast (h1.trans hexp)
    rwa [Int.natCast_natAbs] at h2
  have hang := ArctanH3Deep.exact_angle_eq hn128 hm hmbig hxl hxu
  let kN : ℕ := k.toNat
  have hkN_eq : (kN : ℤ) = k := by dsimp only [kN]; omega
  have hkN_R : (kN : ℝ) = (k : ℝ) := by exact_mod_cast hkN_eq
  have hseptic := ArctanH3Deep.phase_septic_pin hn128 hexp hang
  dsimp only at hseptic
  rw [← hkN_R] at hseptic
  have hn1000 : 1000 ≤ n := le_trans (by decide : 1000 ≤ 2 ^ 128) hn128.le
  have hfloor := ArctanH3Deep.floor_eq_of_septic hn1000 hseptic
  by_cases hk56 : kN ≤ 56
  · have hquintic := ArctanH3Deep.quintic_of_septic hn1000 hseptic
    apply mid kN (by omega) hk56
    · dsimp only; rwa [hfloor]
    · dsimp only; rwa [hfloor]
  · have hk57 : 57 ≤ kN := by omega
    have hn256 := ArctanH3Deep.n_gt_two_pow_256 hk57
    dsimp only at hn256
    rw [hfloor] at hn256
    obtain ⟨hvA, hvm⟩ := ArctanH3Deep.val_two_A_and_m hm
    have hker := ArctanH3Deep.kernel_dvd_one_add_sq hm
    have hsmooth : ∀ p : ℕ, p.Prime → p ∣ (A n).natAbs → p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n) :=
      fun _ hp hd => ArctanH3Deep.A_smooth_split hm hp hd
    have hcongr : ∀ q : ℕ, 0 < q → Squarefree q → (∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) →
        (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q) :=
      fun _ hq0 hsq hi => ArctanH3Deep.inert_sqfree_congr hm hq0 hsq hi
    have hangN : angleSum n - (kN : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ)) := by
      rwa [hkN_R]
    have hres := deep kN hk57
    dsimp only at hres
    rw [hfloor] at hres
    exact hres hn256 hodd hseptic hinert hvA hsmooth m hexp hmb hangN hker hvm hsigned hcongr hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1

