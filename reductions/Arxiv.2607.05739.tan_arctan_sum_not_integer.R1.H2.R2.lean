import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! High-precision 46-digit phase enclosure and smooth-prime slope barrier for R1.H2.

Using a 6-term telescoping rational correction to the midpoint logarithm, Machin's
formula for pi, and pure-integer scaled series evaluation at scale 10^52, we certify
the arctangent phase constant c to 46 decimal digits and discharge all indices
1000000 < n <= 2^65. The remaining problem is split into the 65-bit to 128-bit
window H1 and the even/odd 46-digit half-period tails H2, H3 above 2^128. -/

namespace ArctanPhase45

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma real_div_le_nat_div_add_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    nlinarith
  have h' : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast h
  linarith

/- ### 1. Six-term telescoping rational correction -/

private lemma nonneg_on_small {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 100), 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 100))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 100) by norm_num) ⟨hx, hx1⟩ hx

private lemma finite_estimate_k6 {n : ℕ} (hn : 2048 ≤ n) :
    let corrR : ℝ → ℝ := fun t =>
      (5 : ℝ) / 24 / (t + 1 / 2) ^ 2 - (19 : ℝ) / 192 / (t + 1 / 2) ^ 4
      + (755 : ℝ) / 8064 / (t + 1 / 2) ^ 6 - (2537 : ℝ) / 18432 / (t + 1 / 2) ^ 8
      + (6585 : ℝ) / 22528 / (t + 1 / 2) ^ 10 - (895973 : ℝ) / 1032192 / (t + 1 / 2) ^ 12
    let a := fun k : ℕ => angleSum k - Real.log ((k : ℝ) + 1 / 2) - corrR (k : ℝ)
    a 2048 - 25 / (7 * (2048 : ℝ) ^ 14) ≤ a n ∧ a n ≤ a 2048 := by
  let numR (y : ℝ) : ℝ :=
    -885328064 * y ^ 23 - 66810141312 * y ^ 21 - 995364361728 * y ^ 19
    - 4111885600768 * y ^ 17 - 4426805616640 * y ^ 15 - 185095618560 * y ^ 13
    + 229901598720 * y ^ 11 - 255941148672 * y ^ 9 + 225680818176 * y ^ 7
    - 133706022912 * y ^ 5 + 38755368960 * y ^ 3
  let numR' (y : ℝ) : ℝ :=
    -20362545472 * y ^ 22 - 1403012967552 * y ^ 20 - 18911922872832 * y ^ 18
    - 69902055213056 * y ^ 16 - 66402084249600 * y ^ 14 - 2406243041280 * y ^ 12
    + 2528917585920 * y ^ 10 - 2303470338048 * y ^ 8 + 1579765727232 * y ^ 6
    - 668530114560 * y ^ 4 + 116266106880 * y ^ 2
  let corrR (t : ℝ) : ℝ :=
    (5 : ℝ) / 24 / (t + 1 / 2) ^ 2 - (19 : ℝ) / 192 / (t + 1 / 2) ^ 4
    + (755 : ℝ) / 8064 / (t + 1 / 2) ^ 6 - (2537 : ℝ) / 18432 / (t + 1 / 2) ^ 8
    + (6585 : ℝ) / 22528 / (t + 1 / 2) ^ 10 - (895973 : ℝ) / 1032192 / (t + 1 / 2) ^ 12
  have hasDerivAt_numR (y : ℝ) : HasDerivAt numR (numR' y) y := by
    have h := (((((((((((hasDerivAt_pow 23 y).const_mul (-885328064 : ℝ)).sub
      ((hasDerivAt_pow 21 y).const_mul (66810141312 : ℝ))).sub
      ((hasDerivAt_pow 19 y).const_mul (995364361728 : ℝ))).sub
      ((hasDerivAt_pow 17 y).const_mul (4111885600768 : ℝ))).sub
      ((hasDerivAt_pow 15 y).const_mul (4426805616640 : ℝ))).sub
      ((hasDerivAt_pow 13 y).const_mul (185095618560 : ℝ))).add
      ((hasDerivAt_pow 11 y).const_mul (229901598720 : ℝ))).sub
      ((hasDerivAt_pow 9 y).const_mul (255941148672 : ℝ))).add
      ((hasDerivAt_pow 7 y).const_mul (225680818176 : ℝ))).sub
      ((hasDerivAt_pow 5 y).const_mul (133706022912 : ℝ))).add
      ((hasDerivAt_pow 3 y).const_mul (38755368960 : ℝ))
    exact h.congr_deriv (by dsimp only [numR']; norm_num; ring)
  have corrR_diff (t : ℝ) (ht : 0 ≤ t) :
      corrR t - corrR (t + 1) =
        numR (1 / (t + 1)) / (5544 * (4 - (1 / (t + 1)) ^ 2) ^ 12) := by
    have ht1 : t + 1 ≠ 0 := by linarith
    have h0 : 2 * t + 1 ≠ 0 := by linarith
    have h1 : 2 * t + 3 ≠ 0 := by linarith
    have hd : 4 - (1 / (t + 1)) ^ 2 = (2 * t + 1) * (2 * t + 3) / (t + 1) ^ 2 := by
      field_simp; ring
    rw [hd]
    dsimp only [corrR, numR]
    have hA : t + 1 / 2 = (2 * t + 1) / 2 := by ring
    have hB : t + 1 + 1 / 2 = (2 * t + 3) / 2 := by ring
    rw [hA, hB]
    field_simp [ht1, h0, h1]
    ring
  have local_bound_k6 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
      let e := (Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x) -
        numR x / (5544 * (4 - x ^ 2) ^ 12)
      0 ≤ e ∧ e ≤ 50 * x ^ 15 := by
    let e (y : ℝ) := (Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y) -
      numR y / (5544 * (4 - y ^ 2) ^ 12)
    let P (u : ℝ) := -110669473 * u ^ 7 - 34902897524 * u ^ 6 - 1217465642960 * u ^ 5
      - 8942029981248 * u ^ 4 + 4524202691840 * u ^ 3 + 138558015005696 * u ^ 2
      + 259237495508992 * u + 137192776089600
    let v (y : ℝ) := y ^ 14 * P (y ^ 2) / (693 * (4 - y ^ 2) ^ 14 * (1 + y ^ 2))
    have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : HasDerivAt e (v y) y := by
      obtain ⟨h0, h1⟩ := hy
      have hD : 0 < 4 - y ^ 2 := by nlinarith
      have hp : 1 + y / 2 ≠ 0 := by linarith
      have hm : 1 - y / 2 ≠ 0 := by linarith
      have h1' : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) y := ((hasDerivAt_id y).div_const 2).const_add 1
      have h2' : HasDerivAt (fun z : ℝ => 1 - z / 2) (-(1 / 2)) y := ((hasDerivAt_id y).div_const 2).const_sub 1
      have hlog := ((h1'.log hp).sub (h2'.log hm)).sub (Real.hasDerivAt_arctan y)
      have hd1 : HasDerivAt (fun z : ℝ => 4 - z ^ 2) (-(2 * y)) y :=
        ((hasDerivAt_pow 2 y).const_sub 4).congr_deriv (by norm_num)
      have hden' : HasDerivAt (fun z : ℝ => (5544 : ℝ) * (4 - z ^ 2) ^ 12)
          ((5544 : ℝ) * (12 * (4 - y ^ 2) ^ 11 * (-(2 * y)))) y :=
        ((hd1.pow 12).const_mul (5544 : ℝ)).congr_deriv (by norm_num)
      have hrat := (hasDerivAt_numR y).div hden' (by positivity)
      refine (hlog.sub hrat).congr_deriv ?_
      have h2m : 2 - y ≠ 0 := by linarith
      have h2p : 2 + y ≠ 0 := by linarith
      have h1y : 1 + y ^ 2 ≠ 0 := by positivity
      dsimp only [v, P, numR, numR']
      field_simp [h2m, h2p, hD.ne', h1y]
      ring
    have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : 0 ≤ v y ∧ v y ≤ 750 * y ^ 14 := by
      obtain ⟨h0, h1⟩ := hy
      have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
      have hu1 : y ^ 2 ≤ 1 / 10000 := by nlinarith
      have hu2 : (y ^ 2) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
      have hu3 : (y ^ 2) ^ 3 ≤ (1 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
      have hu4 : (y ^ 2) ^ 4 ≤ (1 / 10000 : ℝ) ^ 4 := pow_le_pow_left₀ hu0 hu1 4
      have hu5 : (y ^ 2) ^ 5 ≤ (1 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu1 5
      have hu6 : (y ^ 2) ^ 6 ≤ (1 / 10000 : ℝ) ^ 6 := pow_le_pow_left₀ hu0 hu1 6
      have hu7 : (y ^ 2) ^ 7 ≤ (1 / 10000 : ℝ) ^ 7 := pow_le_pow_left₀ hu0 hu1 7
      have hP0 : 0 ≤ P (y ^ 2) := by
        dsimp only [P]
        have h7 : (0 : ℝ) ≤ (y ^ 2) ^ 7 := pow_nonneg hu0 7
        have h6 : (0 : ℝ) ≤ (y ^ 2) ^ 6 := pow_nonneg hu0 6
        have h5 : (0 : ℝ) ≤ (y ^ 2) ^ 5 := pow_nonneg hu0 5
        have h4 : (0 : ℝ) ≤ (y ^ 2) ^ 4 := pow_nonneg hu0 4
        have h3 : (0 : ℝ) ≤ (y ^ 2) ^ 3 := pow_nonneg hu0 3
        have h2 : (0 : ℝ) ≤ (y ^ 2) ^ 2 := pow_nonneg hu0 2
        linarith
      have hP1 : P (y ^ 2) ≤ 137300000000000 := by
        dsimp only [P]
        have h7 : (0 : ℝ) ≤ (y ^ 2) ^ 7 := pow_nonneg hu0 7
        have h6 : (0 : ℝ) ≤ (y ^ 2) ^ 6 := pow_nonneg hu0 6
        have h5 : (0 : ℝ) ≤ (y ^ 2) ^ 5 := pow_nonneg hu0 5
        have h4 : (0 : ℝ) ≤ (y ^ 2) ^ 4 := pow_nonneg hu0 4
        linarith
      have hD : (39999 : ℝ) / 10000 ≤ 4 - y ^ 2 := by linarith
      have hD14 : ((39999 : ℝ) / 10000) ^ 14 ≤ (4 - y ^ 2) ^ 14 := pow_le_pow_left₀ (by norm_num) hD 14
      have hden : 693 * ((39999 : ℝ) / 10000) ^ 14 ≤ 693 * (4 - y ^ 2) ^ 14 * (1 + y ^ 2) := by
        have hpos14 : 0 ≤ (4 - y ^ 2) ^ 14 := pow_nonneg (by linarith) 14
        nlinarith
      have hdenpos : 0 < 693 * (4 - y ^ 2) ^ 14 * (1 + y ^ 2) := by
        have : (0 : ℝ) < 693 * ((39999 : ℝ) / 10000) ^ 14 := by positivity
        linarith
      dsimp only [v]
      constructor
      · exact div_nonneg (mul_nonneg (pow_nonneg h0 14) hP0) hdenpos.le
      · rw [div_le_iff₀ hdenpos]
        have hcoef : P (y ^ 2) ≤ 750 * (693 * (4 - y ^ 2) ^ 14 * (1 + y ^ 2)) := by
          have hnum : (137300000000000 : ℝ) ≤ 750 * (693 * ((39999 : ℝ) / 10000) ^ 14) := by norm_num
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hcoef (pow_nonneg h0 14)]
    have hz : e 0 = 0 := by norm_num [e, numR]
    constructor
    · exact nonneg_on_small hz hd (fun y hy => (hb y hy).1) hx hx1
    · apply sub_nonneg.mp
      apply nonneg_on_small (f := fun y => 50 * y ^ 15 - e y) (g := fun y => 750 * y ^ 14 - v y)
        (by norm_num [hz]) _ _ hx hx1
      · intro y hy
        have h15 : HasDerivAt (fun z : ℝ => 50 * z ^ 15) (750 * y ^ 14) y :=
          ((hasDerivAt_pow 15 y).const_mul (50 : ℝ)).congr_deriv (by norm_num; ring)
        exact h15.sub (hd y hy)
      · exact fun y hy => sub_nonneg.mpr (hb y hy).2
  have midpoint_step_k6 (t : ℝ) (ht : 100 ≤ t) :
      let u := t + 1
      let e := (Real.log (u + 1 / 2) - Real.log (t + 1 / 2) - Real.arctan (1 / u)) -
        (corrR t - corrR u)
      0 ≤ e ∧ e ≤ 50 * (1 / u) ^ 15 := by
    let u := t + 1
    have hu : 0 < u := by dsimp [u]; linarith
    have h1 : 1 / u ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hu (by norm_num)]; dsimp [u]; linarith
    have ha : 1 + (1 / u) / 2 = (u + 1 / 2) / u := by field_simp
    have hb : 1 - (1 / u) / 2 = (t + 1 / 2) / u := by dsimp [u]; field_simp; ring
    have hpos : 0 < t + 1 / 2 := by linarith
    have h := local_bound_k6 (by positivity : 0 ≤ 1 / u) h1
    dsimp only at h
    rw [← corrR_diff t (by linarith), ha, hb,
      Real.log_div (by positivity) hu.ne', Real.log_div hpos.ne' hu.ne'] at h
    dsimp only [u] at h ⊢
    constructor <;> linarith only [h.1, h.2]
  let a (k : ℕ) := angleSum k - Real.log ((k : ℝ) + 1 / 2) - corrR (k : ℝ)
  have hstep (k : ℕ) : angleSum (k + 1) = angleSum k + Real.arctan (1 / ((k : ℝ) + 1)) := by
    simp only [angleSum, sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.cast_succ]
  have hmain : a 2048 - 25 / (7 * (2048 : ℝ) ^ 14) ≤ a n - 25 / (7 * (n : ℝ) ^ 14) ∧ a n ≤ a 2048 := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ k hk ih =>
      have hkR : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 100 ≤ k by omega)
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      obtain ⟨lo, hi⟩ := midpoint_step_k6 (k : ℝ) hkR
      have diff : 50 * (1 / ((k : ℝ) + 1)) ^ 15 ≤
          25 / (7 * (k : ℝ) ^ 14) - 25 / (7 * ((k : ℝ) + 1) ^ 14) := by
        apply sub_nonneg.mp
        field_simp
        ring_nf
        positivity
      have gain : a (k + 1) ≤ a k ∧
          a k - 25 / (7 * (k : ℝ) ^ 14) ≤ a (k + 1) - 25 / (7 * ((k + 1 : ℕ) : ℝ) ^ 14) := by
        dsimp only [a]
        rw [hstep, Nat.cast_succ]
        constructor <;> linarith only [lo, hi, diff]
      exact ⟨ih.1.trans gain.2, gain.1.trans ih.2⟩
  have hpos : (0 : ℝ) ≤ 25 / (7 * (n : ℝ) ^ 14) := by positivity
  change a 2048 - 25 / (7 * (2048 : ℝ) ^ 14) ≤ a n ∧ a n ≤ a 2048
  exact ⟨by linarith only [hmain.1, hpos], hmain.2⟩

private lemma corrR_approx {n : ℕ} (hn : 1000000 ≤ n) :
    let corrR : ℝ → ℝ := fun t =>
      (5 : ℝ) / 24 / (t + 1 / 2) ^ 2 - (19 : ℝ) / 192 / (t + 1 / 2) ^ 4
      + (755 : ℝ) / 8064 / (t + 1 / 2) ^ 6 - (2537 : ℝ) / 18432 / (t + 1 / 2) ^ 8
      + (6585 : ℝ) / 22528 / (t + 1 / 2) ^ 10 - (895973 : ℝ) / 1032192 / (t + 1 / 2) ^ 12
    |corrR (n : ℝ) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)| ≤ 1 / (8 * (n : ℝ) ^ 4) := by
  dsimp only
  let y : ℝ := 1 / ((n : ℝ) + 1 / 2) ^ 2
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 / (1000000 : ℝ) ^ 2 := by
    dsimp [y]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hy2 : y ^ 2 ≤ (1 / (1000000 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hy0 hy1 2
  have hy3 : y ^ 3 ≤ (1 / (1000000 : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hy0 hy1 3
  have hy4 : y ^ 4 ≤ (1 / (1000000 : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ hy0 hy1 4
  have hfact : ((5 : ℝ) / 24 / ((n : ℝ) + 1 / 2) ^ 2 - (19 : ℝ) / 192 / ((n : ℝ) + 1 / 2) ^ 4
      + (755 : ℝ) / 8064 / ((n : ℝ) + 1 / 2) ^ 6 - (2537 : ℝ) / 18432 / ((n : ℝ) + 1 / 2) ^ 8
      + (6585 : ℝ) / 22528 / ((n : ℝ) + 1 / 2) ^ 10 - (895973 : ℝ) / 1032192 / ((n : ℝ) + 1 / 2) ^ 12) -
      5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) =
      y ^ 2 * (-19 / 192 + 755 / 8064 * y - 2537 / 18432 * y ^ 2 +
        6585 / 22528 * y ^ 3 - 895973 / 1032192 * y ^ 4) := by
    dsimp only [y]; field_simp [hnp.ne']; ring
  have hmid : |(-19 / 192 + 755 / 8064 * y - 2537 / 18432 * y ^ 2 +
      6585 / 22528 * y ^ 3 - 895973 / 1032192 * y ^ 4)| ≤ 1 / 8 := by
    rw [abs_le]
    have h02 : 0 ≤ y ^ 2 := pow_nonneg hy0 2
    have h03 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h04 : 0 ≤ y ^ 4 := pow_nonneg hy0 4
    constructor <;> linarith
  rw [hfact, abs_mul, abs_of_nonneg (sq_nonneg y)]
  have hyn : y ^ 2 ≤ 1 / (n : ℝ) ^ 4 := by
    dsimp only [y]
    rw [div_pow, one_pow, ← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4
  calc y ^ 2 * |(-19 / 192 + 755 / 8064 * y - 2537 / 18432 * y ^ 2 +
        6585 / 22528 * y ^ 3 - 895973 / 1032192 * y ^ 4)|
      ≤ y ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hmid (sq_nonneg y)
    _ ≤ (1 / (n : ℝ) ^ 4) * (1 / 8) := mul_le_mul_of_nonneg_right hyn (by norm_num)
    _ = 1 / (8 * (n : ℝ) ^ 4) := by ring

/- ### 2. Pure-integer scaled series for arctan and log at scale 10^52 -/

private lemma arctan_int_bounds_spec (k pairs : ℕ) (hk : 2 ≤ k) :
    let S : ℕ := 10 ^ 52
    let st : ℕ × ℕ × ℕ := Nat.rec (k, 0, 0) (fun n acc =>
      let pw := acc.1
      let k2 := k * k
      let d0 := (4 * n + 1) * pw
      let pw1 := pw * k2
      let d1 := (4 * n + 3) * pw1
      (pw1 * k2, acc.2.1 + S / d0, acc.2.2 + S / d1)) pairs
    let last := S / ((4 * pairs + 1) * st.1)
    ((((st.2.1 : ℤ) - (st.2.2 : ℤ) - (pairs : ℤ) : ℤ) : ℝ)) ≤ (S : ℝ) * Real.arctan (1 / (k : ℝ)) ∧
    (S : ℝ) * Real.arctan (1 / (k : ℝ)) ≤
      ((((st.2.1 : ℤ) + (pairs : ℤ) - (st.2.2 : ℤ) + (last : ℤ) + 1 : ℤ) : ℝ)) := by
  let S : ℕ := 10 ^ 52
  let step : ℕ → ℕ × ℕ × ℕ := Nat.rec (k, 0, 0) (fun n acc =>
    let pw := acc.1
    let k2 := k * k
    let d0 := (4 * n + 1) * pw
    let pw1 := pw * k2
    let d1 := (4 * n + 3) * pw1
    (pw1 * k2, acc.2.1 + S / d0, acc.2.2 + S / d1))
  have hspec (n : ℕ) :
      (step n).1 = k ^ (4 * n + 1) ∧
      (step n).2.1 = ∑ i ∈ range n, S / ((4 * i + 1) * k ^ (4 * i + 1)) ∧
      (step n).2.2 = ∑ i ∈ range n, S / ((4 * i + 3) * k ^ (4 * i + 3)) := by
    induction n with
    | zero => simp [step]
    | succ n ih =>
      obtain ⟨hpw, hev, hod⟩ := ih
      change ((step n).1 * (k * k) * (k * k) = _) ∧
        ((step n).2.1 + S / ((4 * n + 1) * (step n).1) = _) ∧
        ((step n).2.2 + S / ((4 * n + 3) * ((step n).1 * (k * k))) = _)
      rw [hpw, hev, hod, sum_range_succ, sum_range_succ]
      refine ⟨by ring, rfl, ?_⟩
      congr 2
      ring
  let x : ℝ := 1 / (k : ℝ)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := (div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk1
  let f (i : ℕ) := x ^ (2 * i + 1) / (2 * i + 1 : ℕ)
  have ha : Antitone f := by
    intro i j hij
    dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx.le h1.le (by omega)
    · exact_mod_cast (show 2 * i + 1 ≤ 2 * j + 1 by omega)
  have hconv : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, ← mul_div_assoc] using
      (Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_pos hx] using h1)).tendsto_sum_nat
  have hlo := ha.alternating_series_le_tendsto hconv pairs
  have hhi := ha.tendsto_le_alternating_series hconv pairs
  have hpair (n : ℕ) : ∑ i ∈ range (2 * n), (-1) ^ i * f i =
      (∑ i ∈ range n, f (2 * i)) - (∑ i ∈ range n, f (2 * i + 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      simp [pow_mul, pow_succ]
      ring
  have hf_eq (m : ℕ) : (S : ℝ) * f m = (S : ℝ) / (((2 * m + 1) * k ^ (2 * m + 1) : ℕ) : ℝ) := by
    dsimp only [f, x]
    push_cast
    rw [one_div_pow, div_div, mul_comm ((k : ℝ) ^ (2 * m + 1))]
    ring
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  obtain ⟨hpw, hev, hod⟩ := hspec pairs
  have hev_lo : ((step pairs).2.1 : ℝ) ≤ ∑ i ∈ range pairs, (S : ℝ) * f (2 * i) := by
    rw [hev, Nat.cast_sum]
    apply sum_le_sum; intro i _
    rw [hf_eq (2 * i)]
    simpa only [show 2 * (2 * i) + 1 = 4 * i + 1 by omega] using
      nat_div_le_real S ((4 * i + 1) * k ^ (4 * i + 1)) (by positivity)
  have hev_hi : ∑ i ∈ range pairs, (S : ℝ) * f (2 * i) ≤ ((step pairs).2.1 : ℝ) + pairs := by
    rw [hev, Nat.cast_sum]
    have : (∑ i ∈ range pairs, ((S / ((4 * i + 1) * k ^ (4 * i + 1)) : ℕ) : ℝ)) + (pairs : ℝ) =
        ∑ i ∈ range pairs, (((S / ((4 * i + 1) * k ^ (4 * i + 1)) : ℕ) : ℝ) + 1) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [this]
    apply sum_le_sum; intro i _
    rw [hf_eq (2 * i)]
    simpa only [show 2 * (2 * i) + 1 = 4 * i + 1 by omega] using
      real_div_le_nat_div_add_one S ((4 * i + 1) * k ^ (4 * i + 1)) (by positivity)
  have hod_lo : ((step pairs).2.2 : ℝ) ≤ ∑ i ∈ range pairs, (S : ℝ) * f (2 * i + 1) := by
    rw [hod, Nat.cast_sum]
    apply sum_le_sum; intro i _
    rw [hf_eq (2 * i + 1)]
    simpa only [show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega] using
      nat_div_le_real S ((4 * i + 3) * k ^ (4 * i + 3)) (by positivity)
  have hod_hi : ∑ i ∈ range pairs, (S : ℝ) * f (2 * i + 1) ≤ ((step pairs).2.2 : ℝ) + pairs := by
    rw [hod, Nat.cast_sum]
    have : (∑ i ∈ range pairs, ((S / ((4 * i + 3) * k ^ (4 * i + 3)) : ℕ) : ℝ)) + (pairs : ℝ) =
        ∑ i ∈ range pairs, (((S / ((4 * i + 3) * k ^ (4 * i + 3)) : ℕ) : ℝ) + 1) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [this]
    apply sum_le_sum; intro i _
    rw [hf_eq (2 * i + 1)]
    simpa only [show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega] using
      real_div_le_nat_div_add_one S ((4 * i + 3) * k ^ (4 * i + 3)) (by positivity)
  have hlast : (S : ℝ) * f (2 * pairs) ≤ ((S / ((4 * pairs + 1) * (step pairs).1) : ℕ) : ℝ) + 1 := by
    rw [hf_eq (2 * pairs), hpw]
    simpa only [show 2 * (2 * pairs) + 1 = 4 * pairs + 1 by omega] using
      real_div_le_nat_div_add_one S ((4 * pairs + 1) * k ^ (4 * pairs + 1)) (by positivity)
  have hlo' : (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - ∑ i ∈ range pairs, f (2 * i + 1)) ≤
      (S : ℝ) * Real.arctan x := by
    rw [← hpair]; exact mul_le_mul_of_nonneg_left hlo hSpos
  have hhi' : (S : ℝ) * Real.arctan x ≤
      (S : ℝ) * ((∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs)) := by
    have hsum : ∑ i ∈ range (2 * pairs + 1), (-1) ^ i * f i =
        (∑ i ∈ range pairs, f (2 * i)) - (∑ i ∈ range pairs, f (2 * i + 1)) + f (2 * pairs) := by
      rw [sum_range_succ, hpair]; simp [pow_mul]
    rw [← hsum]; exact mul_le_mul_of_nonneg_left hhi hSpos
  rw [mul_sub, mul_sum, mul_sum] at hlo'
  rw [mul_add, mul_sub, mul_sum, mul_sum] at hhi'
  dsimp only
  change ((((step pairs).2.1 : ℤ) - ((step pairs).2.2 : ℤ) - (pairs : ℤ) : ℤ) : ℝ) ≤ (S : ℝ) * Real.arctan x ∧
    (S : ℝ) * Real.arctan x ≤ ((((step pairs).2.1 : ℤ) + (pairs : ℤ) - ((step pairs).2.2 : ℤ) +
      ((S / ((4 * pairs + 1) * (step pairs).1) : ℕ) : ℤ) + 1 : ℤ) : ℝ)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact ⟨((sub_le_sub hev_lo hod_hi).trans hlo').trans_eq' (by ring),
    hhi'.trans ((add_le_add (sub_le_sub hev_hi hod_lo) hlast).trans_eq (by ring))⟩

theorem pi_bounds :
    (31415926535897932384626433832795028841971693993750432 : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) * Real.pi ∧
    ((10 ^ 52 : ℕ) : ℝ) * Real.pi ≤ 31415926535897932384626433832795028841971693993751764 := by
  let S : ℕ := 10 ^ 52
  let evalB (k pairs : ℕ) : ℤ × ℤ :=
    let st : ℕ × ℕ × ℕ := Nat.rec (k, 0, 0) (fun n acc =>
      let pw := acc.1
      let k2 := k * k
      let d0 := (4 * n + 1) * pw
      let pw1 := pw * k2
      let d1 := (4 * n + 3) * pw1
      (pw1 * k2, acc.2.1 + S / d0, acc.2.2 + S / d1)) pairs
    let last := S / ((4 * pairs + 1) * st.1)
    ((st.2.1 : ℤ) - (st.2.2 : ℤ) - (pairs : ℤ),
      (st.2.1 : ℤ) + (pairs : ℤ) - (st.2.2 : ℤ) + (last : ℤ) + 1)
  have ha5 : evalB 5 38 =
      (1973955598498807583700497651947902934475851037878485,
       1973955598498807583700497651947902934475851037878562) := by
    dsimp -iota only [evalB, S]; decide +kernel
  have ha239 : evalB 239 12 =
      (41840760020747238645382149592854527410480653076307,
       41840760020747238645382149592854527410480653076332) := by
    dsimp -iota only [evalB, S]; decide +kernel
  have h5 := arctan_int_bounds_spec 5 38 (by decide)
  have h239 := arctan_int_bounds_spec 239 12 (by decide)
  change ((evalB 5 38).1 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / (5 : ℝ)) ∧
    (S : ℝ) * Real.arctan (1 / (5 : ℝ)) ≤ ((evalB 5 38).2 : ℝ) at h5
  change ((evalB 239 12).1 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / (239 : ℝ)) ∧
    (S : ℝ) * Real.arctan (1 / (239 : ℝ)) ≤ ((evalB 239 12).2 : ℝ) at h239
  rw [ha5] at h5
  rw [ha239] at h239
  have hmach := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpi : (S : ℝ) * Real.pi =
      16 * ((S : ℝ) * Real.arctan (1 / (5 : ℝ))) -
        4 * ((S : ℝ) * Real.arctan (1 / (239 : ℝ))) := by
    have h1 : (5 : ℝ)⁻¹ = 1 / (5 : ℝ) := by ring
    have h2 : (239 : ℝ)⁻¹ = 1 / (239 : ℝ) := by ring
    rw [h1, h2] at hmach
    linarith [congrArg (fun z : ℝ => 4 * (S : ℝ) * z) hmach]
  change _ ≤ (S : ℝ) * Real.pi ∧ (S : ℝ) * Real.pi ≤ _
  rw [hpi]
  norm_num at h5 h239 ⊢
  constructor <;> linarith

private lemma log_div_nat_bounds (p q : ℕ) (hq : 0 < q) (h3 : 3 * p ≤ q) {N : ℕ} (hN : N = 56) :
    let S : ℕ := 10 ^ 52
    let st : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
      (fun n acc =>
        let d := 2 * n + 1
        ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
          acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N
    let x : ℝ := (p : ℝ) / (q : ℝ)
    ((2 * st.2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + x) / (1 - x)) ∧
    (S : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ ((2 * st.2.2.2 + 1 : ℕ) : ℝ) := by
  let S : ℕ := 10 ^ 52
  let loop : ℕ → ℕ × ℕ × ℕ × ℕ :=
    Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
      (fun n acc =>
        let d := 2 * n + 1
        ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
          acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1))
  let x : ℝ := (p : ℝ) / (q : ℝ)
  have hloop (M : ℕ) :
      ((loop M).1 : ℝ) ≤ (S : ℝ) * x ^ (2 * M + 1) ∧
      (S : ℝ) * x ^ (2 * M + 1) ≤ ((loop M).2.1 : ℝ) ∧
      ((loop M).2.2.1 : ℝ) ≤ ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ∧
      ∑ i ∈ range M, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ ((loop M).2.2.2 : ℝ) := by
    induction M with
    | zero =>
      change ((S * p / q : ℕ) : ℝ) ≤ (S : ℝ) * x ^ 1 ∧
        (S : ℝ) * x ^ 1 ≤ ((S * p / q + 1 : ℕ) : ℝ) ∧
        ((0 : ℕ) : ℝ) ≤ ∑ i ∈ range 0, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ∧
        ∑ i ∈ range 0, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) ≤ ((0 : ℕ) : ℝ)
      simp only [range_zero, sum_empty, Nat.cast_zero, pow_one]
      refine ⟨?_, ?_, le_rfl, le_rfl⟩
      · simpa only [x, Nat.cast_mul, mul_div_assoc] using nat_div_le_real (S * p) q hq
      · simpa only [x, Nat.cast_mul, mul_div_assoc, Nat.cast_add, Nat.cast_one] using
          real_div_le_nat_div_add_one (S * p) q hq
    | succ n ih =>
      obtain ⟨hu, hv, hsl, hsh⟩ := ih
      set st := loop n
      have hq2 : 0 < q * q := Nat.mul_pos hq hq
      have hx2 : x ^ 2 = ((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by
        dsimp only [x]; push_cast; ring
      have hpow : x ^ (2 * (n + 1) + 1) = x ^ (2 * n + 1) * x ^ 2 := by ring
      have hu' : (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ) ≤ (S : ℝ) * x ^ (2 * (n + 1) + 1) := by
        calc (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ)
            ≤ ((st.1 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := nat_div_le_real _ _ hq2
          _ = (st.1 : ℝ) * x ^ 2 := by rw [hx2]; push_cast; ring
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
          _ = (S : ℝ) * x ^ (2 * (n + 1) + 1) := by rw [hpow, mul_assoc]
      have hv' : (S : ℝ) * x ^ (2 * (n + 1) + 1) ≤ (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) := by
        calc (S : ℝ) * x ^ (2 * (n + 1) + 1)
            = ((S : ℝ) * x ^ (2 * n + 1)) * x ^ 2 := by rw [hpow, mul_assoc]
          _ ≤ (st.2.1 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg x)
          _ = ((st.2.1 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by rw [hx2]; push_cast; ring
          _ ≤ (((st.2.1 * (p * p)) / (q * q) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hq2
          _ = (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hd : 0 < 2 * n + 1 := by omega
      have htl : ((st.1 / (2 * n + 1) : ℕ) : ℝ) ≤ (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) := by
        calc ((st.1 / (2 * n + 1) : ℕ) : ℝ)
            ≤ (st.1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := nat_div_le_real _ _ hd
          _ ≤ ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hu (by positivity)
          _ = (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) := by rw [mul_div_assoc]
      have hth : (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ)) ≤ ((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1 := by
        calc (S : ℝ) * (x ^ (2 * n + 1) / (2 * n + 1 : ℕ))
            = ((S : ℝ) * x ^ (2 * n + 1)) / ((2 * n + 1 : ℕ) : ℝ) := by rw [mul_div_assoc]
          _ ≤ (st.2.1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hv (by positivity)
          _ ≤ ((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1 := real_div_le_nat_div_add_one _ _ hd
      change (((st.1 * (p * p)) / (q * q) : ℕ) : ℝ) ≤ _ ∧
        _ ≤ (((st.2.1 * (p * p)) / (q * q) + 1 : ℕ) : ℝ) ∧
        ((st.2.2.1 + st.1 / (2 * n + 1) : ℕ) : ℝ) ≤ _ ∧
        _ ≤ ((st.2.2.2 + st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ)
      refine ⟨hu', hv', ?_, ?_⟩
      · rw [sum_range_succ]
        have hc : ((st.2.2.1 + st.1 / (2 * n + 1) : ℕ) : ℝ) =
            (st.2.2.1 : ℝ) + ((st.1 / (2 * n + 1) : ℕ) : ℝ) := by push_cast; rfl
        rw [hc]; linarith only [hsl, htl]
      · rw [sum_range_succ]
        have hc : ((st.2.2.2 + st.2.1 / (2 * n + 1) + 1 : ℕ) : ℝ) =
            (st.2.2.2 : ℝ) + (((st.2.1 / (2 * n + 1) : ℕ) : ℝ) + 1) := by push_cast; ring
        rw [hc]; linarith only [hsh, hth]
  have h0 : 0 ≤ x := by dsimp [x]; positivity
  have hx3 : x ≤ 1 / 3 := by
    dsimp [x]
    rw [div_le_div_iff₀ (by exact_mod_cast hq) (by norm_num)]
    have : (3 * p : ℝ) ≤ (q : ℝ) := by exact_mod_cast h3
    linarith
  have hx1 : x < 1 := by linarith
  have lo := Real.sum_range_le_log_div h0 hx1 N
  have hi := Real.log_div_le_sum_range_add h0 hx1 N
  have den : (8 : ℝ) / 9 ≤ 1 - x ^ 2 := by nlinarith
  have rem : x ^ (2 * N + 1) / (1 - x ^ 2) ≤ (1 / 3 : ℝ) ^ (2 * N + 1) / (8 / 9) :=
    div_le_div₀ (by norm_num) (pow_le_pow_left₀ h0 hx3 (2 * N + 1)) (by norm_num) den
  have small : (S : ℝ) * (2 * ((1 / 3 : ℝ) ^ (2 * N + 1) / (8 / 9))) ≤ 1 := by
    rw [hN]; dsimp only [S]; norm_num
  obtain ⟨_, _, hsl, hsh⟩ := hloop N
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have lo' := mul_le_mul_of_nonneg_left lo hSpos
  have hi' := mul_le_mul_of_nonneg_left hi hSpos
  have hsum_eq : (S : ℝ) * (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) =
      2 * ∑ i ∈ range N, (S : ℝ) * (x ^ (2 * i + 1) / (2 * i + 1 : ℕ)) := by
    rw [← mul_assoc, mul_comm (S : ℝ) 2, mul_assoc, mul_sum]
    congr 1; apply sum_congr rfl; intro i _; push_cast; rfl
  change ((2 * (loop N).2.2.1 : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * (loop N).2.2.2 + 1 : ℕ) : ℝ)
  have hc1 : ((2 * (loop N).2.2.1 : ℕ) : ℝ) = 2 * ((loop N).2.2.1 : ℝ) := by push_cast; rfl
  have hc2 : ((2 * (loop N).2.2.2 + 1 : ℕ) : ℝ) = 2 * ((loop N).2.2.2 : ℝ) + 1 := by push_cast; rfl
  rw [hc1, hc2]
  constructor
  · linarith only [lo', hsl, hsum_eq]
  · have hrem : (S : ℝ) * (2 * (x ^ (2 * N + 1) / (1 - x ^ 2))) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rem (by norm_num : (0 : ℝ) ≤ 2)) hSpos
      linarith only [this, small]
    linarith only [hi', hsh, hsum_eq, hrem,
      mul_add (S : ℝ) (2 * ∑ i ∈ range N, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
        (2 * (x ^ (2 * N + 1) / (1 - x ^ 2)))]

theorem log_half_nat_bounds {n N : ℕ} (hn : 1 ≤ n) (hN : N = 56) :
    let S : ℕ := 10 ^ 52
    let k := n.log2
    let pw := 2 ^ (k + 1)
    let p := 2 * n + 1 - pw
    let q := 2 * n + 1 + pw
    let st : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
      (fun i acc =>
        let d := 2 * i + 1
        ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
          acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N
    ((k * 6931471805599453094172321214581765680755001343602498 + 2 * st.2.2.1 : ℕ) : ℝ) ≤
      (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ∧
    (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ≤
      ((k * 6931471805599453094172321214581765680755001343602621 + 2 * st.2.2.2 + 1 : ℕ) : ℝ) := by
  let S : ℕ := 10 ^ 52
  have hl2 : (6931471805599453094172321214581765680755001343602498 : ℝ) ≤ (S : ℝ) * Real.log 2 ∧
      (S : ℝ) * Real.log 2 ≤ 6931471805599453094172321214581765680755001343602621 := by
    let st2 (M : ℕ) : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * 1) / 3, (S * 1) / 3 + 1, 0, 0)
      (fun i acc =>
        let d := 2 * i + 1
        ((acc.1 * (1 * 1)) / (3 * 3), (acc.2.1 * (1 * 1)) / (3 * 3) + 1,
          acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) M
    have heq : (2 * (st2 56).2.2.1, 2 * (st2 56).2.2.2 + 1) =
        (6931471805599453094172321214581765680755001343602498,
         6931471805599453094172321214581765680755001343602621) := by
      dsimp -iota only [st2, S]; decide +kernel
    have aux2 (M : ℕ) (hM : M = 56)
        (hval : (2 * (st2 M).2.2.1, 2 * (st2 M).2.2.2 + 1) =
          (6931471805599453094172321214581765680755001343602498,
           6931471805599453094172321214581765680755001343602621)) :
        (6931471805599453094172321214581765680755001343602498 : ℝ) ≤ (S : ℝ) * Real.log 2 ∧
        (S : ℝ) * Real.log 2 ≤ 6931471805599453094172321214581765680755001343602621 := by
      have h := log_div_nat_bounds 1 3 (by decide) (by decide) hM
      have htwo : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
      change ((2 * (st2 M).2.2.1 : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * (st2 M).2.2.2 + 1 : ℕ) : ℝ) at h
      have h1 := congrArg Prod.fst hval
      have h2 := congrArg Prod.snd hval
      dsimp only at h1 h2
      rw [h1, h2] at h
      simpa only [Nat.cast_one, Nat.cast_ofNat, htwo] using h
    exact aux2 56 rfl heq
  let k := n.log2
  let pw := 2 ^ (k + 1)
  have hlo : 2 ^ k ≤ n := (Nat.le_log2 (by omega)).mp le_rfl
  have hhi : n < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
  have hpw_le : pw ≤ 2 * n + 1 := by
    change 2 ^ (k + 1) ≤ 2 * n + 1; rw [pow_succ]; omega
  have h2n_le : 2 * n + 1 ≤ 2 * pw := by
    change 2 * n + 1 ≤ 2 * 2 ^ (k + 1); omega
  let p := 2 * n + 1 - pw
  let q := 2 * n + 1 + pw
  have hq : 0 < q := by dsimp [q]; omega
  have h3 : 3 * p ≤ q := by dsimp [p, q]; omega
  have hx := log_div_nat_bounds p q hq h3 hN
  have hfrac : (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) =
      ((n : ℝ) + 1 / 2) / (2 : ℝ) ^ k := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hpR : (p : ℝ) = 2 * (n : ℝ) + 1 - (2 : ℝ) ^ (k + 1) := by
      have : (p : ℝ) + (pw : ℝ) = (2 * n + 1 : ℕ) := by exact_mod_cast Nat.sub_add_cancel hpw_le
      dsimp only [pw] at this; push_cast at this; linarith
    have hqEq : (q : ℝ) = 2 * (n : ℝ) + 1 + (2 : ℝ) ^ (k + 1) := by
      dsimp only [q, pw]; push_cast; ring
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    have hqp_add : (q : ℝ) + (p : ℝ) = 2 * (2 * (n : ℝ) + 1) := by linarith
    have hqp_sub : (q : ℝ) - (p : ℝ) = 4 * (2 : ℝ) ^ k := by linarith
    have h1p : 1 + (p : ℝ) / (q : ℝ) = ((q : ℝ) + (p : ℝ)) / (q : ℝ) := by field_simp [hqR]
    have h1m : 1 - (p : ℝ) / (q : ℝ) = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by field_simp [hqR]
    rw [h1p, h1m, div_div_div_cancel_right₀ hqR, hqp_add, hqp_sub]
    field_simp [h2k]
    ring
  set st : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
    (fun i acc =>
      let d := 2 * i + 1
      ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
        acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N
  change ((2 * st.2.2.1 : ℕ) : ℝ) ≤ (S : ℝ) * Real.log ((1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ))) ∧
    (S : ℝ) * Real.log ((1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ))) ≤ ((2 * st.2.2.2 + 1 : ℕ) : ℝ) at hx
  rw [hfrac, Real.log_div (by positivity) (by positivity), Real.log_pow, mul_sub] at hx
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul_lo := mul_le_mul_of_nonneg_left hl2.1 hkR
  have hmul_hi := mul_le_mul_of_nonneg_left hl2.2 hkR
  have hrearr : (S : ℝ) * ((k : ℝ) * Real.log 2) = (k : ℝ) * ((S : ℝ) * Real.log 2) := by ring
  rw [hrearr] at hx
  change ((k * 6931471805599453094172321214581765680755001343602498 + 2 * st.2.2.1 : ℕ) : ℝ) ≤
      (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ∧
    (S : ℝ) * Real.log ((n : ℝ) + 1 / 2) ≤
      ((k * 6931471805599453094172321214581765680755001343602621 + 2 * st.2.2.2 + 1 : ℕ) : ℝ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hx ⊢
  constructor
  · have h1 := add_le_add hmul_lo hx.1
    rwa [add_sub_cancel] at h1
  · have h2 := add_le_add hmul_hi hx.2
    rw [add_sub_cancel] at h2
    linarith only [h2]

/- ### 3. Certified 46-digit anchor at 2048 and phase offset -/

private lemma anchor_2048_bounds :
    (71411053037032980346039160316774888621428689589298078 : ℝ) +
      (31415926535897932384626433832795028841971693993750432 : ℝ) / 4 ≤
      ((10 ^ 52 : ℕ) : ℝ) * angleSum 2048 ∧
    ((10 ^ 52 : ℕ) : ℝ) * angleSum 2048 ≤
      (71411053037032980346039160316774888621428689589327425 : ℝ) +
      (31415926535897932384626433832795028841971693993751764 : ℝ) / 4 := by
  let S : ℕ := 10 ^ 52
  let pairsFor (k : ℕ) : ℕ :=
    if k = 2 then 45
    else if k = 3 then 28
    else if k ≤ 5 then 22
    else if k ≤ 10 then 17
    else if k ≤ 30 then 13
    else if k ≤ 100 then 10
    else if k ≤ 500 then 8
    else 6
  let evalB (k pairs : ℕ) : ℤ × ℤ :=
    let st : ℕ × ℕ × ℕ := Nat.rec (k, 0, 0) (fun n acc =>
      let pw := acc.1
      let k2 := k * k
      let d0 := (4 * n + 1) * pw
      let pw1 := pw * k2
      let d1 := (4 * n + 3) * pw1
      (pw1 * k2, acc.2.1 + S / d0, acc.2.2 + S / d1)) pairs
    let last := S / ((4 * pairs + 1) * st.1)
    ((st.2.1 : ℤ) - (st.2.2 : ℤ) - (pairs : ℤ),
      (st.2.1 : ℤ) + (pairs : ℤ) - (st.2.2 : ℤ) + (last : ℤ) + 1)
  let chunkB (start cnt : ℕ) : ℤ × ℤ :=
    Nat.rec (0, 0) (fun i acc =>
      let b := evalB (start + i) (pairsFor (start + i))
      (acc.1 + b.1, acc.2 + b.2)) cnt
  have chunk_spec (start cnt : ℕ) (hs : 2 ≤ start) :
      ((chunkB start cnt).1 : ℝ) ≤
        ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ∧
      ∑ i ∈ range cnt, (S : ℝ) * Real.arctan (1 / ((start + i : ℕ) : ℝ)) ≤
        ((chunkB start cnt).2 : ℝ) := by
    induction cnt with
    | zero => simp [chunkB]
    | succ m ih =>
      have hb := arctan_int_bounds_spec (start + m) (pairsFor (start + m)) (by omega)
      change ((evalB (start + m) (pairsFor (start + m))).1 : ℝ) ≤ _ ∧
        _ ≤ ((evalB (start + m) (pairsFor (start + m))).2 : ℝ) at hb
      change (((chunkB start m).1 + (evalB (start + m) (pairsFor (start + m))).1 : ℤ) : ℝ) ≤ _ ∧
        _ ≤ (((chunkB start m).2 + (evalB (start + m) (pairsFor (start + m))).2 : ℤ) : ℝ)
      rw [sum_range_succ, Int.cast_add, Int.cast_add]
      exact ⟨add_le_add ih.1 hb.1, add_le_add ih.2 hb.2⟩
  have h0 : chunkB 2 256 =
      (50672650191377314860194463837784820722956840925285070,
       50672650191377314860194463837784820722956840925290162) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  have h1 : chunkB 258 256 =
      (6902279573919111659740973902215055577444809342092446,
       6902279573919111659740973902215055577444809342096746) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  have h2 : chunkB 514 256 =
      (4044904856560982436182188902302427877938318733268237,
       4044904856560982436182188902302427877938318733271565) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  have h3 : chunkB 770 256 =
      (2871944704980389433749719781546924176195143747349087,
       2871944704980389433749719781546924176195143747352415) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  have h4 : chunkB 1026 256 =
      (2228508970494695052569422318717252771446430912669814,
       2228508970494695052569422318717252771446430912673142) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  have h5 : chunkB 1282 256 =
      (1821264151484533806089082501639190547109544191440082,
       1821264151484533806089082501639190547109544191443410) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  have h6 : chunkB 1538 256 =
      (1540112739280408717423601040110114959580051361533391,
       1540112739280408717423601040110114959580051361536719) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  have h7 : chunkB 1794 255 =
      (1329387848935544380089708032459101988757550375659951,
       1329387848935544380089708032459101988757550375663266) := by
    dsimp -iota only [chunkB, evalB, pairsFor, S]; decide +kernel
  let g (k : ℕ) : ℝ := (S : ℝ) * Real.arctan (1 / (k : ℝ))
  have hIcc : (S : ℝ) * angleSum 2048 = g 1 + ∑ i ∈ range 2047, g (2 + i) := by
    unfold angleSum
    rw [mul_sum]
    have hins : Icc 1 2048 = insert 1 (Icc 2 2048) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hins, sum_insert (by simp)]
    have h2 : ∑ x ∈ Icc 2 2048, g x = ∑ i ∈ range 2047, g (2 + i) := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show 2048 + 1 - 2 = 2047 by decide]
    exact congrArg (g 1 + ·) h2
  have hsplit : ∑ i ∈ range 2047, g (2 + i) =
      (∑ i ∈ range 256, g (2 + i)) + (∑ i ∈ range 256, g (258 + i)) +
      (∑ i ∈ range 256, g (514 + i)) + (∑ i ∈ range 256, g (770 + i)) +
      (∑ i ∈ range 256, g (1026 + i)) + (∑ i ∈ range 256, g (1282 + i)) +
      (∑ i ∈ range 256, g (1538 + i)) + (∑ i ∈ range 255, g (1794 + i)) := by
    have s1 := sum_range_add (fun i => g (2 + i)) 256 1791
    have s2 := sum_range_add (fun i => g (258 + i)) 256 1535
    have s3 := sum_range_add (fun i => g (514 + i)) 256 1279
    have s4 := sum_range_add (fun i => g (770 + i)) 256 1023
    have s5 := sum_range_add (fun i => g (1026 + i)) 256 767
    have s6 := sum_range_add (fun i => g (1282 + i)) 256 511
    have s7 := sum_range_add (fun i => g (1538 + i)) 256 255
    simp only [show ∀ a b i : ℕ, a + (b + i) = (a + b) + i by intros; omega] at s1 s2 s3 s4 s5 s6 s7
    linarith
  have c0 := chunk_spec 2 256 (by decide); rw [h0] at c0
  have c1 := chunk_spec 258 256 (by decide); rw [h1] at c1
  have c2 := chunk_spec 514 256 (by decide); rw [h2] at c2
  have c3 := chunk_spec 770 256 (by decide); rw [h3] at c3
  have c4 := chunk_spec 1026 256 (by decide); rw [h4] at c4
  have c5 := chunk_spec 1282 256 (by decide); rw [h5] at c5
  have c6 := chunk_spec 1538 256 (by decide); rw [h6] at c6
  have c7 := chunk_spec 1794 255 (by decide); rw [h7] at c7
  have hg1 : g 1 = ((10 ^ 52 : ℕ) : ℝ) * Real.pi / 4 := by
    dsimp only [g, S]; rw [Nat.cast_one, div_one, Real.arctan_one]; ring
  obtain ⟨hpLo, hpHi⟩ := pi_bounds
  change _ ≤ (S : ℝ) * angleSum 2048 ∧ (S : ℝ) * angleSum 2048 ≤ _
  rw [hIcc, hsplit, hg1]
  dsimp only [g]
  simp only [Int.cast_ofNat] at c0 c1 c2 c3 c4 c5 c6 c7
  have hpi4 : (31415926535897932384626433832795028841971693993750432 : ℝ) / 4 ≤
      ((10 ^ 52 : ℕ) : ℝ) * Real.pi / 4 ∧
      ((10 ^ 52 : ℕ) : ℝ) * Real.pi / 4 ≤
      (31415926535897932384626433832795028841971693993751764 : ℝ) / 4 :=
    ⟨div_le_div_of_nonneg_right hpLo (by norm_num), div_le_div_of_nonneg_right hpHi (by norm_num)⟩
  have htotLo := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add c0.1 c1.1) c2.1) c3.1) c4.1) c5.1) c6.1) c7.1
  have htotHi := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add c0.2 c1.2) c2.2) c3.2) c4.2) c5.2) c6.2) c7.2
  have hnumLo : (71411053037032980346039160316774888621428689589298078 : ℝ) =
      50672650191377314860194463837784820722956840925285070 +
      6902279573919111659740973902215055577444809342092446 +
      4044904856560982436182188902302427877938318733268237 +
      2871944704980389433749719781546924176195143747349087 +
      2228508970494695052569422318717252771446430912669814 +
      1821264151484533806089082501639190547109544191440082 +
      1540112739280408717423601040110114959580051361533391 +
      1329387848935544380089708032459101988757550375659951 := by norm_num
  have hnumHi : (71411053037032980346039160316774888621428689589327425 : ℝ) =
      50672650191377314860194463837784820722956840925290162 +
      6902279573919111659740973902215055577444809342096746 +
      4044904856560982436182188902302427877938318733271565 +
      2871944704980389433749719781546924176195143747352415 +
      2228508970494695052569422318717252771446430912673142 +
      1821264151484533806089082501639190547109544191443410 +
      1540112739280408717423601040110114959580051361536719 +
      1329387848935544380089708032459101988757550375663266 := by norm_num
  rw [hnumLo, hnumHi]
  exact ⟨by rw [add_comm]; exact add_le_add hpi4.1 htotLo, by rw [add_comm]; exact add_le_add htotHi hpi4.2⟩

theorem phase_offset_approx {n : ℕ} (hn : 1000000 ≤ n) :
    (3016403204675331978875316577968965406598997739391374 : ℝ) -
      ((10 ^ 52 : ℕ) : ℝ) * (1 / (8 * (n : ℝ) ^ 4)) ≤
      ((10 ^ 52 : ℕ) : ℝ) * (angleSum n - Real.log ((n : ℝ) + 1 / 2) -
        5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)) ∧
    ((10 ^ 52 : ℕ) : ℝ) * (angleSum n - Real.log ((n : ℝ) + 1 / 2) -
      5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)) ≤
      (3016403204675331978875316577968965406598997740986476 : ℝ) +
        ((10 ^ 52 : ℕ) : ℝ) * (1 / (8 * (n : ℝ) ^ 4)) := by
  let S : ℕ := 10 ^ 52
  obtain ⟨hlo, hhi⟩ := finite_estimate_k6 (by omega : 2048 ≤ n)
  have hSpos : (0 : ℝ) ≤ (S : ℝ) := by positivity
  have hloS := mul_le_mul_of_nonneg_left hlo hSpos
  have hhiS := mul_le_mul_of_nonneg_left hhi hSpos
  obtain ⟨hsLo, hsHi⟩ := anchor_2048_bounds
  have hl2048 : (76248630969869257662987138151257657025299626422416768 : ℝ) ≤
      (S : ℝ) * Real.log ((2048 : ℝ) + 1 / 2) ∧
      (S : ℝ) * Real.log ((2048 : ℝ) + 1 / 2) ≤
      76248630969869257662987138151257657025299626422418238 := by
    let eval2048 (N : ℕ) : ℕ × ℕ :=
      let k := (2048 : ℕ).log2
      let pw := 2 ^ (k + 1)
      let p := 2 * 2048 + 1 - pw
      let q := 2 * 2048 + 1 + pw
      let st : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
        (fun i acc =>
          let d := 2 * i + 1
          ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
            acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N
      (k * 6931471805599453094172321214581765680755001343602498 + 2 * st.2.2.1,
       k * 6931471805599453094172321214581765680755001343602621 + 2 * st.2.2.2 + 1)
    have hev : eval2048 56 =
        (76248630969869257662987138151257657025299626422416768,
         76248630969869257662987138151257657025299626422418238) := by
      dsimp -iota only [eval2048, S]; decide +kernel
    have aux (N : ℕ) (hN : N = 56)
        (hval : eval2048 N =
          (76248630969869257662987138151257657025299626422416768,
           76248630969869257662987138151257657025299626422418238)) :
        (76248630969869257662987138151257657025299626422416768 : ℝ) ≤
          (S : ℝ) * Real.log ((2048 : ℝ) + 1 / 2) ∧
        (S : ℝ) * Real.log ((2048 : ℝ) + 1 / 2) ≤
          76248630969869257662987138151257657025299626422418238 := by
      have hb := log_half_nat_bounds (n := 2048) (N := N) (by decide) hN
      change ((eval2048 N).1 : ℝ) ≤ (S : ℝ) * Real.log ((2048 : ℝ) + 1 / 2) ∧
        (S : ℝ) * Real.log ((2048 : ℝ) + 1 / 2) ≤ ((eval2048 N).2 : ℝ) at hb
      rw [hval] at hb
      simpa only [Nat.cast_ofNat] using hb
    exact aux 56 rfl hev
  let corrR (t : ℝ) : ℝ :=
    (5 : ℝ) / 24 / (t + 1 / 2) ^ 2 - (19 : ℝ) / 192 / (t + 1 / 2) ^ 4
    + (755 : ℝ) / 8064 / (t + 1 / 2) ^ 6 - (2537 : ℝ) / 18432 / (t + 1 / 2) ^ 8
    + (6585 : ℝ) / 22528 / (t + 1 / 2) ^ 10 - (895973 : ℝ) / 1032192 / (t + 1 / 2) ^ 12
  have hR2048 : (496462873800333314045747023400022988924362123 : ℝ) ≤ (S : ℝ) * corrR 2048 ∧
      (S : ℝ) * corrR 2048 ≤ 496462873800333314045747023400022988924362124 := by
    dsimp only [S, corrR]; norm_num
  have htail : (S : ℝ) * (25 / (7 * (2048 : ℝ) ^ 14)) ≤ 1563950 := by
    dsimp only [S]; norm_num
  have hR := corrR_approx hn
  change |corrR (n : ℝ) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)| ≤ 1 / (8 * (n : ℝ) ^ 4) at hR
  rw [abs_le] at hR
  have hRlo := mul_le_mul_of_nonneg_left hR.1 hSpos
  have hRhi := mul_le_mul_of_nonneg_left hR.2 hSpos
  change (S : ℝ) * (angleSum 2048 - Real.log ((2048 : ℝ) + 1 / 2) - corrR 2048 -
    25 / (7 * (2048 : ℝ) ^ 14)) ≤
    (S : ℝ) * (angleSum n - Real.log ((n : ℝ) + 1 / 2) - corrR (n : ℝ)) at hloS
  change (S : ℝ) * (angleSum n - Real.log ((n : ℝ) + 1 / 2) - corrR (n : ℝ)) ≤
    (S : ℝ) * (angleSum 2048 - Real.log ((2048 : ℝ) + 1 / 2) - corrR 2048) at hhiS
  change _ ≤ (S : ℝ) * angleSum 2048 at hsLo
  change (S : ℝ) * angleSum 2048 ≤ _ at hsHi
  rw [mul_sub, mul_sub, mul_sub] at hloS
  rw [mul_sub, mul_sub] at hloS hhiS
  rw [mul_sub, mul_neg] at hRlo
  rw [mul_sub] at hRhi
  change _ - (S : ℝ) * (1 / (8 * (n : ℝ) ^ 4)) ≤
      (S : ℝ) * (angleSum n - Real.log ((n : ℝ) + 1 / 2) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)) ∧
    (S : ℝ) * (angleSum n - Real.log ((n : ℝ) + 1 / 2) - 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)) ≤
      _ + (S : ℝ) * (1 / (8 * (n : ℝ) ^ 4))
  rw [mul_sub, mul_sub]
  constructor <;>
    linarith only [hloS, hhiS, hsLo, hsHi, hl2048.1, hl2048.2, hR2048.1, hR2048.2, htail, hRlo, hRhi]

theorem phase_offset_large {n : ℕ} (hn : 2 ^ 128 < n) :
    (3016403204675331978875316577968965406598997739391374 : ℝ) / 10 ^ 52 ≤
      angleSum n - Real.log ((n : ℝ) + 1 / 2) ∧
    angleSum n - Real.log ((n : ℝ) + 1 / 2) ≤
      (3016403204675331978875316577968965406598997740986477 : ℝ) / 10 ^ 52 := by
  have h1M : 1000000 ≤ n := by omega
  obtain ⟨hlo, hhi⟩ := phase_offset_approx h1M
  have hnR : (2 : ℝ) ^ 128 ≤ (n : ℝ) := by exact_mod_cast (show 2 ^ 128 ≤ n by omega)
  have h1 : 1 / (8 * (n : ℝ) ^ 4) ≤ 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) := by
    have hsq : ((n : ℝ) + 1 / 2) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have ha : 5 / (48 * (n : ℝ) ^ 2) ≤ 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hb : 1 / (8 * (n : ℝ) ^ 4) ≤ 5 / (48 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (6 : ℝ) ≤ 5 * (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  have h2 : ((10 ^ 52 : ℕ) : ℝ) * (5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) + 1 / (8 * (n : ℝ) ^ 4)) ≤ 1 := by
    have ha : 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hb : 1 / (8 * (n : ℝ) ^ 4) ≤ 1 / (8 * (n : ℝ) ^ 2) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hc : 5 / (24 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 2 := by
      have h : 5 / (24 * (n : ℝ) ^ 2) + 1 / (8 * (n : ℝ) ^ 2) = (1 / 3) * (1 / (n : ℝ) ^ 2) := by ring
      nlinarith [show (0 : ℝ) < 1 / (n : ℝ) ^ 2 by positivity]
    have hd : ((10 ^ 52 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      have hpow : ((10 ^ 52 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 128) ^ 2 := by norm_num
      nlinarith
    have hSpos : (0 : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show 5 / (24 * ((n : ℝ) + 1 / 2) ^ 2) + 1 / (8 * (n : ℝ) ^ 4) ≤ 1 / (n : ℝ) ^ 2 by linarith) hSpos]
  have hSpos : (0 : ℝ) < (10 : ℝ) ^ 52 := by positivity
  have hScast : ((10 ^ 52 : ℕ) : ℝ) = (10 : ℝ) ^ 52 := by norm_num
  rw [hScast] at hlo hhi h2
  rw [mul_sub] at hlo hhi
  rw [mul_add] at h2
  have h1S := mul_le_mul_of_nonneg_left h1 hSpos.le
  rw [div_le_iff₀ hSpos, le_div_iff₀ hSpos]
  constructor <;> linarith

lemma angleSum_monotone : Monotone angleSum := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [angleSum, sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  exact le_add_of_nonneg_right (Real.arctan_nonneg.mpr (by positivity))

theorem angleSum_int_bounds_gen {n N : ℕ} (hn : 1000000 ≤ n) (hN : N = 56) :
    let S : ℕ := 10 ^ 52
    let k := n.log2
    let pw := 2 ^ (k + 1)
    let p := 2 * n + 1 - pw
    let q := 2 * n + 1 + pw
    let st : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
      (fun i acc =>
        let d := 2 * i + 1
        ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
          acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N
    let logLo := k * 6931471805599453094172321214581765680755001343602498 + 2 * st.2.2.1
    let logHi := k * 6931471805599453094172321214581765680755001343602621 + 2 * st.2.2.2 + 1
    let alo : ℤ := (logLo : ℤ) + 3016403204675331978875316577968965406598997739391374 +
      ((5 * S / (6 * (2 * n + 1) ^ 2) : ℕ) : ℤ) - ((S / (8 * n ^ 4) + 1 : ℕ) : ℤ)
    let ahi : ℤ := (logHi : ℤ) + 3016403204675331978875316577968965406598997740986476 +
      ((5 * S / (6 * (2 * n + 1) ^ 2) + 1 : ℕ) : ℤ) + ((S / (8 * n ^ 4) + 1 : ℕ) : ℤ)
    (alo : ℝ) ≤ (S : ℝ) * angleSum n ∧ (S : ℝ) * angleSum n ≤ (ahi : ℝ) := by
  subst hN
  let S : ℕ := 10 ^ 52
  obtain ⟨hcLo, hcHi⟩ := phase_offset_approx hn
  obtain ⟨hlLo, hlHi⟩ := log_half_nat_bounds (by omega : 1 ≤ n) rfl
  have h5_eq : (S : ℝ) * (5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)) =
      ((5 * S : ℕ) : ℝ) / ((6 * (2 * n + 1) ^ 2 : ℕ) : ℝ) := by
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1 / 2) = (2 * (n : ℝ) + 1) / 2 := by ring
    rw [h2]; push_cast; field_simp [h1]; ring
  have h5_lo : ((5 * S / (6 * (2 * n + 1) ^ 2) : ℕ) : ℝ) ≤
      (S : ℝ) * (5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)) := by
    rw [h5_eq]; exact nat_div_le_real _ _ (by positivity)
  have h5_hi : (S : ℝ) * (5 / (24 * ((n : ℝ) + 1 / 2) ^ 2)) ≤
      ((5 * S / (6 * (2 * n + 1) ^ 2) + 1 : ℕ) : ℝ) := by
    rw [h5_eq, Nat.cast_add, Nat.cast_one]; exact real_div_le_nat_div_add_one _ _ (by positivity)
  have h8_hi : (S : ℝ) * (1 / (8 * (n : ℝ) ^ 4)) ≤ ((S / (8 * n ^ 4) + 1 : ℕ) : ℝ) := by
    have h8_eq : (S : ℝ) * (1 / (8 * (n : ℝ) ^ 4)) = (S : ℝ) / ((8 * n ^ 4 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h8_eq, Nat.cast_add, Nat.cast_one]
    exact real_div_le_nat_div_add_one _ _ (by positivity)
  dsimp only at hlLo hlHi ⊢
  rw [mul_sub, mul_sub] at hcLo hcHi
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  constructor <;> linarith

/- ### 4. Grid approximation from integer slope -/

private lemma scaled_coordinates (n : ℕ) :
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

private lemma arctan_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := fun u hu => by
    simpa only [Real.tan_arctan] using Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up t h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using up (-t) (neg_nonneg.mpr h.le)

private lemma complementary_angles (n : ℕ) :
    (∑ j ∈ Icc 1 n, Real.arctan j) + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  unfold angleSum
  rw [← sum_add_distrib]
  calc _ = ∑ _j ∈ Icc 1 n, Real.pi / 2 := by
        apply sum_congr rfl; intro j hj
        have hp : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
        rw [one_div, Real.arctan_inv_of_pos hp]; ring
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

theorem close_to_grid_any {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    ∃ j : ℤ, |angleSum n - (j : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| := by
  by_cases hz : m = 0
  · subst m
    obtain ⟨c, _, _, hsin⟩ := scaled_coordinates n
    have hzero : Real.sin (∑ k ∈ Icc 1 n, Real.arctan k) = 0 := by
      simpa only [hm, mul_zero, Int.cast_zero] using hsin
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hzero
    refine ⟨(n : ℤ) - 2 * k, ?_⟩
    have heq : angleSum n - (((n : ℤ) - 2 * k : ℤ) : ℝ) * (Real.pi / 2) = 0 := by
      push_cast; linarith only [complementary_angles n, hk]
    rw [heq]; simp
  · let θ := ∑ k ∈ Icc 1 n, Real.arctan k
    let ε := Real.arctan (1 / (m : ℝ))
    obtain ⟨c, _, hcos, hsin⟩ := scaled_coordinates n
    have hε : Real.sin ε = (1 / (m : ℝ)) * Real.cos ε := by
      apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
      exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
    have zm : (m : ℝ) ≠ 0 := by exact_mod_cast hz
    have hzero : Real.cos (θ + ε) = 0 := by
      rw [Real.cos_add, hε]; dsimp only [θ]; rw [hcos, hsin, hm, Int.cast_mul]; field_simp; ring
    obtain ⟨r, hr⟩ := Real.cos_eq_zero_iff.mp hzero
    let j : ℤ := n - (2 * r + 1)
    have hs := complementary_angles n
    change θ + angleSum n = _ at hs
    have he : angleSum n - (j : ℝ) * (Real.pi / 2) = ε := by
      dsimp only [j]; push_cast; linarith only [hs, hr]
    refine ⟨j, ?_⟩
    rw [he]
    simpa only [ε, abs_div, abs_one] using arctan_abs (1 / (m : ℝ))

/- ### 5. Smooth-Lucas primality and two-prime slope lower bound -/

theorem prime_of_smooth_lucas (p k a : ℕ) (primes : List ℕ) (exps : List ℕ)
    (hs : p - 1 = k ^ 2)
    (hf : (List.zipWith (fun q e => q ^ e) primes exps).prod = k)
    (hp : ∀ q ∈ primes, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧
      primes.all (fun q => decide ((v ((p - 1) / q) : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ primes.all (fun q => decide ((v ((p - 1) / q) : ZMod p) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec' with
    | zero => simp [v]
    | bit b n hb ih =>
      dsimp only [v] at ih ⊢
      rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
      cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hq_dvd_k : q ∣ k := hq.dvd_of_dvd_pow (hs ▸ hd)
    have hmem : q ∈ primes := by
      rw [← hf] at hq_dvd_k
      have aux : ∀ (ps es : List ℕ), (∀ r ∈ ps, r.Prime) →
          q ∣ (List.zipWith (fun r e => r ^ e) ps es).prod → q ∈ ps := by
        intro ps
        induction ps with
        | nil =>
          intro es _ hdiv
          simp only [List.zipWith_nil_left, List.prod_nil] at hdiv
          exact absurd (Nat.le_of_dvd (by decide) hdiv) (by have := hq.two_le; omega)
        | cons r rs ih =>
          intro es hps hdiv
          cases es with
          | nil =>
            simp only [List.zipWith_nil_right, List.prod_nil] at hdiv
            exact absurd (Nat.le_of_dvd (by decide) hdiv) (by have := hq.two_le; omega)
          | cons e es' =>
            simp only [List.zipWith_cons_cons, List.prod_cons] at hdiv
            rcases hq.dvd_mul.mp hdiv with h1 | h2
            · have hr := hps r (List.mem_cons_self ..)
              have hqr : q ∣ r := hq.dvd_of_dvd_pow h1
              have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
              exact heq ▸ List.mem_cons_self ..
            · exact List.mem_cons_of_mem r (ih es' (fun x hx => hps x (List.mem_cons_of_mem r hx)) h2)
      exact aux primes exps hp hq_dvd_k
    have hv := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rwa [hpow] at hv

theorem two_prime_slope_bound {k₁ k₂ p₁ p₂ : ℕ} {m : ℤ}
    (hk : k₁ < k₂) (hk₂p : k₂ < p₂)
    (h1 : (m : ZMod p₁) = (k₁ : ZMod p₁))
    (h2 : (m : ZMod p₂) = (k₂ : ZMod p₂)) :
    (p₁ : ℤ) - (k₁ : ℤ) ≤ |m| := by
  have hd1 : (p₁ : ℤ) ∣ m - (k₁ : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (k₁ : ℤ) m p₁).mp
      (by simpa only [Int.cast_natCast] using h1.symm)
  have hd2 : (p₂ : ℤ) ∣ m - (k₂ : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (k₂ : ℤ) m p₂).mp
      (by simpa only [Int.cast_natCast] using h2.symm)
  have hne : m ≠ (k₁ : ℤ) := by
    intro hm
    rw [hm] at hd2
    have hd2' : (p₂ : ℤ) ∣ (k₂ : ℤ) - (k₁ : ℤ) := by
      simpa only [neg_sub] using hd2.neg_right
    have hd2nat : p₂ ∣ k₂ - k₁ := by
      have : ((k₂ - k₁ : ℕ) : ℤ) = (k₂ : ℤ) - (k₁ : ℤ) := by omega
      exact_mod_cast (this ▸ hd2')
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd2nat
  rcases hd1 with ⟨q, hq⟩
  have hqne : q ≠ 0 := by intro h0; subst h0; apply hne; omega
  rcases lt_or_gt_of_ne hqne with hneg | hpos
  · have : m ≤ (k₁ : ℤ) - (p₁ : ℤ) := by nlinarith
    have := neg_le_abs m
    linarith
  · have : (p₁ : ℤ) + (k₁ : ℤ) ≤ m := by nlinarith
    have := le_abs_self m
    linarith

/- ### 6. Reusable half-turn crossing gap lemmas -/

private lemma int_div_two_le_real (a : ℤ) : (((a / 2 : ℤ) : ℝ) * 2) ≤ (a : ℝ) := by
  have h : (a / 2) * 2 ≤ a := by omega
  exact_mod_cast h

private lemma real_lt_int_div_two_add_one (a : ℤ) : (a : ℝ) < (((a / 2 + 1 : ℤ) : ℝ) * 2) := by
  have h : a < (a / 2 + 1) * 2 := by omega
  exact_mod_cast h

theorem crossing_gap_of_bounds {j l : ℕ} {M alo ahi : ℤ}
    (hl : ((10 ^ 52 : ℕ) : ℝ) * angleSum l ≤ (ahi : ℝ))
    (hr : (alo : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) * angleSum (l + 1))
    (hleft : ahi + M < ((j : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2)
    (hright : ((j : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M < alo)
    (n : ℕ) :
    (M : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| := by
  obtain ⟨hpLo, hpHi⟩ := pi_bounds
  have hSpos : (0 : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) := by positivity
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hrearr : ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) * 2 =
      (j : ℝ) * (((10 ^ 52 : ℕ) : ℝ) * Real.pi) := by ring
  have hpi_lo : ((((j : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 : ℤ) : ℝ) ≤
      ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) := by
    have hdiv : ((((j : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 : ℤ) : ℝ) * 2 ≤
        (j : ℝ) * (31415926535897932384626433832795028841971693993750432 : ℝ) := by
      have h1 := int_div_two_le_real ((j : ℤ) * 31415926535897932384626433832795028841971693993750432)
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h1
    have hmul := mul_le_mul_of_nonneg_left hpLo hj0
    exact le_of_mul_le_mul_right ((hdiv.trans hmul).trans_eq hrearr.symm) (by norm_num : (0 : ℝ) < 2)
  have hpi_hi : ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) ≤
      ((((j : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 : ℤ) : ℝ) := by
    have hdiv : (j : ℝ) * (31415926535897932384626433832795028841971693993751764 : ℝ) <
        ((((j : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 : ℤ) : ℝ) * 2 := by
      have h1 := real_lt_int_div_two_add_one ((j : ℤ) * 31415926535897932384626433832795028841971693993751764)
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h1
    have hmul := mul_le_mul_of_nonneg_left hpHi hj0
    exact le_of_lt (lt_of_mul_lt_mul_right ((hrearr.trans_le hmul).trans_lt hdiv) (by norm_num : (0 : ℝ) ≤ 2))
  rw [← abs_of_nonneg hSpos, ← abs_mul, mul_sub]
  by_cases hn : n ≤ l
  · have hmon : ((10 ^ 52 : ℕ) : ℝ) * angleSum n ≤ ((10 ^ 52 : ℕ) : ℝ) * angleSum l :=
      mul_le_mul_of_nonneg_left (angleSum_monotone hn) hSpos
    have hlt : (ahi : ℝ) + (M : ℝ) <
        ((((j : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 : ℤ) : ℝ) := by
      have h1 := Int.cast_lt (R := ℝ).mpr hleft
      simpa only [Int.cast_add] using h1
    have hstep : (M : ℝ) < -(((10 ^ 52 : ℕ) : ℝ) * angleSum n - ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2))) := by
      have h1 : ((10 ^ 52 : ℕ) : ℝ) * angleSum n + (M : ℝ) <
          ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) :=
        lt_of_le_of_lt (add_le_add (hmon.trans hl) le_rfl) (hlt.trans_le hpi_lo)
      linarith only [h1]
    exact hstep.trans_le (neg_le_abs _)
  · have hmon : ((10 ^ 52 : ℕ) : ℝ) * angleSum (l + 1) ≤ ((10 ^ 52 : ℕ) : ℝ) * angleSum n :=
      mul_le_mul_of_nonneg_left (angleSum_monotone (by omega)) hSpos
    have hlt : ((((j : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 : ℤ) : ℝ) +
        (M : ℝ) < (alo : ℝ) := by
      have h1 := Int.cast_lt (R := ℝ).mpr hright
      simpa only [Int.cast_add] using h1
    have hstep : (M : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * angleSum n - ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) := by
      have h1 : ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) + (M : ℝ) <
          ((10 ^ 52 : ℕ) : ℝ) * angleSum n :=
        lt_of_le_of_lt (add_le_add hpi_hi le_rfl) (hlt.trans_le (hr.trans hmon))
      linarith only [h1]
    exact hstep.trans_le (le_abs_self _)

theorem lower_boundary_gap {n0 j0 : ℕ} {M alo : ℤ}
    (ha : (alo : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) * angleSum n0)
    (hchk : ((j0 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M < alo)
    {n : ℕ} (hn : n0 ≤ n) {j : ℤ} (hj : j ≤ (j0 : ℤ)) :
    (M : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| := by
  obtain ⟨_, hpHi⟩ := pi_bounds
  have hSpos : (0 : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) := by positivity
  have hj0 : (0 : ℝ) ≤ (j0 : ℝ) := Nat.cast_nonneg j0
  have hrearr : ((10 ^ 52 : ℕ) : ℝ) * ((j0 : ℝ) * (Real.pi / 2)) * 2 =
      (j0 : ℝ) * (((10 ^ 52 : ℕ) : ℝ) * Real.pi) := by ring
  have hpi_hi : ((10 ^ 52 : ℕ) : ℝ) * ((j0 : ℝ) * (Real.pi / 2)) ≤
      ((((j0 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 : ℤ) : ℝ) := by
    have hdiv : (j0 : ℝ) * (31415926535897932384626433832795028841971693993751764 : ℝ) <
        ((((j0 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 : ℤ) : ℝ) * 2 := by
      have h1 := real_lt_int_div_two_add_one ((j0 : ℤ) * 31415926535897932384626433832795028841971693993751764)
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h1
    have hmul := mul_le_mul_of_nonneg_left hpHi hj0
    exact le_of_lt (lt_of_mul_lt_mul_right ((hrearr.trans_le hmul).trans_lt hdiv) (by norm_num : (0 : ℝ) ≤ 2))
  have hjle : ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) ≤
      ((10 ^ 52 : ℕ) : ℝ) * ((j0 : ℝ) * (Real.pi / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)) hSpos
  have hmon : ((10 ^ 52 : ℕ) : ℝ) * angleSum n0 ≤ ((10 ^ 52 : ℕ) : ℝ) * angleSum n :=
    mul_le_mul_of_nonneg_left (angleSum_monotone hn) hSpos
  have hlt : ((((j0 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 : ℤ) : ℝ) +
      (M : ℝ) < (alo : ℝ) := by
    have h1 := Int.cast_lt (R := ℝ).mpr hchk
    simpa only [Int.cast_add] using h1
  rw [← abs_of_nonneg hSpos, ← abs_mul, mul_sub]
  have hstep : (M : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * angleSum n - ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) := by
    have h1 : ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) + (M : ℝ) <
        ((10 ^ 52 : ℕ) : ℝ) * angleSum n :=
      lt_of_le_of_lt (add_le_add (hjle.trans hpi_hi) le_rfl) (hlt.trans_le (ha.trans hmon))
    linarith only [h1]
  exact hstep.trans_le (le_abs_self _)

theorem upper_boundary_gap {n1 j1 : ℕ} {M ahi : ℤ}
    (ha : ((10 ^ 52 : ℕ) : ℝ) * angleSum n1 ≤ (ahi : ℝ))
    (hchk : ahi + M < ((j1 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2)
    {n : ℕ} (hn : n ≤ n1) {j : ℤ} (hj : (j1 : ℤ) ≤ j) :
    (M : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| := by
  obtain ⟨hpLo, _⟩ := pi_bounds
  have hSpos : (0 : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) := by positivity
  have hj1 : (0 : ℝ) ≤ (j1 : ℝ) := Nat.cast_nonneg j1
  have hrearr : ((10 ^ 52 : ℕ) : ℝ) * ((j1 : ℝ) * (Real.pi / 2)) * 2 =
      (j1 : ℝ) * (((10 ^ 52 : ℕ) : ℝ) * Real.pi) := by ring
  have hpi_lo : ((((j1 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 : ℤ) : ℝ) ≤
      ((10 ^ 52 : ℕ) : ℝ) * ((j1 : ℝ) * (Real.pi / 2)) := by
    have hdiv : ((((j1 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 : ℤ) : ℝ) * 2 ≤
        (j1 : ℝ) * (31415926535897932384626433832795028841971693993750432 : ℝ) := by
      have h1 := int_div_two_le_real ((j1 : ℤ) * 31415926535897932384626433832795028841971693993750432)
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h1
    have hmul := mul_le_mul_of_nonneg_left hpLo hj1
    exact le_of_mul_le_mul_right ((hdiv.trans hmul).trans_eq hrearr.symm) (by norm_num : (0 : ℝ) < 2)
  have hjge : ((10 ^ 52 : ℕ) : ℝ) * ((j1 : ℝ) * (Real.pi / 2)) ≤
      ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)) hSpos
  have hmon : ((10 ^ 52 : ℕ) : ℝ) * angleSum n ≤ ((10 ^ 52 : ℕ) : ℝ) * angleSum n1 :=
    mul_le_mul_of_nonneg_left (angleSum_monotone hn) hSpos
  have hlt : (ahi : ℝ) + (M : ℝ) <
      ((((j1 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 : ℤ) : ℝ) := by
    have h1 := Int.cast_lt (R := ℝ).mpr hchk
    simpa only [Int.cast_add] using h1
  rw [← abs_of_nonneg hSpos, ← abs_mul, mul_sub]
  have hstep : (M : ℝ) < -(((10 ^ 52 : ℕ) : ℝ) * angleSum n - ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2))) := by
    have h1 : ((10 ^ 52 : ℕ) : ℝ) * angleSum n + (M : ℝ) <
        ((10 ^ 52 : ℕ) : ℝ) * ((j : ℝ) * (Real.pi / 2)) :=
      lt_of_le_of_lt (add_le_add (hmon.trans ha) le_rfl) (hlt.trans_le (hpi_lo.trans hjge))
    linarith only [h1]
  exact hstep.trans_le (neg_le_abs _)

/- ### 7. Exclusion of 1000000 < n <= 2^65 -/

private lemma jump1_p1 : Nat.Prime 454778996574410566219877 := by
  apply prime_of_smooth_lucas 454778996574410566219877 674373039626 2 [2, 11, 13] [1, 10, 1]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma jump1_p2 : Nat.Prime 501782038739698265384837 := by
  apply prime_of_smooth_lucas 501782038739698265384837 708365752094 2 [2, 7, 11, 13] [1, 1, 6, 4]
  · decide
  · decide
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma partA_gap {n : ℕ} (lo : 1000001 ≤ n) (hi : n ≤ 2 ^ 65) (j : ℤ) :
    ((3 * 10 ^ 28 : ℤ) : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| := by
  let S : ℕ := 10 ^ 52
  let M : ℤ := 3 * 10 ^ 28
  let angleB (N t : ℕ) : ℤ × ℤ :=
    let k := t.log2
    let pw := 2 ^ (k + 1)
    let p := 2 * t + 1 - pw
    let q := 2 * t + 1 + pw
    let st : ℕ × ℕ × ℕ × ℕ := Nat.rec ((S * p) / q, (S * p) / q + 1, 0, 0)
      (fun i acc =>
        let d := 2 * i + 1
        ((acc.1 * (p * p)) / (q * q), (acc.2.1 * (p * p)) / (q * q) + 1,
          acc.2.2.1 + acc.1 / d, acc.2.2.2 + acc.2.1 / d + 1)) N
    let logLo := k * 6931471805599453094172321214581765680755001343602498 + 2 * st.2.2.1
    let logHi := k * 6931471805599453094172321214581765680755001343602621 + 2 * st.2.2.2 + 1
    ((logLo : ℤ) + 3016403204675331978875316577968965406598997739391374 +
      ((5 * S / (6 * (2 * t + 1) ^ 2) : ℕ) : ℤ) - ((S / (8 * t ^ 4) + 1 : ℕ) : ℤ),
     (logHi : ℤ) + 3016403204675331978875316577968965406598997740986476 +
      ((5 * S / (6 * (2 * t + 1) ^ 2) + 1 : ℕ) : ℤ) + ((S / (8 * t ^ 4) + 1 : ℕ) : ℤ))
  let chk (N : ℕ) (r : ℕ × ℕ) : Bool :=
    decide (1000000 ≤ r.2 ∧
      (angleB N r.2).2 + M < ((r.1 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 ∧
      ((r.1 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M <
        (angleB N (r.2 + 1)).1)
  let rows1 : List (ℕ × ℕ) :=
    [(9, 1020217), (10, 4907733), (11, 23608544), (12, 113568370), (13, 546318079),
     (14, 2628050765), (15, 12642178764), (16, 60814914994), (17, 292548773007), (18, 1407299255385)]
  let rows2 : List (ℕ × ℕ) :=
    [(19, 6769781236283), (20, 32565879511227), (21, 156657426780003), (22, 753597008085443),
     (23, 3625161361758188), (24, 17438756733087322), (25, 83888744816673797),
     (26, 403544909458183689), (27, 1941243659152303443), (28, 9338308713294568469)]
  have hchk1 : rows1.all (chk 56) = true := by dsimp -iota only [rows1, chk, angleB, S, M]; decide +kernel
  have hchk2 : rows2.all (chk 56) = true := by dsimp -iota only [rows2, chk, angleB, S, M]; decide +kernel
  have hlo_chk : ((8 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M <
      (angleB 56 1000001).1 := by
    dsimp -iota only [angleB, S, M]; decide +kernel
  have hhi_chk : (angleB 56 (2 ^ 65)).2 + M <
      ((29 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2 := by
    dsimp -iota only [angleB, S, M]; decide +kernel
  have aux (N : ℕ) (hN : N = 56)
      (hc1 : rows1.all (chk N) = true) (hc2 : rows2.all (chk N) = true)
      (hlo : ((8 : ℤ) * 31415926535897932384626433832795028841971693993751764) / 2 + 1 + M <
        (angleB N 1000001).1)
      (hhi : (angleB N (2 ^ 65)).2 + M <
        ((29 : ℤ) * 31415926535897932384626433832795028841971693993750432) / 2) :
      ((3 * 10 ^ 28 : ℤ) : ℝ) < ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| := by
    by_cases hj8 : j ≤ 8
    · exact lower_boundary_gap (angleSum_int_bounds_gen (n := 1000001) (by decide) hN).1 hlo lo hj8
    by_cases hj29 : 29 ≤ j
    · exact upper_boundary_gap (angleSum_int_bounds_gen (n := 2 ^ 65) (by decide) hN).2 hhi hi hj29
    have hjcast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast (show (j.toNat : ℤ) = j by omega)
    rw [← hjcast]
    have hmem : ∃ l, (j.toNat, l) ∈ rows1 ∨ (j.toNat, l) ∈ rows2 := by
      have hjlo : 9 ≤ j.toNat := by omega
      have hjhi : j.toNat ≤ 28 := by omega
      interval_cases j.toNat
      · exact ⟨1020217, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨4907733, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨23608544, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨113568370, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨546318079, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨2628050765, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨12642178764, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨60814914994, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨292548773007, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨1407299255385, Or.inl (by dsimp only [rows1]; decide)⟩
      · exact ⟨6769781236283, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨32565879511227, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨156657426780003, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨753597008085443, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨3625161361758188, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨17438756733087322, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨83888744816673797, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨403544909458183689, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨1941243659152303443, Or.inr (by dsimp only [rows2]; decide)⟩
      · exact ⟨9338308713294568469, Or.inr (by dsimp only [rows2]; decide)⟩
    obtain ⟨l, hl | hl⟩ := hmem
    · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true (List.all_eq_true.mp hc1 (j.toNat, l) hl)
      exact crossing_gap_of_bounds (angleSum_int_bounds_gen h1 hN).2
        (angleSum_int_bounds_gen (by omega : 1000000 ≤ l + 1) hN).1 h2 h3 n
    · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true (List.all_eq_true.mp hc2 (j.toNat, l) hl)
      exact crossing_gap_of_bounds (angleSum_int_bounds_gen h1 hN).2
        (angleSum_int_bounds_gen (by omega : 1000000 ≤ l + 1) hN).1 h2 h3 n
  exact aux 56 rfl hchk1 hchk2 hlo_chk hhi_chk

theorem exclude_up_to_2pow65 {n : ℕ} {m : ℤ} (lo : 1000000 < n) (hi : n ≤ 2 ^ 65)
    (large : n ≤ 900000000000 → (10 : ℤ) ^ 119 ≤ |m|)
    (signed : ∀ k p : ℕ, 1 ≤ k → k ≤ n → p.Prime → n + k < p → p ∣ 1 + k ^ 2 →
      (m : ZMod p) = (k : ZMod p))
    (hm : B n = A n * m) : False := by
  have hm_big : (4 * 10 ^ 23 : ℤ) ≤ |m| := by
    by_cases h9 : n ≤ 900000000000
    · exact (by norm_num : (4 * 10 ^ 23 : ℤ) ≤ 10 ^ 119).trans (large h9)
    · have h1 := signed 674373039626 454778996574410566219877 (by decide) (by omega)
        jump1_p1 (by omega) (by decide)
      have h2 := signed 708365752094 501782038739698265384837 (by decide) (by omega)
        jump1_p2 (by omega) (by decide)
      have hb := two_prime_slope_bound (by decide) (by decide) h1 h2
      omega
  obtain ⟨j, hj⟩ := close_to_grid_any hm
  have hSpos : (0 : ℝ) ≤ ((10 ^ 52 : ℕ) : ℝ) := by positivity
  have hmR : (4 * 10 ^ 23 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm_big
  have hinv : ((10 ^ 52 : ℕ) : ℝ) * (1 / |(m : ℝ)|) ≤ ((3 * 10 ^ 28 : ℤ) : ℝ) := by
    have h1 : 1 / |(m : ℝ)| ≤ 1 / (4 * 10 ^ 23 : ℝ) := one_div_le_one_div_of_le (by positivity) hmR
    have h2 : ((10 ^ 52 : ℕ) : ℝ) * (1 / (4 * 10 ^ 23 : ℝ)) ≤ ((3 * 10 ^ 28 : ℤ) : ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h1 hSpos]
  have hbound : ((10 ^ 52 : ℕ) : ℝ) * |angleSum n - (j : ℝ) * (Real.pi / 2)| ≤ ((3 * 10 ^ 28 : ℤ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hj hSpos).trans hinv
  exact (not_lt_of_ge hbound) (partA_gap (by omega) hi j)

end ArctanPhase45

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2

open Arxiv.«2607.05739»

/-- Exclude integer slopes in the 65-bit to 128-bit range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ^ 65 < n → n ≤ 2 ^ 128 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    ∀ m : ℤ, |m| ≤ 2 * (n.factorial : ℤ) →
      (∀ k p : ℕ, 1 ≤ k → k ≤ n → p.Prime → n + k < p → p ∣ 1 + k ^ 2 →
        (m : ZMod p) = (k : ZMod p)) →
      B n ≠ A n * m

/-- Exclude surviving integer slopes above 2^128 in 46-digit bands around even multiples of pi/2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ^ 128 < n →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    let S : ℤ := 2 ^ 96 * ((n : ℤ) + 1) ^ 6
    let w : ℕ → ℤ × ℤ := Nat.rec (S, 0) (fun j z =>
      (z.1 / ((j + 1 : ℕ) : ℤ) - z.2, z.1 + z.2 / ((j + 1 : ℕ) : ℤ)))
    ∀ (m k : ℤ), |m| ≤ 2 * (n.factorial : ℤ) →
      |(w n).2 - m * (w n).1| ≤ 4 * (n : ℤ) * (1 + |m|) →
      (∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n + a < p → p ∣ 1 + a ^ 2 →
        (m : ZMod p) = (a : ZMod p)) →
      let x := Real.log ((n : ℝ) + 1 / 2) - (k : ℝ) * Real.pi
      (-(1 / |(m : ℝ)|) - (3016403204675331978875316577968965406598997740986477 : ℝ) / 10 ^ 52 ≤ x) →
      x ≤ 1 / |(m : ℝ)| - (3016403204675331978875316577968965406598997739391374 : ℝ) / 10 ^ 52 →
      B n ≠ A n * m

/-- Exclude surviving integer slopes above 2^128 in 46-digit bands around odd multiples of pi/2. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ^ 128 < n →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    let S : ℤ := 2 ^ 96 * ((n : ℤ) + 1) ^ 6
    let w : ℕ → ℤ × ℤ := Nat.rec (S, 0) (fun j z =>
      (z.1 / ((j + 1 : ℕ) : ℤ) - z.2, z.1 + z.2 / ((j + 1 : ℕ) : ℤ)))
    ∀ (m k : ℤ), |m| ≤ 2 * (n.factorial : ℤ) →
      |(w n).2 - m * (w n).1| ≤ 4 * (n : ℤ) * (1 + |m|) →
      (∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n + a < p → p ∣ 1 + a ^ 2 →
        (m : ZMod p) = (a : ZMod p)) →
      let x := Real.log ((n : ℝ) + 1 / 2) - ((k : ℝ) + 1 / 2) * Real.pi
      (-(1 / |(m : ℝ)|) - (3016403204675331978875316577968965406598997740986477 : ℝ) / 10 ^ 52 ≤ x) →
      x ≤ 1 / |(m : ℝ)| - (3016403204675331978875316577968965406598997739391374 : ℝ) / 10 ^ 52 →
      B n ≠ A n * m

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1.H2 := by
  intro mid even odd n lo inert _ S w m mb large win signed hm
  by_cases h65 : n ≤ 2 ^ 65
  · exact ArctanPhase45.exclude_up_to_2pow65 lo h65 large signed hm
  by_cases h128 : n ≤ 2 ^ 128
  · exact mid n (by omega) h128 inert m mb signed hm
  have hgt : 2 ^ 128 < n := by omega
  obtain ⟨j, hj⟩ := ArctanPhase45.close_to_grid_any hm
  obtain ⟨hl, hu⟩ := abs_le.mp hj
  obtain ⟨ol, ou⟩ := ArctanPhase45.phase_offset_large hgt
  let k : ℤ := j / 2
  rcases (show j = 2 * k ∨ j = 2 * k + 1 by dsimp [k]; omega) with he | he
  · have hj' : (j : ℝ) = 2 * (k : ℝ) := by exact_mod_cast he
    apply even n hgt inert m k mb win signed _ _ hm <;>
      rw [hj'] at hl hu <;> linarith only [hl, hu, ol, ou]
  · have hj' : (j : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast he
    apply odd n hgt inert m k mb win signed _ _ hm <;>
      rw [hj'] at hl hu <;> linarith only [hl, hu, ol, ou]

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2
