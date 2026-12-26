import OMAReductions.R_mo_235576_R1_H2_R1

-- Reduction mo-235576.R1.H2.R1.H1.R1 of step mo-235576.R1.H2.R1.H1
-- Credit: @xup5

/-!
# The q = 3 step of MathOverflow 235576 for at most three prime factors

The step asks that `σ(2b²) ≠ 4b² - 1`, i.e. `3σ(b²) ≠ 4b² - 1`, for odd `b > 1` that is not a prime
power and has all prime factors above 3. This file proves it when `b` has two or three distinct
prime factors and leaves the cases of four and of at least five distinct prime factors.

* Two primes `p < r`: the ratio bounds `3pr > 4(p-1)(r-1)` and
  `3(p²+p+1)(r²+r+1) < 4p²r²` force `p ≤ 10`, `r ≤ 16`; no pair passes (kernel check).
* Three primes `p < r < s`: the same bounds force `p ≤ 10`, `r ≤ 31`, `s < 256`. For each remaining
  triple, one prime power is bounded (`C·x < 9rs`), then a second one, and the third is fixed by a
  linear equation. The search is written as Boolean functions, evaluated by `decide +kernel`, and
  shown sound by the lemmas `inner_sound`, `first_sound`, `check_sound`, `box_sound`. The functions
  are passed as arguments with their defining equations, since a reduction may define only `H1`, `H2`.
-/

namespace OMA.R_mo_235576_R1_H2_R1_H1_R1


open ArithmeticFunction

/-- `σ(p^k)·(p-1) = p^(k+1) - 1` in ℤ. -/
theorem sigma_pp_int {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((sigma 1 (p ^ k) : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  exact geom_sum_mul (p : ℤ) (k + 1)

theorem three_prime_eq3 {p r s a c e : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (heq : 3 * sigma 1 ((p ^ a * r ^ c * s ^ e) ^ 2) = 4 * (p ^ a * r ^ c * s ^ e) ^ 2 - 1) :
    3 * ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) *
        ((s : ℤ) * (s : ℤ) ^ (2 * e) - 1) =
      (4 * (p : ℤ) ^ (2 * a) * (r : ℤ) ^ (2 * c) * (s : ℤ) ^ (2 * e) - 1) *
        (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by
  have hp0 := hp.pos
  have hr0 := hr.pos
  have hs0 := hs.pos
  have hb2 : (p ^ a * r ^ c * s ^ e) ^ 2 = p ^ (2 * a) * r ^ (2 * c) * s ^ (2 * e) := by ring
  have cps : Nat.Coprime (p ^ (2 * a)) (s ^ (2 * e)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hs).mpr hps)
  have crs : Nat.Coprime (r ^ (2 * c)) (s ^ (2 * e)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hs).mpr hrs)
  have cpr : Nat.Coprime (p ^ (2 * a)) (r ^ (2 * c)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hr).mpr hpr)
  have hσ : sigma 1 ((p ^ a * r ^ c * s ^ e) ^ 2) =
      sigma 1 (p ^ (2 * a)) * sigma 1 (r ^ (2 * c)) * sigma 1 (s ^ (2 * e)) := by
    rw [hb2, isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.mul_left cps crs),
      isMultiplicative_sigma.map_mul_of_coprime cpr]
  have hpos : 0 < (p ^ a * r ^ c * s ^ e) ^ 2 := by positivity
  have h1 : 1 ≤ 4 * (p ^ a * r ^ c * s ^ e) ^ 2 := by omega
  have H := congrArg (Nat.cast : ℕ → ℤ) heq
  rw [Nat.cast_mul, Nat.cast_sub h1, hσ, hb2] at H
  push_cast at H
  have hx := sigma_pp_int hp (2 * a)
  have hy := sigma_pp_int hr (2 * c)
  have hz := sigma_pp_int hs (2 * e)
  set Sx : ℤ := ((sigma 1 (p ^ (2 * a)) : ℕ) : ℤ)
  set Sy : ℤ := ((sigma 1 (r ^ (2 * c)) : ℕ) : ℤ)
  set Sz : ℤ := ((sigma 1 (s ^ (2 * e)) : ℕ) : ℤ)
  linear_combination
    (-3 * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) * ((s : ℤ) * (s : ℤ) ^ (2 * e) - 1)) * hx +
    (-3 * Sx * ((p : ℤ) - 1) * ((s : ℤ) * (s : ℤ) ^ (2 * e) - 1)) * hy +
    (-3 * Sx * ((p : ℤ) - 1) * Sy * ((r : ℤ) - 1)) * hz +
    (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) * H

theorem two_prime_eq3 {p r a c : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (heq : 3 * sigma 1 ((p ^ a * r ^ c) ^ 2) = 4 * (p ^ a * r ^ c) ^ 2 - 1) :
    3 * ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) =
      (4 * (p : ℤ) ^ (2 * a) * (r : ℤ) ^ (2 * c) - 1) * (((p : ℤ) - 1) * ((r : ℤ) - 1)) := by
  have hp0 := hp.pos
  have hr0 := hr.pos
  have hb2 : (p ^ a * r ^ c) ^ 2 = p ^ (2 * a) * r ^ (2 * c) := by ring
  have cpr : Nat.Coprime (p ^ (2 * a)) (r ^ (2 * c)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hr).mpr hpr)
  have hσ : sigma 1 ((p ^ a * r ^ c) ^ 2) = sigma 1 (p ^ (2 * a)) * sigma 1 (r ^ (2 * c)) := by
    rw [hb2, isMultiplicative_sigma.map_mul_of_coprime cpr]
  have hpos : 0 < (p ^ a * r ^ c) ^ 2 := by positivity
  have h1 : 1 ≤ 4 * (p ^ a * r ^ c) ^ 2 := by omega
  have H := congrArg (Nat.cast : ℕ → ℤ) heq
  rw [Nat.cast_mul, Nat.cast_sub h1, hσ, hb2] at H
  push_cast at H
  have hx := sigma_pp_int hp (2 * a)
  have hy := sigma_pp_int hr (2 * c)
  set Sx : ℤ := ((sigma 1 (p ^ (2 * a)) : ℕ) : ℤ)
  set Sy : ℤ := ((sigma 1 (r ^ (2 * c)) : ℕ) : ℤ)
  linear_combination
    (-3 * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1)) * hx +
    (-3 * Sx * ((p : ℤ) - 1)) * hy +
    (((p : ℤ) - 1) * ((r : ℤ) - 1)) * H

set_option maxHeartbeats 1000000 in
/-- Bounds on a sorted prime triple from the equation (q = 3). -/
theorem tri_bounds (p r s X Y Z : ℤ) (hp5 : 5 ≤ p) (hpr : p < r) (hrs : r < s)
    (hX : p ^ 2 ≤ X) (hY : r ^ 2 ≤ Y) (hZ : s ^ 2 ≤ Z)
    (hE : 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) =
      (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) :
    0 < 3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)) ∧
    3 * (p ^ 2 + p + 1) * (r ^ 2 + r + 1) < 4 * p ^ 2 * r ^ 2 ∧ p ≤ 10 ∧ r ≤ 31 := by
  have hXp : p ≤ X := by nlinarith
  have hYr : r ≤ Y := by nlinarith
  have hZs : s ≤ Z := by nlinarith
  have hA : 0 < p * X - 1 := by nlinarith
  have hB : 0 < r * Y - 1 := by nlinarith
  have hC : 0 < s * Z - 1 := by nlinarith
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := by linarith
  have hZpos : 0 < Z := by linarith
  have hXYZ : 0 < X * Y * Z := mul_pos (mul_pos hXpos hYpos) hZpos
  have hD0 : 0 < (p - 1) * (r - 1) * (s - 1) := by
    have h1 : 0 < p - 1 := by linarith
    have h2 : 0 < r - 1 := by linarith
    have h3 : 0 < s - 1 := by linarith
    exact mul_pos (mul_pos h1 h2) h3
  -- upper ratio: C > 0
  have hCpos : 0 < 3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)) := by
    have hBC : (r * Y - 1) * (s * Z - 1) ≤ (r * Y) * (s * Z) := by linarith
    have h1 : (p * X - 1) * ((r * Y - 1) * (s * Z - 1)) ≤ (p * X - 1) * ((r * Y) * (s * Z)) :=
      mul_le_mul_of_nonneg_left hBC hA.le
    have hrp : r * p ≤ r * Y := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hrY : (p - 1) * (r - 1) < r * Y := by linarith
    have hsZ : s - 1 < s * Z := by nlinarith
    have hD : (p - 1) * (r - 1) * (s - 1) < (r * Y) * (s * Z) :=
      mul_lt_mul'' hrY hsZ (by nlinarith) (by linarith)
    have key : (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * (X * Y * Z) =
        3 * ((p * X) * (r * Y) * (s * Z) - (p * X - 1) * ((r * Y - 1) * (s * Z - 1))) -
          (p - 1) * (r - 1) * (s - 1) := by linear_combination hE
    have hrs0 : 0 < (r * Y) * (s * Z) := by nlinarith
    have hprod : 0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * (X * Y * Z) := by
      linarith
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hXYZ.le
    linarith
  refine ⟨hCpos, ?_, ?_, ?_⟩
  · -- lower ratio
    have hA2 : (p - 1) * (p ^ 2 + p + 1) * X ≤ p ^ 2 * (p * X - 1) := by linarith
    have hB2 : (r - 1) * (r ^ 2 + r + 1) * Y ≤ r ^ 2 * (r * Y - 1) := by linarith
    have hC2 : (s - 1) * Z ≤ s * Z - 1 := by linarith
    have n1 : 0 ≤ (p - 1) * (p ^ 2 + p + 1) * X :=
      mul_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg p])) hXpos.le
    have n2 : 0 ≤ (r - 1) * (r ^ 2 + r + 1) * Y :=
      mul_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg r])) hYpos.le
    have n3 : 0 ≤ (s - 1) * Z := mul_nonneg (by linarith) hZpos.le
    have n4 : 0 ≤ p ^ 2 * (p * X - 1) * (r ^ 2 * (r * Y - 1)) :=
      mul_nonneg (mul_nonneg (sq_nonneg p) hA.le) (mul_nonneg (sq_nonneg r) hB.le)
    have hprod := mul_le_mul (mul_le_mul hA2 hB2 n2 (mul_nonneg (sq_nonneg p) hA.le)) hC2 n3 n4
    have hE2 : p ^ 2 * r ^ 2 * (3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1)) =
        p ^ 2 * r ^ 2 * ((4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) := by rw [hE]
    have hp0 : 0 < p := by linarith
    have hr0 : 0 < r := by linarith
    have hpr2 : 0 < p ^ 2 * r ^ 2 * ((p - 1) * (r - 1) * (s - 1)) :=
      mul_pos (mul_pos (pow_pos hp0 2) (pow_pos hr0 2)) hD0
    have hm : (3 * (p ^ 2 + p + 1) * (r ^ 2 + r + 1)) * ((p - 1) * (r - 1) * (s - 1) * (X * Y * Z)) <
        (4 * p ^ 2 * r ^ 2) * ((p - 1) * (r - 1) * (s - 1) * (X * Y * Z)) := by
      linarith
    exact lt_of_mul_lt_mul_right hm (mul_pos hD0 hXYZ).le
  · -- p ≤ 10
    have h_r : (p - 1) * r ≤ (r - 1) * p := by nlinarith
    have h_s : (p - 1) * s ≤ (s - 1) * p := by nlinarith
    have hp1 : 0 ≤ p - 1 := by linarith
    have hm : (p - 1) * ((p - 1) * r) * ((p - 1) * s) ≤ (p - 1) * ((r - 1) * p) * ((s - 1) * p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_r hp1) h_s (by nlinarith) (by nlinarith)
    have hp2 : 0 < p ^ 2 := pow_pos (by linarith) 2
    have hCp := mul_lt_mul_of_pos_right hCpos hp2
    have hrs0 : 0 < r * s := by nlinarith
    have hcube : 4 * (p - 1) ^ 3 < 3 * p ^ 3 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hrs0.le
      linarith
    by_contra hbig
    push_neg at hbig
    have ht : 0 ≤ p - 11 := by linarith
    linarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
  · -- r ≤ 31
    have h_s2 : (r - 1) * s ≤ (s - 1) * r := by nlinarith
    have hpr1 : 0 ≤ 4 * (p - 1) * (r - 1) := by nlinarith
    have hm2 : 4 * (p - 1) * (r - 1) * ((r - 1) * s) ≤ 4 * (p - 1) * (r - 1) * ((s - 1) * r) :=
      mul_le_mul_of_nonneg_left h_s2 hpr1
    have hr0 : 0 < r := by linarith
    have hCr := mul_lt_mul_of_pos_right hCpos hr0
    have hs0 : 0 < s := by linarith
    have hq : 4 * (p - 1) * (r - 1) ^ 2 < 3 * p * r ^ 2 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hs0.le
      linarith
    by_contra hbig
    push_neg at hbig
    have h16 : 0 ≤ 16 * (r - 1) ^ 2 - 15 * r ^ 2 := by nlinarith
    have hp1 : 0 ≤ p - 1 := by linarith
    have hp5' : 0 ≤ 12 * p - 60 := by linarith
    linarith [mul_nonneg hp1 h16, mul_nonneg (sq_nonneg r) hp5']

set_option maxHeartbeats 1000000 in
/-- Bounds on a sorted prime pair from the equation (q = 3). -/
theorem pair_bounds (p r X Y : ℤ) (hp5 : 5 ≤ p) (hpr : p < r)
    (hX : p ^ 2 ≤ X) (hY : r ^ 2 ≤ Y)
    (hE : 3 * (p * X - 1) * (r * Y - 1) = (4 * X * Y - 1) * ((p - 1) * (r - 1))) :
    4 * ((p - 1) * (r - 1)) < 3 * p * r ∧
    3 * (p ^ 2 + p + 1) * (r ^ 2 + r + 1) < 4 * p ^ 2 * r ^ 2 ∧ p ≤ 10 ∧ r ≤ 16 := by
  have hXp : p ≤ X := by nlinarith
  have hYr : r ≤ Y := by nlinarith
  have hA : 0 < p * X - 1 := by nlinarith
  have hB : 0 < r * Y - 1 := by nlinarith
  have hXpos : 0 < X := by linarith
  have hYpos : 0 < Y := by linarith
  have hXY : 0 < X * Y := mul_pos hXpos hYpos
  have hD0 : 0 < (p - 1) * (r - 1) := by
    have h1 : 0 < p - 1 := by linarith
    have h2 : 0 < r - 1 := by linarith
    exact mul_pos h1 h2
  have hCpos : 0 < 3 * p * r - 4 * ((p - 1) * (r - 1)) := by
    have hrp : r * p ≤ r * Y := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hrY : (p - 1) * (r - 1) < r * Y := by linarith
    have key : (3 * p * r - 4 * ((p - 1) * (r - 1))) * (X * Y) =
        3 * ((p * X) * (r * Y) - (p * X - 1) * (r * Y - 1)) - (p - 1) * (r - 1) := by
      linear_combination hE
    have hprod : 0 < (3 * p * r - 4 * ((p - 1) * (r - 1))) * (X * Y) := by linarith
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hXY.le
    linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have hA2 : (p - 1) * (p ^ 2 + p + 1) * X ≤ p ^ 2 * (p * X - 1) := by linarith
    have hB2 : (r - 1) * (r ^ 2 + r + 1) * Y ≤ r ^ 2 * (r * Y - 1) := by linarith
    have n2 : 0 ≤ (r - 1) * (r ^ 2 + r + 1) * Y :=
      mul_nonneg (mul_nonneg (by linarith) (by nlinarith [sq_nonneg r])) hYpos.le
    have n4 : 0 ≤ p ^ 2 * (p * X - 1) := mul_nonneg (sq_nonneg p) hA.le
    have hprod := mul_le_mul hA2 hB2 n2 n4
    have hE2 : p ^ 2 * r ^ 2 * (3 * (p * X - 1) * (r * Y - 1)) =
        p ^ 2 * r ^ 2 * ((4 * X * Y - 1) * ((p - 1) * (r - 1))) := by rw [hE]
    have hp0 : 0 < p := by linarith
    have hr0 : 0 < r := by linarith
    have hpr2 : 0 < p ^ 2 * r ^ 2 * ((p - 1) * (r - 1)) :=
      mul_pos (mul_pos (pow_pos hp0 2) (pow_pos hr0 2)) hD0
    have hm : (3 * (p ^ 2 + p + 1) * (r ^ 2 + r + 1)) * ((p - 1) * (r - 1) * (X * Y)) <
        (4 * p ^ 2 * r ^ 2) * ((p - 1) * (r - 1) * (X * Y)) := by
      linarith
    exact lt_of_mul_lt_mul_right hm (mul_pos hD0 hXY).le
  · have h_r : (p - 1) * r ≤ (r - 1) * p := by nlinarith
    have hp1 : 0 ≤ p - 1 := by linarith
    have hm : (p - 1) * ((p - 1) * r) ≤ (p - 1) * ((r - 1) * p) := mul_le_mul_of_nonneg_left h_r hp1
    have hCp := mul_lt_mul_of_pos_right hCpos (show (0:ℤ) < p by linarith)
    have hr0 : 0 < r := by linarith
    have hsq : 4 * (p - 1) ^ 2 < 3 * p ^ 2 := by
      by_contra hc
      push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hr0.le
      nlinarith
    nlinarith
  · by_contra hbig
    push_neg at hbig
    have hp4 : 0 ≤ p - 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (show (17:ℤ) ≤ r by linarith) hp4]

/-- First reduction step (q general), from note 2212684. -/
theorem three_var_step1 (q p r s x y z : ℤ) (hq : 0 < q) (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (H : q * (p * x - 1) * (r * y - 1) * (s * z - 1) =
      ((q + 1) * x * y * z - 1) * ((p - 1) * (r - 1) * (s - 1))) :
    (q * p * r * s - (q + 1) * ((p - 1) * (r - 1) * (s - 1))) * x < 3 * q * (r * s) ∨
    (q * p * r * s - (q + 1) * ((p - 1) * (r - 1) * (s - 1))) * y < 3 * q * (p * s) ∨
    (q * p * r * s - (q + 1) * ((p - 1) * (r - 1) * (s - 1))) * z < 3 * q * (p * r) := by
  have hid : (q * p * r * s - (q + 1) * ((p - 1) * (r - 1) * (s - 1))) * x * y * z =
      q * (p * r * x * y + p * s * x * z + r * s * y * z) - q * (p * x + r * y + s * z) + q -
        (p - 1) * (r - 1) * (s - 1) := by
    linear_combination H
  set C := q * p * r * s - (q + 1) * ((p - 1) * (r - 1) * (s - 1)) with hC
  have hD : 0 < (p - 1) * (r - 1) * (s - 1) := by
    have := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hr)
    exact mul_pos this (sub_pos.mpr hs)
  have hpx : 0 < q * (p * x + r * y + s * z) - q := by
    have h1 : 1 < p * x := by nlinarith
    have h2 : 0 < r * y := mul_pos (by linarith) hy
    have h3 : 0 < s * z := mul_pos (by linarith) hz
    have h4 := mul_pos hq (show 0 < p * x - 1 + r * y + s * z by linarith)
    nlinarith
  have hlt : C * x * y * z < q * (p * r * x * y + p * s * x * z + r * s * y * z) := by linarith
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have a1 := mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hy hz))
  have a2 := mul_le_mul_of_nonneg_right h2 (le_of_lt (mul_pos hx hz))
  have a3 := mul_le_mul_of_nonneg_right h3 (le_of_lt (mul_pos hx hy))
  nlinarith

/-- Second reduction step (q general), from note 2212684. -/
theorem three_var_step2 (q p r s x y z : ℤ) (hq : 0 < q) (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (H : q * (p * x - 1) * (r * y - 1) * (s * z - 1) =
      ((q + 1) * x * y * z - 1) * ((p - 1) * (r - 1) * (s - 1))) :
    ((q * (p * x - 1) * r * s - (q + 1) * x * ((p - 1) * (r - 1) * (s - 1))) * y <
        2 * (q * (p * x - 1)) * s ∨
      (q * (p * x - 1) * r * s - (q + 1) * x * ((p - 1) * (r - 1) * (s - 1))) * z <
        2 * (q * (p * x - 1)) * r) := by
  have hid : (q * (p * x - 1) * r * s - (q + 1) * x * ((p - 1) * (r - 1) * (s - 1))) * y * z =
        q * (p * x - 1) * r * y + q * (p * x - 1) * s * z - q * (p * x - 1) -
          (p - 1) * (r - 1) * (s - 1) := by
    linear_combination H
  set K := q * (p * x - 1) * r * s - (q + 1) * x * ((p - 1) * (r - 1) * (s - 1))
  set u := q * (p * x - 1) with hu
  have hu0 : 0 < u := by
    have : 1 < p * x := by nlinarith
    rw [hu]; nlinarith
  have hD : 0 < (p - 1) * (r - 1) * (s - 1) := by
    have := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hr)
    exact mul_pos this (sub_pos.mpr hs)
  have hlt : K * y * z < u * r * y + u * s * z := by linarith
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have a1 := mul_le_mul_of_nonneg_right h1 (le_of_lt hz)
  have a2 := mul_le_mul_of_nonneg_right h2 (le_of_lt hy)
  nlinarith

/-- Soundness of the inner search (one variable fixed, the next one bounded, the last solved). -/
theorem inner_sound (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
    (hF : ∀ p r s X Y Z, F p r s X Y Z = 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1)))
    (inner : ℤ → ℤ → ℤ → ℤ → Bool)
    (hin : ∀ p X r s, inner p X r s =
      (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide (F p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) :
    ∀ (p X r s : ℤ) (c e : ℕ), 1 < p → 1 < r → 1 < s → 0 < X → 1 ≤ c → 1 ≤ e →
      (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s →
      inner p X r s = true → F p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0 := by
  intro p X r s c e hp hr hs hX hc he hbr hinn hF0
  have hE : 3 * (p * X - 1) * (r * r ^ (2 * c) - 1) * (s * s ^ (2 * e) - 1) =
      (4 * X * r ^ (2 * c) * s ^ (2 * e) - 1) * ((p - 1) * (r - 1) * (s - 1)) := by
    rw [hF] at hF0; linear_combination hF0
  have hid : (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) * s ^ (2 * e) =
      3 * (p * X - 1) * r * r ^ (2 * c) + 3 * (p * X - 1) * s * s ^ (2 * e) - 3 * (p * X - 1) -
        (p - 1) * (r - 1) * (s - 1) := by
    linear_combination hE
  have hY : r ^ 2 ≤ r ^ (2 * c) := pow_le_pow_right₀ (by linarith) (by omega)
  have hZ : s ^ 2 ≤ s ^ (2 * e) := pow_le_pow_right₀ (by linarith) (by omega)
  have hYp : 0 < r ^ (2 * c) := by positivity
  have hZp : 0 < s ^ (2 * e) := by positivity
  have hu : 0 < 3 * (p * X - 1) := by nlinarith
  rw [hin] at hinn
  split_ifs at hinn with hK
  · have h0 := of_decide_eq_true hinn
    have hur : 0 ≤ (3 * (p * X - 1)) * r := by nlinarith
    have hus : 0 ≤ (3 * (p * X - 1)) * s := by nlinarith
    have h1 : (3 * (p * X - 1)) * r * r ^ 2 ≤ (3 * (p * X - 1)) * r * r ^ (2 * c) := mul_le_mul_of_nonneg_left hY hur
    have h2 : (3 * (p * X - 1)) * s * s ^ 2 ≤ (3 * (p * X - 1)) * s * s ^ (2 * e) := mul_le_mul_of_nonneg_left hZ hus
    have h3 : (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * (r ^ (2 * c) * s ^ (2 * e)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK (by positivity)
    nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hinn
    obtain ⟨hB, hall⟩ := hinn
    push_neg at hK
    have hc20 : c < 20 := by
      by_contra hcon
      push_neg at hcon
      have hpw : r ^ (2 * 20) ≤ r ^ (2 * c) := pow_le_pow_right₀ (by linarith) (by omega)
      have := mul_le_mul_of_nonneg_left hpw hK.le
      linarith
    have hc' := hall c hc20
    split_ifs at hc' with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc'
      obtain ⟨⟨hMN, hN1, hN2⟩, hall2⟩ := hc'
      have hZM : s ^ (2 * e) * ((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) = (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) := by linear_combination hid
      have hZle : s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) := by
        rcases lt_trichotomy ((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) 0 with hM | hM | hM
        · right
          have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ -((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) by linarith) hZp.le
          linarith
        · exfalso
          rw [hM, mul_zero] at hZM
          rcases hMN with h | h
          · exact h hM
          · exact h hZM.symm
        · left
          have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ ((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) by linarith) hZp.le
          linarith
      have he20 : e < 20 := by
        by_contra hcon
        push_neg at hcon
        have hpw : s ^ (2 * 20) ≤ s ^ (2 * e) := pow_le_pow_right₀ (by linarith) (by omega)
        rcases hZle with h | h <;> linarith
      have he' := hall2 e he20
      split_ifs at he' with hcond2
      · exact (of_decide_eq_true he') hF0
      · exact absurd ⟨he, hZle⟩ hcond2
    · exact absurd ⟨hc, hbr⟩ hcond

/-- Soundness of the search with the first variable bounded. -/
theorem first_sound (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
    (hF : ∀ p r s X Y Z, F p r s X Y Z = 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1)))
    (inner : ℤ → ℤ → ℤ → ℤ → Bool)
    (hin : ∀ p X r s, inner p X r s =
      (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide (F p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true))))
    (first : ℤ → ℤ → ℤ → Bool)
    (hfi : ∀ p r s, first p r s =
      (decide (0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)))) && decide (9 * r * s ≤ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * 20)) &&
      (List.range 20).all (fun a =>
        if 1 ≤ a ∧ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s then
          (inner p (p ^ (2 * a)) r s && inner p (p ^ (2 * a)) s r)
        else true))) :
    ∀ (p r s : ℤ) (a c e : ℕ), 1 < p → 1 < r → 1 < s → 1 ≤ a → 1 ≤ c → 1 ≤ e →
      (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s → first p r s = true →
      F p r s (p ^ (2 * a)) (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0 := by
  intro p r s a c e hp hr hs ha hc he hbr hfirst hF0
  have hIS := inner_sound F hF inner hin
  rw [hfi] at hfirst
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hfirst
  obtain ⟨⟨hC, hB⟩, hall⟩ := hfirst
  have ha20 : a < 20 := by
    by_contra hcon
    push_neg at hcon
    have hpw : p ^ (2 * 20) ≤ p ^ (2 * a) := pow_le_pow_right₀ (by linarith) (by omega)
    have := mul_le_mul_of_nonneg_left hpw hC.le
    linarith
  have ha' := hall a ha20
  split_ifs at ha' with hcond
  · simp only [Bool.and_eq_true] at ha'
    obtain ⟨h1, h2⟩ := ha'
    have hX : 0 < p ^ (2 * a) := by positivity
    have hYp : 0 < r ^ (2 * c) := by positivity
    have hZp : 0 < s ^ (2 * e) := by positivity
    have hE : (3 : ℤ) * (p * p ^ (2 * a) - 1) * (r * r ^ (2 * c) - 1) * (s * s ^ (2 * e) - 1) =
        ((3 + 1) * p ^ (2 * a) * r ^ (2 * c) * s ^ (2 * e) - 1) * ((p - 1) * (r - 1) * (s - 1)) := by
      rw [hF] at hF0; linear_combination hF0
    rcases three_var_step2 3 p r s (p ^ (2 * a)) (r ^ (2 * c)) (s ^ (2 * e)) (by norm_num) hp hr hs
        hX hYp hZp hE with hb | hb
    · exact hIS p (p ^ (2 * a)) r s c e hp hr hs hX hc he (by linarith) h1 hF0
    · refine hIS p (p ^ (2 * a)) s r e c hp hs hr hX he hc (by linarith) h2 ?_
      rw [hF] at hF0 ⊢
      linear_combination hF0
  · exact absurd ⟨ha, hbr⟩ hcond

/-- Soundness of the full search for one triple. -/
theorem check_sound (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
    (hF : ∀ p r s X Y Z, F p r s X Y Z = 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1)))
    (inner : ℤ → ℤ → ℤ → ℤ → Bool)
    (hin : ∀ p X r s, inner p X r s =
      (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide (F p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true))))
    (first : ℤ → ℤ → ℤ → Bool)
    (hfi : ∀ p r s, first p r s =
      (decide (0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)))) && decide (9 * r * s ≤ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * 20)) &&
      (List.range 20).all (fun a =>
        if 1 ≤ a ∧ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s then
          (inner p (p ^ (2 * a)) r s && inner p (p ^ (2 * a)) s r)
        else true)))
    (check : ℤ → ℤ → ℤ → Bool)
    (hch : ∀ p r s, check p r s = (first p r s && first r p s && first s p r)) :
    ∀ (p r s : ℤ) (a c e : ℕ), 1 < p → 1 < r → 1 < s → 1 ≤ a → 1 ≤ c → 1 ≤ e →
      check p r s = true →
      3 * (p * p ^ (2 * a) - 1) * (r * r ^ (2 * c) - 1) * (s * s ^ (2 * e) - 1) ≠
        (4 * p ^ (2 * a) * r ^ (2 * c) * s ^ (2 * e) - 1) * ((p - 1) * (r - 1) * (s - 1)) := by
  intro p r s a c e hp hr hs ha hc he hchk hE
  have hFS := first_sound F hF inner hin first hfi
  rw [hch] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨h1, h2⟩, h3⟩ := hchk
  have hX : 0 < p ^ (2 * a) := by positivity
  have hYp : 0 < r ^ (2 * c) := by positivity
  have hZp : 0 < s ^ (2 * e) := by positivity
  rcases three_var_step1 3 p r s (p ^ (2 * a)) (r ^ (2 * c)) (s ^ (2 * e)) (by norm_num) hp hr hs
      hX hYp hZp (by linear_combination hE) with hb | hb | hb
  · exact hFS p r s a c e hp hr hs ha hc he (by linarith) h1 (by rw [hF]; linear_combination hE)
  · exact hFS r p s c a e hr hp hs hc ha he (by linarith) h2 (by rw [hF]; linear_combination hE)
  · exact hFS s p r e a c hs hp hr he ha hc (by linarith) h3 (by rw [hF]; linear_combination hE)

/-- Soundness of the box enumeration. -/
theorem box_sound (check : ℤ → ℤ → ℤ → Bool)
    (hbox : (List.range 11).all (fun p => (List.range 32).all (fun r =>
      if 5 ≤ p ∧ p < r ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ r % 2 = 1 ∧ r % 3 ≠ 0 ∧ Nat.gcd p r = 1 ∧
        3 * ((p : ℤ) ^ 2 + p + 1) * ((r : ℤ) ^ 2 + r + 1) < 4 * (p : ℤ) ^ 2 * (r : ℤ) ^ 2 then
        (decide (1 ≤ (4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) - 3 * (p : ℤ) * r) ∧ 4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) ≤ 256 * (4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) - 3 * (p : ℤ) * r)) &&
        (List.range 256).all (fun s =>
            if r < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0 ∧ Nat.gcd p s = 1 ∧ Nat.gcd r s = 1 ∧
              0 < 3 * (p : ℤ) * r * s - 4 * (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) then check p r s else true))
      else true)) = true) :
    ∀ p r s : ℕ, 5 ≤ p → p < r → r < s → p % 2 = 1 → p % 3 ≠ 0 → r % 2 = 1 → r % 3 ≠ 0 →
      s % 2 = 1 → s % 3 ≠ 0 → Nat.gcd p r = 1 → Nat.gcd p s = 1 → Nat.gcd r s = 1 →
      3 * ((p : ℤ) ^ 2 + p + 1) * ((r : ℤ) ^ 2 + r + 1) < 4 * (p : ℤ) ^ 2 * (r : ℤ) ^ 2 →
      0 < 3 * (p : ℤ) * r * s - 4 * (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) → (p : ℤ) ≤ 10 → (r : ℤ) ≤ 31 → check p r s = true := by
  intro p r s hp5 hpr hrs hp2 hp3 hr2 hr3 hs2 hs3 hgpr hgps hgrs hL hC hp10 hr31
  simp only [List.all_eq_true, List.mem_range] at hbox
  have hpr' := hbox p (by omega) r (by omega)
  split_ifs at hpr' with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hpr'
    obtain ⟨⟨hk1, hk2⟩, hall⟩ := hpr'
    have hs256 : s < 256 := by
      have hlin : (s : ℤ) * (4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) - 3 * (p : ℤ) * r) < 4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) := by linarith
      by_contra hcon
      push_neg at hcon
      have hs' : (256 : ℤ) ≤ s := by exact_mod_cast hcon
      have := mul_le_mul_of_nonneg_right hs' (show (0 : ℤ) ≤ (4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) - 3 * (p : ℤ) * r) by linarith)
      linarith
    have hs' := hall s hs256
    split_ifs at hs' with hcond2
    · exact hs'
    · exact absurd ⟨hrs, hs2, hs3, hgps, hgrs, hC⟩ hcond2
  · exact absurd ⟨hp5, hpr, hp2, hp3, hr2, hr3, hgpr, hL⟩ hcond

/-- Everything together for a sorted triple, in terms of the four functions. -/
theorem assemble (F : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ)
    (hF : ∀ p r s X Y Z, F p r s X Y Z = 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1)))
    (inner : ℤ → ℤ → ℤ → ℤ → Bool)
    (hin : ∀ p X r s, inner p X r s =
      (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide (F p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true))))
    (first : ℤ → ℤ → ℤ → Bool)
    (hfi : ∀ p r s, first p r s =
      (decide (0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)))) && decide (9 * r * s ≤ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * 20)) &&
      (List.range 20).all (fun a =>
        if 1 ≤ a ∧ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s then
          (inner p (p ^ (2 * a)) r s && inner p (p ^ (2 * a)) s r)
        else true)))
    (check : ℤ → ℤ → ℤ → Bool)
    (hch : ∀ p r s, check p r s = (first p r s && first r p s && first s p r))
    (hbox : (List.range 11).all (fun p => (List.range 32).all (fun r =>
      if 5 ≤ p ∧ p < r ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ r % 2 = 1 ∧ r % 3 ≠ 0 ∧ Nat.gcd p r = 1 ∧
        3 * ((p : ℤ) ^ 2 + p + 1) * ((r : ℤ) ^ 2 + r + 1) < 4 * (p : ℤ) ^ 2 * (r : ℤ) ^ 2 then
        (decide (1 ≤ (4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) - 3 * (p : ℤ) * r) ∧ 4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) ≤ 256 * (4 * ((p : ℤ) - 1) * ((r : ℤ) - 1) - 3 * (p : ℤ) * r)) &&
        (List.range 256).all (fun s =>
            if r < s ∧ s % 2 = 1 ∧ s % 3 ≠ 0 ∧ Nat.gcd p s = 1 ∧ Nat.gcd r s = 1 ∧
              0 < 3 * (p : ℤ) * r * s - 4 * (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) then check p r s else true))
      else true)) = true) :
    ∀ (p r s a c e : ℕ), 5 ≤ p → p < r → r < s → p % 2 = 1 → p % 3 ≠ 0 → r % 2 = 1 → r % 3 ≠ 0 →
      s % 2 = 1 → s % 3 ≠ 0 → Nat.gcd p r = 1 → Nat.gcd p s = 1 → Nat.gcd r s = 1 →
      3 * ((p : ℤ) ^ 2 + p + 1) * ((r : ℤ) ^ 2 + r + 1) < 4 * (p : ℤ) ^ 2 * (r : ℤ) ^ 2 →
      0 < 3 * (p : ℤ) * r * s - 4 * (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) → (p : ℤ) ≤ 10 → (r : ℤ) ≤ 31 → 1 ≤ a → 1 ≤ c → 1 ≤ e →
      3 * ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) *
          ((s : ℤ) * (s : ℤ) ^ (2 * e) - 1) ≠
        (4 * (p : ℤ) ^ (2 * a) * (r : ℤ) ^ (2 * c) * (s : ℤ) ^ (2 * e) - 1) *
          (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1)) := by
  intro p r s a c e hp5 hpr hrs hp2 hp3 hr2 hr3 hs2 hs3 hgpr hgps hgrs hL hC hp10 hr31 ha hc he
  have hchk := box_sound check hbox p r s hp5 hpr hrs hp2 hp3 hr2 hr3 hs2 hs3 hgpr hgps hgrs hL hC
    hp10 hr31
  exact check_sound F hF inner hin first hfi check hch p r s a c e (by omega) (by omega) (by omega)
    ha hc he hchk

/-- The search, run by the kernel: no sorted triple of primes > 3 solves the q = 3 equation. -/
theorem omega3_sorted (p r s a c e : ℕ) (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 < p) (hpr : p < r) (hrs : r < s) (ha : 1 ≤ a) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hE : 3 * ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) *
        ((s : ℤ) * (s : ℤ) ^ (2 * e) - 1) =
      (4 * (p : ℤ) ^ (2 * a) * (r : ℤ) ^ (2 * c) * (s : ℤ) ^ (2 * e) - 1) *
        (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))) : False := by
  have hA := assemble (fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) (fun _ _ _ _ _ _ => rfl)
    (fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) (fun _ _ _ _ => rfl)
    (fun (p r s : ℤ) => (decide (0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)))) && decide (9 * r * s ≤ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * 20)) &&
      (List.range 20).all (fun a =>
        if 1 ≤ a ∧ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s then
          ((fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) r s && (fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) s r)
        else true))) (fun _ _ _ => rfl)
    (fun (p r s : ℤ) => ((fun (p r s : ℤ) => (decide (0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)))) && decide (9 * r * s ≤ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * 20)) &&
      (List.range 20).all (fun a =>
        if 1 ≤ a ∧ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s then
          ((fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) r s && (fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) s r)
        else true))) p r s && (fun (p r s : ℤ) => (decide (0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)))) && decide (9 * r * s ≤ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * 20)) &&
      (List.range 20).all (fun a =>
        if 1 ≤ a ∧ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s then
          ((fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) r s && (fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) s r)
        else true))) r p s && (fun (p r s : ℤ) => (decide (0 < (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1)))) && decide (9 * r * s ≤ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * 20)) &&
      (List.range 20).all (fun a =>
        if 1 ≤ a ∧ (3 * p * r * s - 4 * ((p - 1) * (r - 1) * (s - 1))) * p ^ (2 * a) < 9 * r * s then
          ((fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) r s && (fun (p X r s : ℤ) => (if (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) ≤ 0 then
        decide ((3 * (p * X - 1)) + ((p - 1) * (r - 1) * (s - 1)) < (3 * (p * X - 1)) * r * r ^ 2 + (3 * (p * X - 1)) * s * s ^ 2)
      else
        (decide (2 * (3 * (p * X - 1)) * s ≤ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * 20)) &&
        (List.range 20).all (fun c =>
          if 1 ≤ c ∧ (3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) < 2 * (3 * (p * X - 1)) * s then
            (decide (((3 * (p * X - 1) * r * s - 4 * X * ((p - 1) * (r - 1) * (s - 1))) * r ^ (2 * c) - 3 * (p * X - 1) * s) ≠ 0 ∨ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ≠ 0) &&
              decide ((3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20) ∧ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) < s ^ (2 * 20)) &&
            (List.range 20).all (fun e =>
              if 1 ≤ e ∧ (s ^ (2 * e) ≤ (3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1)) ∨ s ^ (2 * e) ≤ -(3 * (p * X - 1) * r * r ^ (2 * c) - 3 * (p * X - 1) - (p - 1) * (r - 1) * (s - 1))) then
                decide ((fun (p r s X Y Z : ℤ) => 3 * (p * X - 1) * (r * Y - 1) * (s * Z - 1) - (4 * X * Y * Z - 1) * ((p - 1) * (r - 1) * (s - 1))) p r s X (r ^ (2 * c)) (s ^ (2 * e)) ≠ 0)
              else true))
          else true)))) p (p ^ (2 * a)) s r)
        else true))) s p r)) (fun _ _ _ => rfl) (by decide +kernel)
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hp5 : 5 ≤ p := by omega
  have hodd : ∀ x : ℕ, x.Prime → 3 < x → x % 2 = 1 := fun x hx h3 =>
    Nat.odd_iff.mp (hx.odd_of_ne_two (by omega))
  have h3 : ∀ x : ℕ, x.Prime → 3 < x → x % 3 ≠ 0 := by
    intro x hx hx3 h0
    have := hx.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hX : ((p : ℤ)) ^ 2 ≤ (p : ℤ) ^ (2 * a) :=
    pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
  have hY : ((r : ℤ)) ^ 2 ≤ (r : ℤ) ^ (2 * c) :=
    pow_le_pow_right₀ (by exact_mod_cast hr.one_lt.le) (by omega)
  have hZ : ((s : ℤ)) ^ 2 ≤ (s : ℤ) ^ (2 * e) :=
    pow_le_pow_right₀ (by exact_mod_cast hs.one_lt.le) (by omega)
  obtain ⟨hC, hL, hp10, hr31⟩ := tri_bounds p r s _ _ _ (by exact_mod_cast hp5)
    (by exact_mod_cast hpr) (by exact_mod_cast hrs) hX hY hZ hE
  exact hA p r s a c e hp5 hpr hrs (hodd p hp hp3) (h3 p hp hp3) (hodd r hr (by omega))
    (h3 r hr (by omega)) (hodd s hs (by omega)) (h3 s hs (by omega))
    ((Nat.coprime_primes hp hr).mpr (by omega)) ((Nat.coprime_primes hp hs).mpr (by omega))
    ((Nat.coprime_primes hr hs).mpr (by omega)) hL hC hp10 hr31 ha hc he hE
/-- No pair of primes passes the two-prime bounds (kernel computation). -/
theorem box2_ok : (List.range 11).all (fun p => (List.range 17).all (fun r =>
    decide (¬ (5 ≤ p ∧ p < r ∧ p % 2 = 1 ∧ p % 3 ≠ 0 ∧ r % 2 = 1 ∧ r % 3 ≠ 0 ∧ Nat.gcd p r = 1 ∧
      4 * (((p : ℤ) - 1) * ((r : ℤ) - 1)) < 3 * (p : ℤ) * r ∧
      3 * ((p : ℤ) ^ 2 + p + 1) * ((r : ℤ) ^ 2 + r + 1) < 4 * (p : ℤ) ^ 2 * (r : ℤ) ^ 2)))) = true := by
  decide +kernel

theorem prime_facts (x : ℕ) (hx : x.Prime) (h3 : 3 < x) : x % 2 = 1 ∧ x % 3 ≠ 0 := by
  refine ⟨Nat.odd_iff.mp (hx.odd_of_ne_two (by omega)), ?_⟩
  intro h0
  have := hx.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
  omega

theorem omega2_sorted (p r a c : ℕ) (hp : p.Prime) (hr : r.Prime) (hp3 : 3 < p) (hpr : p < r)
    (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hE : 3 * ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) =
      (4 * (p : ℤ) ^ (2 * a) * (r : ℤ) ^ (2 * c) - 1) * (((p : ℤ) - 1) * ((r : ℤ) - 1))) : False := by
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have hp5 : 5 ≤ p := by omega
  have hX : ((p : ℤ)) ^ 2 ≤ (p : ℤ) ^ (2 * a) :=
    pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
  have hY : ((r : ℤ)) ^ 2 ≤ (r : ℤ) ^ (2 * c) :=
    pow_le_pow_right₀ (by exact_mod_cast hr.one_lt.le) (by omega)
  obtain ⟨hC, hL, hp10, hr16⟩ := pair_bounds p r _ _ (by exact_mod_cast hp5)
    (by exact_mod_cast hpr) hX hY hE
  have h := box2_ok
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have fp := prime_facts p hp hp3
  have fr := prime_facts r hr (by omega)
  exact h p (by omega) r (by omega) ⟨hp5, hpr, fp.1, fp.2, fr.1, fr.2,
    (Nat.coprime_primes hp hr).mpr (by omega), hC, hL⟩

theorem omega2_any (p r a c : ℕ) (hp : p.Prime) (hr : r.Prime) (hp3 : 3 < p) (hr3 : 3 < r)
    (hpr : p ≠ r) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hE : 3 * ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) =
      (4 * (p : ℤ) ^ (2 * a) * (r : ℤ) ^ (2 * c) - 1) * (((p : ℤ) - 1) * ((r : ℤ) - 1))) : False := by
  rcases lt_or_gt_of_ne hpr with h | h
  · exact omega2_sorted p r a c hp hr hp3 h ha hc hE
  · exact omega2_sorted r p c a hr hp hr3 h hc ha (by linear_combination hE)

theorem omega3_any (p r s a c e : ℕ) (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp3 : 3 < p) (hr3 : 3 < r) (hs3 : 3 < s) (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hE : 3 * ((p : ℤ) * (p : ℤ) ^ (2 * a) - 1) * ((r : ℤ) * (r : ℤ) ^ (2 * c) - 1) *
        ((s : ℤ) * (s : ℤ) ^ (2 * e) - 1) =
      (4 * (p : ℤ) ^ (2 * a) * (r : ℤ) ^ (2 * c) * (s : ℤ) ^ (2 * e) - 1) *
        (((p : ℤ) - 1) * ((r : ℤ) - 1) * ((s : ℤ) - 1))) : False := by
  rcases lt_or_gt_of_ne hpr with h1 | h1 <;> rcases lt_or_gt_of_ne hrs with h2 | h2 <;>
    rcases lt_or_gt_of_ne hps with h3 | h3
  all_goals first
    | omega
    | exact omega3_sorted p r s a c e hp hr hs hp3 (by omega) (by omega) ha hc he
        (by linear_combination hE)
    | exact omega3_sorted p s r a e c hp hs hr hp3 (by omega) (by omega) ha he hc
        (by linear_combination hE)
    | exact omega3_sorted r p s c a e hr hp hs hr3 (by omega) (by omega) hc ha he
        (by linear_combination hE)
    | exact omega3_sorted r s p c e a hr hs hp hr3 (by omega) (by omega) hc he ha
        (by linear_combination hE)
    | exact omega3_sorted s p r e a c hs hp hr hs3 (by omega) (by omega) he ha hc
        (by linear_combination hE)
    | exact omega3_sorted s r p e c a hs hr hp hs3 (by omega) (by omega) he hc ha
        (by linear_combination hE)

/-- `σ(2b²) = 3σ(b²)` turns the almost perfect equation into `3σ(b²) = 4b² - 1`. -/
theorem q3_form (b : ℕ) (hodd : Odd b)
    (heq : ArithmeticFunction.sigma 1 (2 * b ^ 2) = 2 * (2 * b ^ 2) - 1) :
    3 * ArithmeticFunction.sigma 1 (b ^ 2) = 4 * b ^ 2 - 1 := by
  have hcop : Nat.Coprime 2 (b ^ 2) := (hodd.pow : Odd (b ^ 2)).coprime_two_left
  have hsigma2 : ArithmeticFunction.sigma 1 2 = 3 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at h
    exact h
  have hmul : ArithmeticFunction.sigma 1 (2 * b ^ 2) =
      3 * ArithmeticFunction.sigma 1 (b ^ 2) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsigma2]
  omega

/-- The cases with two or three distinct prime factors. -/
theorem omega23 (b : ℕ) (hb : 1 < b) (hmin : 3 < b.minFac)
    (hcard : b.primeFactors.card = 2 ∨ b.primeFactors.card = 3)
    (h : 3 * ArithmeticFunction.sigma 1 (b ^ 2) = 4 * b ^ 2 - 1) : False := by
  have hb0 : b ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hb0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hmem : ∀ x ∈ b.primeFactors, x.Prime ∧ 3 < x ∧ 1 ≤ b.factorization x := by
    intro x hx
    have hxp := Nat.prime_of_mem_primeFactors hx
    have hxd := Nat.dvd_of_mem_primeFactors hx
    exact ⟨hxp, lt_of_lt_of_le hmin (Nat.minFac_le_of_dvd hxp.two_le hxd),
      hxp.factorization_pos_of_dvd hb0 hxd⟩
  rcases hcard with h2 | h3
  · obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp h2
    have hx := hmem x (by rw [hset]; simp)
    have hy := hmem y (by rw [hset]; simp)
    rw [hset, Finset.prod_pair hxy] at hfac
    rw [← hfac] at h
    exact omega2_any x y _ _ hx.1 hy.1 hx.2.1 hy.2.1 hxy hx.2.2 hy.2.2
      (two_prime_eq3 hx.1 hy.1 hxy h)
  · obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp h3
    have hx := hmem x (by rw [hset]; simp)
    have hy := hmem y (by rw [hset]; simp)
    have hz := hmem z (by rw [hset]; simp)
    have hxyz : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
    rw [hset, Finset.prod_insert hxyz, Finset.prod_pair hyz, ← mul_assoc] at hfac
    rw [← hfac] at h
    exact omega3_any x y z _ _ _ hx.1 hy.1 hz.1 hx.2.1 hy.2.1 hz.2.1 hxy hxz hyz hx.2.2 hy.2.2
      hz.2.2 (three_prime_eq3 hx.1 hy.1 hz.1 hxy hxz hyz h)

/-- The q = 3 step for every b with at most three distinct prime factors. -/
theorem small_omega (b : ℕ) (hodd : Odd b) (hb : 1 < b) (hpow : ¬ IsPrimePow b)
    (hmin : 3 < b.minFac) (hcard : b.primeFactors.card ≤ 3)
    (heq : ArithmeticFunction.sigma 1 (2 * b ^ 2) = 2 * (2 * b ^ 2) - 1) : False := by
  have hne : b.primeFactors.card ≠ 0 := Finset.card_ne_zero.mpr (Nat.nonempty_primeFactors.mpr hb)
  have hne1 : b.primeFactors.card ≠ 1 := fun h => hpow (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
  exact omega23 b hb hmin (by omega) (q3_form b hodd heq)

/-- The case with exactly four distinct prime factors (all of them greater than 3). -/
def H1 : Prop := ∀ b : ℕ, Odd b → 1 < b → 3 < b.minFac → b.primeFactors.card = 4 →
    ArithmeticFunction.sigma 1 (2 * b ^ 2) ≠ 2 * (2 * b ^ 2) - 1

/-- The case with five or more distinct prime factors (all of them greater than 3). -/
def H2 : Prop := ∀ b : ℕ, Odd b → 1 < b → 3 < b.minFac → 5 ≤ b.primeFactors.card →
    ArithmeticFunction.sigma 1 (2 * b ^ 2) ≠ 2 * (2 * b ^ 2) - 1

theorem main : H1 → H2 → OMA.R_mo_235576_R1_H2_R1.H1 := by
  intro h4 h5
  unfold OMA.R_mo_235576_R1_H2_R1.H1
  intro b hodd hb hpow hmin heq
  rcases (show b.primeFactors.card ≤ 3 ∨ b.primeFactors.card = 4 ∨ 5 ≤ b.primeFactors.card by omega)
    with h | h | h
  · exact small_omega b hodd hb hpow hmin h heq
  · exact h4 b hodd hb hmin h heq
  · exact h5 b hodd hb hmin h heq

end OMA.R_mo_235576_R1_H2_R1_H1_R1
