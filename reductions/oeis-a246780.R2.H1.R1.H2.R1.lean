import OMAReductions.R_oeis_a246780_R2_H1_R1

/-!
Credit: @moussan. Integer specialization of P. Dusart, *Estimates of some
functions over primes without R.H.*, arXiv:1002.0442, Prop. 6.8, used
by @Deldor14 for @max-otc's A246780 statement.

The two inputs are a finite covering by prime intervals (entirely in Nat)
and the uniform theta estimate. For the finite part, one tangent bound on
log after a square-root substitution propagates each rational check.
The breakpoint 492000 anticipates the gap of 114 starting at 492113.
For the tail we compare theta at the actual endpoints, so the prime
extracted from their difference has exactly the required upper bound.
-/

namespace OMA.R_oeis_a246780_R2_H1_R1_H2_R1

private lemma logBound (a : ℝ) (q b : ℕ) (ha : 0 < a)
    (h : a^q ≤ (2.718 : ℝ)^b) : (q : ℝ) * Real.log a ≤ b := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hv := Real.log_le_log (pow_pos ha q)
    (h.trans (pow_le_pow_left₀ (by norm_num) he b))
  simpa only [Real.log_pow, Real.log_exp, mul_one] using hv

private lemma propagate (x a C g : ℝ) (ha : 1 ≤ a) (hx : a ≤ x)
    (hc : 2 ≤ C) (hl : Real.log a ≤ C) (hg : 0 ≤ g)
    (h : 25 * g * C^2 ≤ a) : 25 * g * (Real.log x)^2 ≤ x := by
  have a0 : 0 < a := by linarith
  have x0 : 0 < x := by linarith
  have hr : 1 ≤ x/a := (one_le_div a0).mpr hx
  have hs : 1 ≤ Real.sqrt (x/a) := Real.one_le_sqrt.mpr hr
  have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos x0 a0))
  rw [Real.log_sqrt (by positivity), Real.log_div x0.ne' a0.ne'] at ht
  have hu : Real.log x ≤ C * Real.sqrt (x/a) := by
    nlinarith only [ht, hl, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hs)]
  calc
    _ ≤ 25 * g * (C * Real.sqrt (x/a))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (ha.trans hx)) hu 2)
        (by positivity)
    _ = 25 * g * C^2 * (x/a) := by rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc (25*g)]
    _ ≤ a * (x/a) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x := by field_simp

private lemma table (n : ℕ) (hn : 396738 < n) :
    25 * ((if n < 492000 then 94 else if n < 1000000 then 114 else
      if n < 5000000 then 154 else 652 : ℕ) : ℝ) * (Real.log n)^2 ≤ n := by
  split_ifs with h i j
  · have e := logBound 396739 10 129 (by norm_num) (by norm_num)
    apply propagate (n : ℝ) 396739 (129/10) (↑(94 : ℕ)) (by norm_num) _ (by norm_num) _ (by positivity) (by norm_num)
    · exact_mod_cast Nat.succ_le_of_lt hn
    · norm_num at e
      linarith
  · have e := logBound 492000 8 105 (by norm_num) (by norm_num)
    apply propagate (n : ℝ) 492000 (105/8) (↑(114 : ℕ)) (by norm_num) _ (by norm_num) _ (by positivity) (by norm_num)
    · exact_mod_cast le_of_not_gt h
    · norm_num at e
      linarith
  · have e := logBound 1000000 1 14 (by norm_num) (by norm_num)
    apply propagate (n : ℝ) 1000000 14 (↑(154 : ℕ)) (by norm_num) _ (by norm_num) _ (by positivity) (by norm_num)
    · exact_mod_cast le_of_not_gt i
    · norm_num at e
      exact e
  · have e := logBound 5000000 1 16 (by norm_num) (by norm_num)
    apply propagate (n : ℝ) 5000000 16 (↑(652 : ℕ)) (by norm_num) _ (by norm_num) _ (by positivity) (by norm_num)
    · exact_mod_cast le_of_not_gt j
    · norm_num at e
      exact e

private lemma ofTheta (n : ℕ) (y : ℝ) (hy : (n : ℝ) ≤ y)
    (h : Chebyshev.theta n < Chebyshev.theta y) :
    ∃ r : ℕ, r.Prime ∧ n < r ∧ (r : ℝ) ≤ y := by
  by_contra! no
  have he : Nat.primesLE ⌊y⌋₊ = Nat.primesLE n := by
    ext r
    rw [Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · rintro ⟨hr, hp⟩
      exact ⟨le_of_not_gt (fun hn => (no r hp hn).not_ge
        ((Nat.le_floor_iff ((Nat.cast_nonneg n).trans hy)).mp hr)), hp⟩
    · rintro ⟨hr, hp⟩
      exact ⟨hr.trans (Nat.le_floor hy), hp⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE, he] at h
  exact lt_irrefl _ h

private lemma increase (bound : ∀ z : ℝ, 2000000000000 ≤ z →
    |Chebyshev.theta z - z| ≤ 39 * z / (2000 * (Real.log z)^2)) (x : ℝ) (hx : 2000000000000 ≤ x) :
    Chebyshev.theta x < Chebyshev.theta (x * (1 + 1/(25*(Real.log x)^2))) := by
  have hx0 : 0 < x := by linarith
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (by
    linarith [Real.exp_one_lt_three])
  have hlog : 0 < Real.log x := by linarith
  let t := 1/(25*(Real.log x)^2)
  let y := x * (1+t)
  have ht : 0 < t := by unfold t; positivity
  have hxy : x ≤ y := by unfold y; nlinarith
  have lim : t ≤ 1/25 := by
    unfold t
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hy : y ≤ 26/25*x := by unfold y; nlinarith
  have hly := Real.log_le_log hx0 hxy
  have hu := (abs_le.mp (bound x hx)).2
  have hd := (abs_le.mp (bound y (hx.trans hxy))).1
  have he : ∀ z : ℝ, 39*z / (2000*(Real.log x)^2) = 39/80*z*t := by
    intro z
    unfold t
    field_simp
    ring
  have hdiv : 39*y / (2000*(Real.log y)^2) ≤ 39*y / (2000*(Real.log x)^2) := by
    have hy0 := hx0.trans_le hxy
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hly 2) (by norm_num))
  rw [he] at hu hdiv
  change Chebyshev.theta x < Chebyshev.theta y
  have eq : y = x + x*t := by unfold y; ring
  linarith only [eq, hu, hd, hdiv, mul_le_mul_of_nonneg_right hy ht.le, mul_pos hx0 ht]

def H1 : Prop :=
  ∀ n : ℕ, 396738 < n → n < 2000000000000 →
    ∃ r : ℕ, r.Prime ∧ n < r ∧ r ≤ n +
      (if n < 492000 then 94 else if n < 1000000 then 114 else
       if n < 5000000 then 154 else 652)

def H2 : Prop :=
  ∀ x : ℝ, 2000000000000 ≤ x →
    |Chebyshev.theta x - x| ≤ 39 * x / (2000 * (Real.log x)^2)

theorem main : H1 → H2 → OMA.R_oeis_a246780_R2_H1_R1.H2 := by
  intro cert bound n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn1
  by_cases small : n < 2000000000000
  · obtain ⟨r, hp, hr, h⟩ := cert n hn small
    refine ⟨r, hp, hr, ?_⟩
    apply le_trans (Nat.cast_le.mpr h)
    rw [Nat.cast_add, mul_add, mul_one, mul_one_div]
    apply add_le_add_right
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [table n hn]
  · have hx : (2000000000000 : ℝ) ≤ n := by exact_mod_cast le_of_not_gt small
    apply ofTheta n _ _ (increase bound n hx)
    rw [mul_add, mul_one]
    exact le_add_of_nonneg_right (by positivity)

end OMA.R_oeis_a246780_R2_H1_R1_H2_R1
